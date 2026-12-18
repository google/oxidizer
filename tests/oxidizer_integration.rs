// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Standalone end-to-end integration tests for `oxidizer` covering soundness
//! invariants, false-positive fixes, CLI flags, profiles, and libstdc++
//! standard library contract headers.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "oxidizer_itest_{}_{}_{}",
            std::process::id(),
            name,
            id
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Debug, Clone)]
struct FnVerdict {
    name: String,
    rust_symbol: String,
    verdict: String,
    verification: String,
    diag_codes: Vec<String>,
}

fn find_clang_resource_dir() -> Option<String> {
    if let Ok(libclang_dir) = std::env::var("LIBCLANG_PATH") {
        let clang_root = Path::new(&libclang_dir).join("clang");
        if let Ok(entries) = fs::read_dir(&clang_root) {
            let mut dirs: Vec<PathBuf> = entries
                .filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect();
            dirs.sort();
            if let Some(last) = dirs.last() {
                return Some(last.to_string_lossy().into_owned());
            }
        }
    }
    for bin in [
        "clang-21",
        "/usr/lib/llvm-21/bin/clang",
        "clang",
        "clang-20",
        "clang-19",
        "clang-18",
    ] {
        if let Ok(out) = Command::new(bin).arg("-print-resource-dir").output() {
            if out.status.success() {
                let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
                if !s.is_empty() && Path::new(&s).exists() {
                    return Some(s);
                }
            }
        }
    }
    None
}

fn parse_report(json_text: &str) -> (Vec<String>, Vec<FnVerdict>) {
    // Minimal parser tailored to oxidizer's deterministic JSON output format.
    let mut clang_errors = Vec::new();
    if let Some(start) = json_text.find("\"clang_errors\": [") {
        let after = &json_text[start + "\"clang_errors\": [".len()..];
        if let Some(end) = after.find(']') {
            let inner = after[..end].trim();
            if !inner.is_empty() {
                clang_errors.push(inner.to_string());
            }
        }
    }
    let mut fns = Vec::new();
    for line in json_text.lines() {
        let t = line.trim();
        if !t.starts_with("{\"name\": ") {
            continue;
        }
        let get_str = |key: &str| -> String {
            let pat = format!("\"{key}\": \"");
            let Some(pos) = t.find(&pat) else {
                return String::new();
            };
            let rest = &t[pos + pat.len()..];
            let mut out = String::new();
            let mut chars = rest.chars();
            while let Some(c) = chars.next() {
                if c == '"' {
                    break;
                }
                if c == '\\' {
                    if let Some(esc) = chars.next() {
                        out.push(esc);
                    }
                } else {
                    out.push(c);
                }
            }
            out
        };
        let mut diag_codes = Vec::new();
        if let Some(dpos) = t.find("\"diagnostics\": [") {
            let after = &t[dpos..];
            let mut scan = after;
            while let Some(cpos) = scan.find("\"code\": \"") {
                let rest = &scan[cpos + "\"code\": \"".len()..];
                if let Some(q) = rest.find('"') {
                    diag_codes.push(rest[..q].to_string());
                    scan = &rest[q + 1..];
                } else {
                    break;
                }
            }
        }
        fns.push(FnVerdict {
            name: get_str("name"),
            rust_symbol: get_str("rust_symbol"),
            verdict: get_str("verdict"),
            verification: get_str("verification"),
            diag_codes,
        });
    }
    (clang_errors, fns)
}

fn run_oxidizer(
    test_name: &str,
    filename: &str,
    source: &str,
    own_args: &[&str],
    clang_flags: &[&str],
) -> (Vec<FnVerdict>, String) {
    let dir = TempDir::new(test_name);
    let src_path = dir.path.join(filename);
    let report_path = dir.path.join("report.json");
    let work_dir = dir.path.join("work");
    let rust_path = dir.path.join("model.rs");
    fs::write(&src_path, source).expect("write source");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_oxidizer"));
    cmd.arg(&src_path)
        .arg("--report")
        .arg(&report_path)
        .arg("--emit-rust")
        .arg(&rust_path)
        .arg("--work-dir")
        .arg(&work_dir);
    for a in own_args {
        cmd.arg(a);
    }
    cmd.arg("--");
    for f in clang_flags {
        cmd.arg(f);
    }
    if let Some(res_dir) = find_clang_resource_dir() {
        cmd.arg("-resource-dir").arg(res_dir);
    }

    let output = cmd.output().expect("run oxidizer binary");
    assert!(
        output.status.success(),
        "oxidizer failed for {test_name}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report = fs::read_to_string(&report_path).expect("read report.json");
    let (clang_errors, fns) = parse_report(&report);
    assert!(
        clang_errors.is_empty(),
        "unexpected clang parse errors in {test_name}: {clang_errors:?}\nreport:\n{report}"
    );
    let rust_code = fs::read_to_string(&rust_path).unwrap_or_default();
    (fns, rust_code)
}

fn by_name(fns: &[FnVerdict]) -> HashMap<String, FnVerdict> {
    fns.iter().map(|f| (f.name.clone(), f.clone())).collect()
}

#[test]
fn nominal_type_collision_prevented() {
    let src = r#"
#include <optional>
#include <utility>

template <typename T>
struct [[clang::annotate("rust::owns_args")]] BoxedOpt {
  T val;
};

struct [[clang::annotate("rust::fn_mut")]] Closure {};

template <typename F, typename... Args>
[[clang::annotate("rust::rc_clone")]] inline Closure Bind(F, Args&&...) {
  return {};
}

void PostAsync(Closure cb [[clang::annotate("rust::requires(Send + 'static)")]]);

void post_boxed_int(BoxedOpt<int> x) {
  PostAsync(Bind([](BoxedOpt<int>) {}, std::move(x)));
}

void post_boxed_ptr(BoxedOpt<int*> x) {
  PostAsync(Bind([](BoxedOpt<int*>) {}, std::move(x)));
}

void post_std_opt_int(std::optional<int> x) {
  PostAsync(Bind([](std::optional<int>) {}, std::move(x)));
}

void post_std_opt_ptr(std::optional<int*> x) {
  PostAsync(Bind([](std::optional<int*>) {}, std::move(x)));
}

void post_std_pair_int(std::pair<int, int> x) {
  PostAsync(Bind([](std::pair<int, int>) {}, std::move(x)));
}

void post_std_pair_ptr(std::pair<int, int*> x) {
  PostAsync(Bind([](std::pair<int, int*>) {}, std::move(x)));
}
"#;
    let (fns, _) = run_oxidizer("nominal_collision", "nominal.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["post_boxed_int"].verdict, "oxidizable");
    assert_eq!(map["post_boxed_ptr"].verdict, "non_oxidizable");
    assert!(map["post_boxed_ptr"].diag_codes.iter().any(|c| c == "E0277"));

    assert_eq!(map["post_std_opt_int"].verdict, "oxidizable");
    assert_eq!(map["post_std_opt_ptr"].verdict, "non_oxidizable");
    assert!(map["post_std_opt_ptr"].diag_codes.iter().any(|c| c == "E0277"));

    assert_eq!(map["post_std_pair_int"].verdict, "oxidizable");
    assert_eq!(map["post_std_pair_ptr"].verdict, "non_oxidizable");
    assert!(map["post_std_pair_ptr"].diag_codes.iter().any(|c| c == "E0277"));
}

#[test]
fn local_ref_init_rejects_mutation_allows_pure_projection() {
    let src = r#"
#include <unordered_map>
#include <vector>

int param_vec_reads_ok(std::vector<int>& v) {
  const int& a = v[0];
  const int& b = v[1];
  return a + b;
}

int local_vec_reads_ok() {
  std::vector<int> v = {1, 2, 3};
  const int& a = v[0];
  const int& b = v[1];
  return a + b;
}

int param_vec_emplace_uaf(std::vector<int>& v) {
  const int& first = v[0];
  const int& added = v.emplace_back(4);
  return first + added;
}

int local_vec_emplace_uaf() {
  std::vector<int> v = {1, 2, 3};
  const int& first = v[0];
  const int& added = v.emplace_back(4);
  return first + added;
}

struct VecHolder {
  std::vector<int> v_;

  int member_reads_ok() {
    const int& a = v_[0];
    const int& b = v_[1];
    return a + b;
  }

  int member_emplace_uaf() {
    const int& first = v_[0];
    const int& added = v_.emplace_back(4);
    return first + added;
  }
};

int map_subscript_mutates(std::unordered_map<int, int>& m) {
  const int& a = m[1];
  const int& b = m[2];
  return a + b;
}

int map_at_reads_ok(std::unordered_map<int, int>& m) {
  const int& a = m.at(1);
  const int& b = m.at(2);
  return a + b;
}

struct MutBox {
  std::vector<int> v;
  const int& push_and_ref(int x);
};

int user_mut_method_uaf(MutBox& b) {
  const int& first = b.v[0];
  const int& added = b.push_and_ref(1);
  return first + added;
}
"#;
    let (fns, _) = run_oxidizer("ref_init_mut", "ref_init.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["param_vec_reads_ok"].verdict, "oxidizable");
    assert_eq!(map["local_vec_reads_ok"].verdict, "oxidizable");
    assert_eq!(map["VecHolder::member_reads_ok"].verdict, "oxidizable");
    assert_eq!(map["map_at_reads_ok"].verdict, "oxidizable");

    assert_eq!(map["param_vec_emplace_uaf"].verdict, "non_oxidizable");
    assert_eq!(map["local_vec_emplace_uaf"].verdict, "non_oxidizable");
    assert_eq!(map["VecHolder::member_emplace_uaf"].verdict, "non_oxidizable");
    assert_eq!(map["map_subscript_mutates"].verdict, "non_oxidizable");
    assert_eq!(map["user_mut_method_uaf"].verdict, "non_oxidizable");
}

#[test]
fn unconstrained_output_lifetime_pinned_for_all_arities() {
    let src = r#"
struct [[clang::annotate("rust::fn_mut")]] Closure {};

template <typename F, typename... Args>
[[clang::annotate("rust::rc_clone")]] inline Closure Bind(F, Args&&...) {
  return {};
}

void PostAsync(Closure cb [[clang::annotate("rust::requires('static)")]]);

const int* get_ptr_0();
const int* get_ptr_1(int id);

void escape_0() {
  const int* p = get_ptr_0();
  PostAsync(Bind([](const int*) {}, p));
}

void escape_1(int id) {
  const int* p = get_ptr_1(id);
  PostAsync(Bind([](const int*) {}, p));
}

int local_use_1(int id) {
  const int* p = get_ptr_1(id);
  return *p;
}
"#;
    let (fns, _) = run_oxidizer("unconstrained_lt", "lt.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["escape_0"].verdict, "non_oxidizable");
    assert_eq!(map["escape_1"].verdict, "non_oxidizable");
    assert_eq!(map["local_use_1"].verdict, "oxidizable");
}

#[test]
fn loop_continue_and_switch_lowering_soundness() {
    let src = r#"
#include <memory>
#include <vector>

bool clear_and_stop(std::vector<int>& v);
void consume_uptr(std::unique_ptr<int> p);

int for_continue_uaf(std::vector<int>& v) {
  const int& r = v[0];
  for (int i = 0; i < 2; v.clear()) {
    if (i == 0) {
      continue;
    }
  }
  return r;
}

int do_while_continue_uaf(std::vector<int>& v) {
  const int& r = v[0];
  int i = 0;
  do {
    if (i == 0) {
      continue;
    }
  } while (clear_and_stop(v));
  return r;
}

int switch_continue_in_loop_ok(int n, int k) {
  int sum = 0;
  for (int i = 0; i < n; ++i) {
    auto p = std::make_unique<int>(i);
    switch (k) {
      case 0:
        continue;
      case 1:
        sum += 1;
        break;
      default:
        sum += 2;
        break;
    }
    consume_uptr(std::move(p));
  }
  return sum;
}
"#;
    let (fns, _) = run_oxidizer("cfg_lowering", "cfg.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["for_continue_uaf"].verdict, "non_oxidizable");
    assert_eq!(map["do_while_continue_uaf"].verdict, "non_oxidizable");
    assert_eq!(map["switch_continue_in_loop_ok"].verdict, "oxidizable");
}

#[test]
fn standalone_lambda_escape_and_sync_stl_algorithms() {
    let src = r#"
#include <algorithm>
#include <functional>
#include <thread>
#include <vector>

void thread_ref_capture_bad() {
  int local = 0;
  std::thread t([&local]() { local = 1; });
  t.detach();
}

void thread_stored_lambda_ref_bad() {
  int local = 0;
  auto lam = [&local]() { local = 1; };
  std::thread t(lam);
  t.detach();
}

std::function<void()> return_ref_lambda_bad() {
  int local = 0;
  return [&local]() { local = 1; };
}

void thread_val_capture_ok() {
  int local = 42;
  std::thread t([local]() { (void)local; });
  t.detach();
}

std::function<void()> return_val_lambda_ok() {
  int local = 42;
  return [local]() { (void)local; };
}

void sort_with_ref_lambda_ok(std::vector<int>& v, int bias) {
  std::sort(v.begin(), v.end(), [&](int a, int b) { return (a + bias) < (b + bias); });
}

int local_lambda_ok() {
  std::vector<int> v = {1, 2, 3};
  auto f = [&]() { return v[0]; };
  int x = f();
  v.clear();
  return x;
}

int local_std_function_ok() {
  int local = 0;
  std::function<void()> f = [&local]() { local = 1; };
  f();
  return local;
}

int local_std_function_uaf_bad() {
  std::vector<int> v = {1, 2, 3};
  std::function<int()> f = [&v]() { return v[0]; };
  v.clear();
  return f();
}
"#;
    let (fns, _) = run_oxidizer("standalone_lambda", "lam.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["thread_ref_capture_bad"].verdict, "non_oxidizable");
    assert_eq!(map["thread_stored_lambda_ref_bad"].verdict, "non_oxidizable");
    assert_eq!(map["return_ref_lambda_bad"].verdict, "non_oxidizable");
    assert_eq!(map["local_std_function_uaf_bad"].verdict, "non_oxidizable");

    assert_eq!(map["thread_val_capture_ok"].verdict, "oxidizable");
    assert_eq!(map["return_val_lambda_ok"].verdict, "oxidizable");
    assert_eq!(map["sort_with_ref_lambda_ok"].verdict, "oxidizable");
    assert_eq!(map["local_lambda_ok"].verdict, "oxidizable");
    assert_eq!(map["local_std_function_ok"].verdict, "oxidizable");
}

#[test]
fn void_pointer_mutability_and_move_precision() {
    let src = r#"
#include <memory>
#include <utility>

void touch_void([[clang::noescape]] void* p);
void take_uptr(std::unique_ptr<int> p);

struct Pair {
  std::unique_ptr<int> a;
  int b;
};

void take_pair(Pair p);

struct Mover {
  int x = 0;
  void move(int v);
  int get() const;
};

void pass_void_ptr_ok(void* p) {
  touch_void(p);
}

void pass_int_ptr_as_void_ok(int* p) {
  touch_void(p);
}

int move_field_ok(Pair p) {
  take_uptr(std::move(p.a));
  return p.b;
}

int method_named_move_ok(Mover m) {
  m.move(1);
  return m.get();
}

int move_whole_bad(Pair p) {
  take_pair(std::move(p));
  return p.b;
}
"#;
    let (fns, _) = run_oxidizer("void_and_move", "vm.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["pass_void_ptr_ok"].verdict, "oxidizable");
    assert_eq!(map["pass_int_ptr_as_void_ok"].verdict, "oxidizable");
    assert_eq!(map["move_field_ok"].verdict, "oxidizable");
    assert_eq!(map["method_named_move_ok"].verdict, "oxidizable");
    assert_eq!(map["move_whole_bad"].verdict, "non_oxidizable");
    assert!(map["move_whole_bad"].diag_codes.iter().any(|c| c == "E0382"));
}

#[test]
fn thread_safety_guarded_by_arrays_base_locks_and_requires() {
    let src = r#"
#define GUARDED_BY(x) __attribute__((guarded_by(x)))
#define ABSL_GUARDED_BY(x) __attribute__((guarded_by(x)))
#define REQUIRES(...) __attribute__((requires_capability(__VA_ARGS__)))

class [[clang::annotate("rust::lock")]] Lock {};
class [[clang::annotate("rust::lock_guard")]] AutoLock {
 public:
  explicit AutoLock(Lock& l);
  ~AutoLock();
 private:
  Lock& lock_;
};

class [[clang::annotate("rust::lock_release")]] AutoUnlock {
 public:
  explicit AutoUnlock(Lock& l);
  ~AutoUnlock();
 private:
  Lock& lock_;
};

void external_notify();

class OwnLocked {
 public:
  int const_read_ok() const {
    AutoLock g(lock_);
    return counter_;
  }

  int const_unlock_reacquire_ok() const {
    AutoLock g(lock_);
    int x = counter_;
    {
      AutoUnlock u(lock_);
      external_notify();
    }
    return x + counter_;
  }

  const int* const_ptr_escape_bad() const {
    AutoLock g(lock_);
    return &counter_;
  }

 private:
  mutable Lock lock_;
  int counter_ GUARDED_BY(lock_) = 0;
};

class BaseLocked {
 protected:
  mutable Lock lock_;
};

class DerivedLocked : public BaseLocked {
 public:
  int array_unlocked_bad() { return arr_[0]; }
  int array_locked_ok() {
    AutoLock g(lock_);
    return arr_[0];
  }

  int const_method_mutable_lock_ok() const {
    AutoLock g(lock_);
    return arr_[0];
  }

  int prefix_unlocked_bad() { return prefix_val_; }
  int prefix_locked_ok() {
    AutoLock g(lock_);
    return prefix_val_;
  }

  int helper_locked(int x) REQUIRES(lock_) { return arr_[0] + x; }
  int helper_locked(int x, int y) { return x + y; }

  int call_requires_ok() {
    AutoLock g(lock_);
    return helper_locked(1);
  }

  int call_requires_bad() { return helper_locked(1); }

 private:
  int arr_[4] GUARDED_BY(lock_) = {0, 0, 0, 0};
  ABSL_GUARDED_BY(this->lock_) int prefix_val_ = 0;
};
"#;
    let (fns, _) = run_oxidizer("thread_safety", "ts.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["OwnLocked::const_read_ok"].verdict, "oxidizable");
    assert_eq!(map["OwnLocked::const_unlock_reacquire_ok"].verdict, "oxidizable");
    assert_eq!(map["OwnLocked::const_ptr_escape_bad"].verdict, "non_oxidizable");
    assert!(
        map["OwnLocked::const_ptr_escape_bad"]
            .diag_codes
            .iter()
            .any(|c| c == "E0515"),
        "expected E0515 on guarded pointer escape, got {:?}",
        map["OwnLocked::const_ptr_escape_bad"].diag_codes
    );
    assert_eq!(map["DerivedLocked::array_unlocked_bad"].verdict, "non_oxidizable");
    assert_eq!(map["DerivedLocked::array_locked_ok"].verdict, "oxidizable");
    assert_eq!(map["DerivedLocked::const_method_mutable_lock_ok"].verdict, "oxidizable");
    assert_eq!(map["DerivedLocked::prefix_unlocked_bad"].verdict, "non_oxidizable");
    assert_eq!(map["DerivedLocked::prefix_locked_ok"].verdict, "oxidizable");
    assert_eq!(map["DerivedLocked::call_requires_ok"].verdict, "oxidizable");
    assert_eq!(map["DerivedLocked::call_requires_bad"].verdict, "non_oxidizable");
}

#[test]
fn current_sequence_reassignment_and_returns_reach_this_and_lifetimebound() {
    let src = r#"
struct [[clang::annotate("rust::fn_mut")]] Closure {};
template <typename T>
struct [[clang::annotate("rust::weak")]] WeakPtr {};

template <typename F, typename... Args>
[[clang::annotate("rust::rc_clone")]] inline Closure Bind(F, Args&&...) {
  return {};
}

struct TaskRunner {
  [[clang::annotate("rust::current_sequence")]]
  static TaskRunner* GetCurrentDefault();

  void PostTask(
      Closure cb [[clang::annotate("rust::runs_on_target_sequence")]]
                 [[clang::annotate("rust::requires(Send + 'static)")]]);
};

void swap_runners(TaskRunner*& a, TaskRunner*& b);

void post_same_seq_ok(WeakPtr<int> wp) {
  TaskRunner* r = TaskRunner::GetCurrentDefault();
  r->PostTask(Bind([](WeakPtr<int>) {}, wp));
}

void post_swapped_runner_bad(TaskRunner* bg, WeakPtr<int> wp) {
  TaskRunner* r = TaskRunner::GetCurrentDefault();
  swap_runners(r, bg);
  r->PostTask(Bind([](WeakPtr<int>) {}, wp));
}

void post_aliased_runner_bad(TaskRunner* bg, WeakPtr<int> wp) {
  TaskRunner* r = TaskRunner::GetCurrentDefault();
  TaskRunner*& alias = r;
  alias = bg;
  r->PostTask(Bind([](WeakPtr<int>) {}, wp));
}

struct SneakyHolder {
  int* ptr_;
  int* sneaky_get() const {
    int* p = nullptr;
    p = ptr_;
    return p;
  }
};

void mutate_through_const_view_bad(const SneakyHolder& h) {
  int* p = h.sneaky_get();
  *p = 7;
}

struct OwnedView {
  int val = 0;
  ~OwnedView();
  int read() const { return val; }
};

struct TrivialView {
  int val = 0;
  int read() const { return val; }
};

struct ViewOwner {
  OwnedView borrow() const [[clang::lifetimebound]];
  TrivialView borrow_trivial() const [[clang::lifetimebound]];
  void clear();
};

OwnedView pick_view(const ViewOwner& o [[clang::lifetimebound]], int tag);

int lifetimebound_uaf_bad(ViewOwner& o) {
  OwnedView v = o.borrow();
  o.clear();
  return v.read();
}

int lifetimebound_param_uaf_bad(ViewOwner& o) {
  OwnedView v = pick_view(o, 1);
  o.clear();
  return v.read();
}

int lifetimebound_dtor_order_uaf_bad(ViewOwner& o) {
  OwnedView v = o.borrow();
  int x = v.read();
  o.clear();
  return x;
}

int lifetimebound_scoped_dtor_ok(ViewOwner& o) {
  int x = 0;
  {
    OwnedView v = o.borrow();
    x = v.read();
  }
  o.clear();
  return x;
}

int lifetimebound_trivial_uaf_bad(ViewOwner& o) {
  TrivialView v = o.borrow_trivial();
  o.clear();
  return v.read();
}

int lifetimebound_trivial_dtor_ok(ViewOwner& o) {
  TrivialView v = o.borrow_trivial();
  int x = v.read();
  o.clear();
  return x;
}
"#;
    let (fns, _) = run_oxidizer("seq_this_lb", "stl.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["post_same_seq_ok"].verdict, "oxidizable");
    assert_eq!(map["post_swapped_runner_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_aliased_runner_bad"].verdict, "non_oxidizable");
    assert_eq!(map["mutate_through_const_view_bad"].verdict, "non_oxidizable");
    assert_eq!(map["lifetimebound_uaf_bad"].verdict, "non_oxidizable");
    assert_eq!(map["lifetimebound_param_uaf_bad"].verdict, "non_oxidizable");
    assert_eq!(map["lifetimebound_dtor_order_uaf_bad"].verdict, "non_oxidizable");
    assert_eq!(map["lifetimebound_scoped_dtor_ok"].verdict, "oxidizable");
    assert_eq!(map["lifetimebound_trivial_uaf_bad"].verdict, "non_oxidizable");
    assert_eq!(map["lifetimebound_trivial_dtor_ok"].verdict, "oxidizable");
}

#[test]
fn symbol_dedup_and_can_call_isolation() {
    let src = r#"
#include <vector>

int dup_sym(int a) { return a + 1; }

int dup_sym(std::vector<int>& v, int) {
  const int& r = v[0];
  v.clear();
  return r;
}

int dup_sym_1(int a) { return a + 2; }

struct [[clang::annotate("rust::fn_mut")]] Closure {};
void PostAsync(Closure cb [[clang::annotate("rust::requires(Send + 'static)")]]);

void bad_contract(Closure cb [[clang::annotate("rust::requires()")]]) {
  PostAsync(std::move(cb));
}

int sibling_ok(int x) { return x * 2; }
"#;
    let (fns, _) = run_oxidizer("sym_and_cancall", "sc.cc", src, &[], &["-std=c++20"]);
    let syms: std::collections::HashSet<&str> =
        fns.iter().map(|f| f.rust_symbol.as_str()).collect();
    assert_eq!(syms.len(), fns.len(), "rust symbols must be injective: {fns:?}");

    let dup_entries: Vec<&FnVerdict> = fns.iter().filter(|f| f.name == "dup_sym").collect();
    assert_eq!(dup_entries.len(), 2);
    assert_eq!(dup_entries[0].verdict, "oxidizable");
    assert_eq!(dup_entries[1].verdict, "non_oxidizable");
    assert!(!dup_entries[1].diag_codes.is_empty());

    let map = by_name(&fns);
    assert_eq!(map["dup_sym_1"].verdict, "oxidizable");
    assert_eq!(map["bad_contract"].verdict, "non_oxidizable");
    assert!(
        map["bad_contract"].verification.starts_with("rejected:contract_mismatch:"),
        "expected contract_mismatch, got {:?}",
        map["bad_contract"]
    );
    assert_eq!(map["sibling_ok"].verdict, "oxidizable");
}

#[test]
fn plain_c_stays_fail_closed_and_linux_kernel_refcount_unlink_sound() {
    let plain_c_src = r#"
int g_counter = 0;
void ext_sink(int* p);

void mutates_global(void) {
  g_counter += 1;
}

void leaks_stack(void) {
  int local = 42;
  ext_sink(&local);
}

int pure_c_ok(int a, int b) {
  return a + b;
}
"#;
    let (c_fns, _) = run_oxidizer("plain_c", "plain.c", plain_c_src, &[], &["-std=c11"]);
    let cmap = by_name(&c_fns);
    assert_eq!(cmap["mutates_global"].verdict, "unknown");
    assert_eq!(cmap["leaks_stack"].verdict, "non_oxidizable");
    assert_eq!(cmap["pure_c_ok"].verdict, "oxidizable");

    let kernel_src = r#"
struct sock { int len; };
struct list_head { struct list_head *next, *prev; };

void sock_hold(struct sock *sk);
void sock_put(struct sock *sk);
void list_add(struct list_head *n, struct list_head *head);
void list_del(struct list_head *entry);

struct list_head g_head;

int conditional_hold_uaf(struct sock *sk, int cond) {
  if (cond) {
    sock_hold(sk);
  }
  sock_put(sk);
  return sk->len;
}

int double_put_uaf(struct sock *sk) {
  sock_hold(sk);
  sock_put(sk);
  sock_put(sk);
  return sk->len;
}

int balanced_hold_ok(struct sock *sk) {
  sock_hold(sk);
  sock_put(sk);
  return sk->len;
}

int balanced_early_exit_ok(struct sock *sk, int err) {
  sock_hold(sk);
  if (err) {
    sock_put(sk);
    return -1;
  }
  sock_put(sk);
  return sk->len;
}

void list_add_no_del_bad(void) {
  struct list_head local;
  list_add(&local, &g_head);
}

void list_add_early_return_bad(int err) {
  struct list_head local;
  list_add(&local, &g_head);
  if (err) {
    return;
  }
  list_del(&local);
}

void list_add_del_ok(void) {
  struct list_head local;
  list_add(&local, &g_head);
  list_del(&local);
}
"#;
    let (k_fns, _) = run_oxidizer(
        "linux_kernel",
        "kern.c",
        kernel_src,
        &["--profile=linux-kernel"],
        &["-std=gnu11"],
    );
    let kmap = by_name(&k_fns);
    assert_eq!(kmap["conditional_hold_uaf"].verdict, "non_oxidizable");
    assert_eq!(kmap["double_put_uaf"].verdict, "non_oxidizable");
    assert_eq!(kmap["balanced_hold_ok"].verdict, "oxidizable");
    assert_eq!(kmap["balanced_early_exit_ok"].verdict, "oxidizable");
    assert_eq!(kmap["list_add_no_del_bad"].verdict, "non_oxidizable");
    assert_eq!(kmap["list_add_early_return_bad"].verdict, "non_oxidizable");
    assert_eq!(kmap["list_add_del_ok"].verdict, "oxidizable");
}

#[test]
fn cli_honors_rustc_flag_and_testdata_cpp17_matches_golden() {
    let dir = TempDir::new("cli_flags");
    let src_path = dir.path.join("simple.cc");
    let report_path = dir.path.join("report.json");
    fs::write(&src_path, "int add(int a, int b) { return a + b; }\n").unwrap();

    // Passing a bogus --rustc must actually attempt to invoke it and mark
    // functions unknown/rustc_error rather than silently ignoring --rustc.
    let out = Command::new(env!("CARGO_BIN_EXE_oxidizer"))
        .arg(&src_path)
        .arg("--report")
        .arg(&report_path)
        .arg("--rustc")
        .arg("/nonexistent/path/to/rustc")
        .output()
        .expect("run oxidizer");
    assert!(out.status.success());
    let report = fs::read_to_string(&report_path).unwrap();
    let (_, fns) = parse_report(&report);
    assert_eq!(fns.len(), 1);
    assert_eq!(fns[0].verdict, "unknown");
    assert!(
        fns[0].verification.contains("rustc_error"),
        "expected rustc_error when --rustc is invalid, got {:?}",
        fns[0]
    );

    // Run against the checked-in standalone testdata fixture and verify all
    // verdicts match testdata/VERDICTS.golden.
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = manifest_dir.join("testdata/cpp17_control_flow_and_bindings.cc");
    let fixture_report = dir.path.join("cpp17.json");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_oxidizer"));
    cmd.arg(&fixture)
        .arg("--report")
        .arg(&fixture_report)
        .arg("--work-dir")
        .arg(dir.path.join("cpp17_work"))
        .arg("--")
        .arg("-std=c++20");
    if let Some(res_dir) = find_clang_resource_dir() {
        cmd.arg("-resource-dir").arg(res_dir);
    }
    let res = cmd.output().expect("run oxidizer on testdata");
    assert!(res.status.success());
    let rep_text = fs::read_to_string(&fixture_report).unwrap();
    let (errs, fns) = parse_report(&rep_text);
    assert!(errs.is_empty(), "clang errors: {errs:?}");
    let map = by_name(&fns);
    assert_eq!(fns.len(), 9);
    assert_eq!(
        map["oxidizable_testdata::BindingHolder::RejectBindingHeldAcrossClear"].verdict,
        "non_oxidizable"
    );
    assert!(
        map["oxidizable_testdata::BindingHolder::RejectBindingHeldAcrossClear"]
            .diag_codes
            .iter()
            .any(|c| c == "E0502")
    );
    let oxidizable_count = fns.iter().filter(|f| f.verdict == "oxidizable").count();
    assert_eq!(oxidizable_count, 8);
}

#[test]
fn out_of_line_chrome_contracts_work_on_unannotated_headers() {
    let dir = TempDir::new("chrome_out_of_line");
    let mojom_header = dir.path.join("service.mojom.h");
    fs::write(
        &mojom_header,
        r#"
#pragma once
namespace base {
template <typename Sig>
class OnceCallback;
template <typename R, typename... Args>
class OnceCallback<R(Args...)> {};
using OnceClosure = OnceCallback<void()>;
}

namespace demo::mojom {
class Service {
 public:
  using PingCallback = base::OnceCallback<void()>;
  virtual void Ping(PingCallback callback) = 0;
};

class ServiceProxy : public Service {
 public:
  void Ping(PingCallback callback) final;
};
}  // namespace demo::mojom
"#,
    )
    .unwrap();

    fs::write(
        dir.path.join("java_refs.h"),
        r#"
class _jobject {};
class _jstring : public _jobject {};
using jobject = _jobject*;
using jstring = _jstring*;

namespace jni_zero {
namespace internal {
template <typename T = jobject>
class JavaRefBase;

template <>
class JavaRefBase<jobject> {
 public:
  jobject obj() const { return obj_; }
  bool is_null() const { return obj_ == nullptr; }

 protected:
  jobject obj_ = nullptr;
};

template <typename T, typename Base>
class JavaRefTypedBase : public Base {
 public:
  T obj() const { return static_cast<T>(this->obj_); }
};

template <typename T>
class JavaRefBase : public JavaRefTypedBase<T, JavaRefBase<jobject>> {};
}  // namespace internal

template <typename T = jobject>
class JavaRef;

template <>
class [[gsl::Pointer]] JavaRef<jobject> : public internal::JavaRefBase<jobject> {};

template <typename T>
class [[gsl::Pointer]] JavaRef
    : public internal::JavaRefTypedBase<T, JavaRef<jobject>> {};

template <typename T = jobject>
class [[gsl::Owner]] ScopedJavaLocalRef : public internal::JavaRefBase<T> {};

template <typename T = jobject>
class [[gsl::Owner]] ScopedJavaGlobalRef : public internal::JavaRefBase<T> {};

template <typename T = jobject>
class LeakedJavaGlobalRef : public internal::JavaRefBase<T> {};
}  // namespace jni_zero
"#,
    )
    .unwrap();

    let src = r#"
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include "java_refs.h"
#include "service.mojom.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

template <class T>
class scoped_refptr {
 public:
  T* get() const;
  T* operator->() const;
};

namespace partition_alloc::internal {
enum class RawPtrTraits : unsigned {
  kEmpty = 0,
  kMayDangle = (1 << 0),
};
}  // namespace partition_alloc::internal

namespace base {
using partition_alloc::internal::RawPtrTraits;

template <typename T, RawPtrTraits Traits = RawPtrTraits::kEmpty>
class raw_ptr {
 public:
  T* operator->() const;
  T* get() const;
};

class Location {};
class TimeDelta {};

template <typename T>
class WeakPtr {
 public:
  T* get() const;
};

template <typename F, typename... Args>
inline OnceCallback<void()> BindOnce(F&&, Args&&...) {
  return {};
}

class Lock {
 public:
  void Acquire();
  void Release();
};

namespace internal {
template <class LockType>
class BasicAutoLock {
 public:
  explicit BasicAutoLock(LockType& lock);
  ~BasicAutoLock();
 private:
  LockType& lock_;
};
}  // namespace internal
using AutoLock = internal::BasicAutoLock<Lock>;

class TaskRunner {
 public:
  bool PostTask(const Location& from_here, OnceClosure task);
  bool PostTaskAndReply(const Location& from_here,
                        OnceClosure task,
                        OnceClosure reply);
};

class SequencedTaskRunner : public TaskRunner {
 public:
  static const scoped_refptr<SequencedTaskRunner>& GetCurrentDefault();
};

class OneShotTimer {
 public:
  virtual void Start(const Location& posted_from,
                     TimeDelta delay,
                     OnceClosure user_task);
};

class Value {};
class DictValue {
 public:
  Value* Set(std::string_view key, int value) &;
};

class ThreadPool {
 public:
  static bool PostTask(OnceClosure task, const Location& from_here = Location());
};

template <typename T>
class SequenceBound {
 public:
  SequenceBound() = default;
  template <typename... Args>
  explicit SequenceBound(scoped_refptr<SequencedTaskRunner> task_runner,
                         Args&&... args);

  template <typename ReturnType>
  class AsyncCallWithBoundArgsBuilder {
   public:
    void Then(OnceCallback<void()> then_callback) &&;
  };

  template <typename MethodRef, typename ReturnType, typename ArgsTuple>
  class AsyncCallBuilderImpl;

  template <typename MethodRef, typename ReturnType, typename... Args>
  class AsyncCallBuilderImpl<MethodRef, ReturnType, std::tuple<Args...>> {
   public:
    template <typename... BoundArgs>
    AsyncCallWithBoundArgsBuilder<ReturnType> WithArgs(BoundArgs&&... bound_args);
  };

  template <typename R, typename C, typename... Args>
  AsyncCallBuilderImpl<R (C::*)(Args...), R, std::tuple<Args...>> AsyncCall(
      R (C::*method)(Args...),
      const Location& location = Location()) const;
};
}  // namespace base

struct Target {
  int v = 0;
  void Touch(int x);
  void TouchWeak(base::WeakPtr<int> wp);
};

struct LockOwner {
  int read_locked_ok() const {
    base::AutoLock guard(lock_);
    return val_;
  }
  int read_unlocked_bad() const { return val_; }
  mutable base::Lock lock_;
  int val_ GUARDED_BY(lock_) = 0;
};

void post_weak_same_seq_ok(base::WeakPtr<int> wp) {
  auto runner = base::SequencedTaskRunner::GetCurrentDefault();
  runner->PostTask(base::Location(), base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

void post_weak_foreign_runner_bad(base::TaskRunner* bg, base::WeakPtr<int> wp) {
  bg->PostTask(base::Location(), base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

void post_reply_weak_ok(base::TaskRunner* bg, base::WeakPtr<int> wp) {
  bg->PostTaskAndReply(
      base::Location(),
      base::BindOnce([]() {}),
      base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

void timer_start_weak_ok(base::OneShotTimer& timer, base::WeakPtr<int> wp) {
  timer.Start(base::Location(), base::TimeDelta(),
              base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

namespace mojo {
template <typename Interface>
class Remote {
 public:
  demo::mojom::ServiceProxy* get() const;
  demo::mojom::ServiceProxy* operator->() const;
};
}  // namespace mojo

void mojo_proxy_ping_weak_ok(mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  remote->Ping(base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

void thread_pool_weak_bad(base::WeakPtr<int> wp) {
  base::ThreadPool::PostTask(base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

void dict_set_local_key_ok(base::DictValue& dict) {
  std::string local = "k";
  dict.Set(local, 42);
}

void sequence_bound_weak_arg_bad(base::SequenceBound<Target>& sb,
                                 base::WeakPtr<int> wp) {
  sb.AsyncCall(&Target::TouchWeak).WithArgs(wp);
}

void sequence_bound_weak_reply_ok(base::SequenceBound<Target>& sb,
                                  base::WeakPtr<int> wp) {
  sb.AsyncCall(&Target::Touch)
      .WithArgs(1)
      .Then(base::BindOnce([](base::WeakPtr<int>) {}, wp));
}

struct RawPtrHolder {
  int read_dangling_bad() const { return dangling_->v; }
  base::raw_ptr<Target, base::RawPtrTraits::kMayDangle> dangling_;
};

struct JniHolder {
  int read_local_ref_during_mut_borrow_ok(
      const jni_zero::ScopedJavaLocalRef<jstring>& ref) {
    int& r = val_;
    if (!ref.is_null() && ref.obj()) {
      r += 1;
    }
    return r;
  }
  int read_javaref_during_mut_borrow_ok(jni_zero::JavaRef<jstring> ref) {
    int& r = val_;
    if (!ref.is_null() && ref.obj()) {
      r += 1;
    }
    return r;
  }
  int read_leaked_ref_during_mut_borrow_ok(
      const jni_zero::LeakedJavaGlobalRef<jstring>& ref) {
    int& r = val_;
    if (!ref.is_null() && ref.obj()) {
      r += 1;
    }
    return r;
  }
  int val_ = 0;
};

void post_jni_local_ref_bad(jni_zero::ScopedJavaLocalRef<jstring> ref) {
  base::ThreadPool::PostTask(
      base::BindOnce([](jni_zero::ScopedJavaLocalRef<jstring>) {}, std::move(ref)));
}

void post_jni_global_ref_ok(jni_zero::ScopedJavaGlobalRef<jstring> ref) {
  base::ThreadPool::PostTask(
      base::BindOnce([](jni_zero::ScopedJavaGlobalRef<jstring>) {}, std::move(ref)));
}

void post_jni_leaked_ref_bad(jni_zero::LeakedJavaGlobalRef<jstring> ref) {
  base::ThreadPool::PostTask(
      base::BindOnce([](jni_zero::LeakedJavaGlobalRef<jstring>) {}, std::move(ref)));
}
"#;
    let src_path = dir.path.join("chrome_contracts.cc");
    fs::write(&src_path, src).unwrap();

    let run_with = |extra: &[&str], tag: &str| -> Vec<FnVerdict> {
        let rep = dir.path.join(format!("{tag}.json"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_oxidizer"));
        cmd.arg(&src_path)
            .arg("--report")
            .arg(&rep)
            .arg("--work-dir")
            .arg(dir.path.join(format!("{tag}_work")));
        for a in extra {
            cmd.arg(a);
        }
        cmd.arg("--")
            .arg("-std=c++20")
            .arg("-I")
            .arg(&dir.path);
        if let Some(res_dir) = find_clang_resource_dir() {
            cmd.arg("-resource-dir").arg(res_dir);
        }
        let out = cmd.output().expect("run oxidizer");
        assert!(
            out.status.success(),
            "oxidizer failed ({tag}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = fs::read_to_string(&rep).unwrap();
        let (errs, fns) = parse_report(&text);
        assert!(errs.is_empty(), "clang errors ({tag}): {errs:?}");
        fns
    };

    let fns = run_with(&["--profile=chromium"], "chromium");
    let map = by_name(&fns);
    assert_eq!(map["LockOwner::read_locked_ok"].verdict, "oxidizable");
    assert_eq!(map["LockOwner::read_unlocked_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_weak_same_seq_ok"].verdict, "oxidizable");
    assert_eq!(map["post_weak_foreign_runner_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_reply_weak_ok"].verdict, "oxidizable");
    assert_eq!(map["timer_start_weak_ok"].verdict, "oxidizable");
    assert_eq!(map["mojo_proxy_ping_weak_ok"].verdict, "oxidizable");
    assert_eq!(map["thread_pool_weak_bad"].verdict, "non_oxidizable");
    assert_eq!(map["dict_set_local_key_ok"].verdict, "oxidizable");
    assert_eq!(map["sequence_bound_weak_arg_bad"].verdict, "non_oxidizable");
    assert_eq!(map["sequence_bound_weak_reply_ok"].verdict, "oxidizable");
    assert_eq!(map["RawPtrHolder::read_dangling_bad"].verdict, "non_oxidizable");
    assert_eq!(
        map["JniHolder::read_local_ref_during_mut_borrow_ok"].verdict,
        "oxidizable"
    );
    assert_eq!(
        map["JniHolder::read_javaref_during_mut_borrow_ok"].verdict,
        "oxidizable"
    );
    assert_eq!(
        map["JniHolder::read_leaked_ref_during_mut_borrow_ok"].verdict,
        "oxidizable"
    );
    assert_eq!(map["post_jni_local_ref_bad"].verdict, "non_oxidizable");
    assert!(map["post_jni_local_ref_bad"].diag_codes.iter().any(|c| c == "E0277"));
    assert_eq!(map["post_jni_global_ref_ok"].verdict, "oxidizable");
    assert_eq!(map["post_jni_leaked_ref_bad"].verdict, "non_oxidizable");
    assert!(map["post_jni_leaked_ref_bad"].diag_codes.iter().any(|c| c == "E0277"));

    // Pure --profile=cpp (the default for C++ TUs) does not enable Chromium contracts.
    let pure_cpp = run_with(&[], "pure_cpp");
    let pmap = by_name(&pure_cpp);
    assert_eq!(pmap["LockOwner::read_unlocked_bad"].verdict, "oxidizable");
    assert_eq!(
        pmap["JniHolder::read_local_ref_during_mut_borrow_ok"].verdict,
        "non_oxidizable"
    );

    // --no-default-contracts disables the built-in out-of-line contracts under chromium too.
    let disabled = run_with(&["--profile=chromium", "--no-default-contracts"], "disabled");
    let dmap = by_name(&disabled);
    assert_eq!(dmap["LockOwner::read_unlocked_bad"].verdict, "oxidizable");
    assert_eq!(
        dmap["JniHolder::read_local_ref_during_mut_borrow_ok"].verdict,
        "non_oxidizable"
    );
    assert_eq!(
        dmap["JniHolder::read_javaref_during_mut_borrow_ok"].verdict,
        "non_oxidizable"
    );
    assert_eq!(
        dmap["JniHolder::read_leaked_ref_during_mut_borrow_ok"].verdict,
        "non_oxidizable"
    );
}

#[test]
fn nested_bounded_bind_in_lambda_not_clobbered() {
    let src = r#"
#include <functional>

struct [[clang::annotate("rust::fn_mut")]] Closure {};

[[clang::annotate("rust::rc_clone")]] Closure BindPtr(void (*fn)(int*), int* p);
void TouchInt(int* p);

void RunSync(Closure cb [[clang::annotate("rust::runs_on_caller")]]);
void PostAsync(Closure cb [[clang::annotate("rust::requires('static)")]]);
void CallSync(std::function<void()> f [[clang::annotate("rust::runs_on_caller")]]);

int nested_sync_bind_ok() {
  int local = 0;
  CallSync([&]() {
    RunSync(BindPtr(&TouchInt, &local));
  });
  return local;
}

int nested_async_bind_bad() {
  int local = 0;
  CallSync([&]() {
    PostAsync(BindPtr(&TouchInt, &local));
  });
  return local;
}
"#;
    let (fns, _) = run_oxidizer("nested_bounded_bind", "nbind.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["nested_sync_bind_ok"].verdict, "oxidizable");
    assert_eq!(map["nested_async_bind_bad"].verdict, "non_oxidizable");
}

#[test]
fn mixed_goto_labels_emit_deterministically() {
    let src = r#"
int mixed_gotos_ok(int x) {
  int acc = 0;
  if (x == 1) goto beta;
  if (x == 2) goto alpha;
alpha:
  acc += 1;
  if (acc < 3) goto alpha;
beta:
  acc += 10;
  if (acc < 20) goto beta;
  return acc;
}
"#;
    let mut outputs = Vec::new();
    for i in 0..6 {
        let (fns, rust_code) = run_oxidizer(
            &format!("mixed_goto_det_{i}"),
            "mgoto.cc",
            src,
            &[],
            &["-std=c++20"],
        );
        let map = by_name(&fns);
        assert_eq!(map["mixed_gotos_ok"].verdict, "oxidizable");
        let pos_alpha = rust_code
            .find("let mut __oxid_jmp_alpha: bool = false;")
            .expect("expected __oxid_jmp_alpha declaration");
        let pos_beta = rust_code
            .find("let mut __oxid_jmp_beta: bool = false;")
            .expect("expected __oxid_jmp_beta declaration");
        assert!(
            pos_alpha < pos_beta,
            "expected sorted mixed goto flags, got:\n{rust_code}"
        );
        outputs.push(rust_code);
    }
    for out in &outputs[1..] {
        assert_eq!(out, &outputs[0], "emitted Rust must be deterministic across runs");
    }
}

#[test]
fn unified_chrome_contracts_cover_inline_namespaces_and_audit_mode() {
    let src = r#"
#include <utility>

struct _JNIEnv {};

namespace base {
struct Feature {
  const char* const name;
  void* const tagged_state;
};
namespace internal {
class CheckedLock {};
template <class LockType>
class BasicAutoLock {
 public:
  explicit BasicAutoLock(LockType& lock);
  ~BasicAutoLock();
 private:
  LockType& lock_;
};
}  // namespace internal

namespace flat_tree_internal {
template <class K, class G, class C, class Cont>
class flat_tree {};
}  // namespace flat_tree_internal

template <typename Sig>
class OnceCallback;
template <typename R, typename... Args>
class OnceCallback<R(Args...)> {};

template <typename F, typename... Args>
inline OnceCallback<void()> BindOnce(F&&, Args&&...) {
  return {};
}

class ThreadPool {
 public:
  static bool PostTask(OnceCallback<void()> task);
};
}  // namespace base

namespace absl {
inline namespace lts_20250814 {
template <typename T, decltype(sizeof 0) N>
class InlinedVector {};
template <typename T>
class Span {
 public:
  T* data() const;
};
}  // namespace lts_20250814
}  // namespace absl

namespace blink {
class StringView {};
template <typename T>
class Vector {};
}  // namespace blink

void ext_use_jni(_JNIEnv* env);
bool observe_feature(const base::Feature& f);

static const base::Feature kDemoFeature{"Demo", nullptr};

bool read_base_feature_ok() {
  return observe_feature(kDemoFeature);
}

void pass_jni_env_ok(_JNIEnv* env) {
  ext_use_jni(env);
}

struct CheckedLockHolder {
  int read_locked_ok() const {
    base::internal::BasicAutoLock<base::internal::CheckedLock> g(lock_);
    return val_;
  }
  int read_unlocked_bad() const { return val_; }
  mutable base::internal::CheckedLock lock_;
  int val_ __attribute__((guarded_by(lock_))) = 0;
};

void post_inlined_vec_int_ok(absl::InlinedVector<int, 4> v) {
  base::ThreadPool::PostTask(
      base::BindOnce([](absl::InlinedVector<int, 4>) {}, std::move(v)));
}

void post_inlined_vec_ptr_bad(absl::InlinedVector<int*, 4> v) {
  base::ThreadPool::PostTask(
      base::BindOnce([](absl::InlinedVector<int*, 4>) {}, std::move(v)));
}

void post_flat_tree_int_ok(base::flat_tree_internal::flat_tree<int, int, int, int> t) {
  base::ThreadPool::PostTask(base::BindOnce(
      [](base::flat_tree_internal::flat_tree<int, int, int, int>) {}, std::move(t)));
}

void post_flat_tree_ptr_bad(base::flat_tree_internal::flat_tree<int*, int, int, int> t) {
  base::ThreadPool::PostTask(base::BindOnce(
      [](base::flat_tree_internal::flat_tree<int*, int, int, int>) {}, std::move(t)));
}

void post_blink_vec_int_ok(blink::Vector<int> v) {
  base::ThreadPool::PostTask(base::BindOnce([](blink::Vector<int>) {}, std::move(v)));
}

void post_blink_vec_ptr_bad(blink::Vector<int*> v) {
  base::ThreadPool::PostTask(base::BindOnce([](blink::Vector<int*>) {}, std::move(v)));
}

void post_absl_span_bad(absl::Span<int> s) {
  base::ThreadPool::PostTask(base::BindOnce([](absl::Span<int>) {}, s));
}

void post_blink_sv_bad(blink::StringView sv) {
  base::ThreadPool::PostTask(base::BindOnce([](blink::StringView) {}, sv));
}
"#;
    let (fns, _) = run_oxidizer(
        "unified_chrome",
        "uchrome.cc",
        src,
        &["--profile=chromium"],
        &["-std=c++20"],
    );
    let map = by_name(&fns);
    assert_eq!(map["read_base_feature_ok"].verdict, "oxidizable");
    assert_eq!(map["pass_jni_env_ok"].verdict, "oxidizable");
    assert_eq!(map["CheckedLockHolder::read_locked_ok"].verdict, "oxidizable");
    assert_eq!(map["CheckedLockHolder::read_unlocked_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_inlined_vec_int_ok"].verdict, "oxidizable");
    assert_eq!(map["post_inlined_vec_ptr_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_flat_tree_int_ok"].verdict, "oxidizable");
    assert_eq!(map["post_flat_tree_ptr_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_blink_vec_int_ok"].verdict, "oxidizable");
    assert_eq!(map["post_blink_vec_ptr_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_absl_span_bad"].verdict, "non_oxidizable");
    assert_eq!(map["post_blink_sv_bad"].verdict, "non_oxidizable");

    // Verify --audit-chrome-contracts reports hits without needing --report.
    let dir = TempDir::new("audit_contracts");
    let src_path = dir.path.join("probe.cc");
    let audit_path = dir.path.join("audit.json");
    fs::write(&src_path, src).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_oxidizer"));
    cmd.arg(&src_path)
        .arg("--audit-chrome-contracts")
        .arg(&audit_path)
        .arg("--")
        .arg("-std=c++20");
    if let Some(res_dir) = find_clang_resource_dir() {
        cmd.arg("-resource-dir").arg(res_dir);
    }
    let out = cmd.output().expect("run audit mode");
    assert!(
        out.status.success(),
        "audit failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let audit = fs::read_to_string(&audit_path).unwrap();
    assert!(audit.contains("\"type:base::Feature\""), "audit:\n{audit}");
    assert!(audit.contains("\"type:absl::InlinedVector\""), "audit:\n{audit}");
    assert!(audit.contains("\"type:base::flat_tree_internal::flat_tree\""), "audit:\n{audit}");
    assert!(audit.contains("\"type:base::internal::CheckedLock\""), "audit:\n{audit}");
    assert!(audit.contains("\"type:_JNIEnv\""), "audit:\n{audit}");
    assert!(audit.contains("\"func:base::BindOnce\""), "audit:\n{audit}");
    assert!(audit.contains("\"param:base::ThreadPool::PostTask\""), "audit:\n{audit}");
    assert!(audit.contains("\"unmatched_rules\": ["), "audit:\n{audit}");
}

#[test]
fn direct_call_hoists_owned_arg_with_aliased_mut_receiver() {
    let src = r#"
#include <algorithm>
#include <cstdlib>
#include <functional>
#include <memory>
#include <vector>

#define GUARDED_BY(x) __attribute__((guarded_by(x)))
#define REQUIRES(...) __attribute__((requires_capability(__VA_ARGS__)))

class [[clang::annotate("rust::lock")]] Lock {
 public:
  void Acquire();
  void Release();
};
class [[clang::annotate("rust::lock_guard")]] AutoLock {
 public:
  struct AlreadyAcquired {};
  explicit AutoLock(Lock& l);
  AutoLock(Lock& l, AlreadyAcquired);
  ~AutoLock();
 private:
  Lock& lock_;
};
class [[clang::annotate("rust::lock_release")]] AutoUnlock {
 public:
  explicit AutoUnlock(Lock& l);
  ~AutoUnlock();
 private:
  Lock& lock_;
};
template <typename T>
class [[clang::annotate("rust::guard")]] Guard {
 public:
  T* get() const;
  ~Guard();
};
template <typename T>
class [[clang::annotate("rust::box")]] Box {
 public:
  Guard<T> BorrowMut();
};
template <typename T>
class [[clang::annotate("rust::weak")]] Weak {
 public:
  T* get() const;
};

int sum2(int a, int b) { return a + b; }
void free_write_rev(int n, int* q) { *q += n; }

struct Counter {
  Lock lock_;
  Box<int> box_;
  Weak<int> weak_;
  std::vector<int> v;
  int x = 0;
  int y = 0;
  int guarded GUARDED_BY(lock_) = 0;

  int get_and_inc() {
    x += 1;
    return x;
  }
  int get_const() const { return x; }
  int clear_and_zero() {
    v.clear();
    return 0;
  }
  int* clear_and_ret_ptr() {
    v.clear();
    return &x;
  }
  void add(int val) { x += val; }
  void add2(int a, int b) { x += a + b; }
  void add_ref(const int& val) { x += val; }
  void take_int_and_mut_ptr(int a, int* q) { *q += a; x += a; }
  void take_mut_ptr_and_int(int* q, int a) { *q += a; x += a; }
  void take_mut_s_ptr_and_int(Counter* peer, int a) { peer->x += a; x += a; }
  void take_int_and_mut_s_ptr(int a, Counter* peer) { peer->x += a; x += a; }
  void locked_inc() REQUIRES(lock_) { guarded += 1; }

  void add_mut_call(Counter* other) {
    const int& r = other->x;
    (void)r;
    add(get_and_inc());
  }
  void add_post_inc(Counter* other) {
    const int& r = other->x;
    (void)r;
    add(x++);
  }
  void add_const_call(Counter* other) {
    const int& r = other->x;
    (void)r;
    add(get_const());
  }
  int add_const_call_live_alias_bad(Counter* other) {
    const int& r = other->x;
    add(get_const());
    return r;
  }
  void other_add_mut_this_call(Counter* other) {
    const int& r1 = x;
    const int& r2 = other->x;
    (void)r1;
    (void)r2;
    other->add(get_and_inc());
  }
  void add_ref_arg_bad(Counter* other) {
    const int& r = x;
    const int& r2 = other->x;
    (void)r2;
    add_ref(r);
  }

  // Valid multi-arg and mut-pointer-arg calls.
  void add2_const_calls_ok(Counter* other) {
    const int& r = other->x;
    (void)r;
    add2(get_const(), get_const());
  }
  void add2_vec_reads_ok() { add2(v[0], v[1]); }
  void add2_mut_and_lit_ok() { add2(get_and_inc(), 1); }
  void add2_post_inc_and_lit_ok() { add2(x++, 1); }
  void add2_std_math_ok() { add2(std::abs(x), std::min(x, y)); }
  void add2_stmt_expr_ok() {
    add2(({ int t = x; if (t > 0) t += 1; t; }), 1);
  }
  void add_weak_deref_ok() { add(*weak_.get()); }
  void valid_ptr_1(int* q) { take_int_and_mut_ptr(x + *q, q); }
  void valid_ptr_2(int* q) { take_mut_ptr_and_int(q, x + *q); }
  void valid_ptr_3() { int local = 42; take_int_and_mut_ptr(x + local, &local); }
  void valid_ptr_4(Counter* other) { take_mut_s_ptr_and_int(other, x + other->x); }
  void valid_ptr_5(Counter* other) { take_int_and_mut_s_ptr(x + other->x, other); }
  void valid_vec_data_and_size(std::vector<int>& vec) {
    take_mut_ptr_and_int(vec.data(), x + static_cast<int>(vec.size()));
  }
  void valid_size_and_vec_data(std::vector<int>& vec) {
    take_int_and_mut_ptr(x + static_cast<int>(vec.size()), vec.data());
  }
  void valid_vec_elem_ptr_and_size(std::vector<int>& vec) {
    take_mut_ptr_and_int(&vec[0], x + static_cast<int>(vec.size()));
  }
  void valid_unique_ptr_get_and_deref(std::unique_ptr<int>& up) {
    take_mut_ptr_and_int(up.get(), x + *up);
  }
  void valid_deref_and_unique_ptr_get(std::unique_ptr<int>& up) {
    take_int_and_mut_ptr(x + *up, up.get());
  }
  void valid_named_guard_param(Guard<int>& g) { add(*g.get() + x); }
  void valid_named_guard_add2(Guard<int>& g) { add2(*g.get() + x, y); }
  void valid_named_guard_array(Guard<int>* gp) { add(*gp[0].get() + x); }
  void valid_named_guard_ternary(bool c, Guard<int>& g1, Guard<int>& g2) {
    add(*(c ? g1 : g2).get() + x);
  }
  int valid_this_vec_ref_plus_idx() {
    const int& r = v[0];
    return r + v[1];
  }
  int valid_param_vec_ref_plus_idx(std::vector<int>& vec) {
    const int& r = vec[0];
    return r + vec[1];
  }
  int valid_this_vec_ref_plus_at() {
    const int& r = v[0];
    return r + v.at(1);
  }
  void valid_add2_ref_plus_x_and_vec_idx() {
    const int& r = v[0];
    add2(r + x, v[1]);
  }

  // Unsequenced / indeterminately-sequenced UAFs and guard/weak hazards.
  void bad_std_fn_ptr_aliased(Counter* other, const std::function<int*()>& fn_ptr) {
    const int& r = other->v[0];
    take_int_and_mut_ptr(x + r, fn_ptr());
  }
  void bad_noncall_mut_ptr_local_aliased(Counter* other) {
    const int& r = other->x;
    (void)r;
    int local = 1;
    const int& lr = local;
    take_int_and_mut_ptr(x + lr, (++local, &local));
  }
  void add_uaf_single_plus_bad(Counter* other) {
    const int& r = other->v[0];
    add(r + x + other->clear_and_zero());
  }
  void add_uaf_single_sum2_bad(Counter* other) {
    const int& r = other->v[0];
    add(sum2(r + x, other->clear_and_zero()));
  }
  void add2_uaf_nested_plus_bad(Counter* other) {
    const int& r = other->v[0];
    add2(r + other->clear_and_zero(), x);
  }
  void add2_uaf_other_bad(Counter* other) {
    const int& r = other->v[0];
    add2(r + get_const(), clear_and_zero());
  }
  void add2_uaf_self_bad(Counter* other) {
    const int& ro = other->x;
    (void)ro;
    const int& r = v[0];
    add2(r + x, clear_and_zero());
  }
  void add2_uaf_unaliased_bad() {
    const int& r = v[0];
    add2(r + get_const(), clear_and_zero());
  }
  void add2_uaf_other_mut_bad(Counter* other) {
    const int& r = other->v[0];
    add2(r + get_const(), other->clear_and_zero());
  }
  void take_ptr_mut_call_uaf_bad(Counter* other) {
    const int& r = other->v[0];
    take_mut_ptr_and_int(other->clear_and_ret_ptr(), r + get_const());
  }
  void guard_temp_multi_aliased_bad(Counter* other) {
    const int& r = other->x;
    (void)r;
    add2(x, *box_.BorrowMut().get());
  }
  void weak_temp_multi_uaf_aliased_bad(Counter* other) {
    const int& r = other->x;
    (void)r;
    add2(*weak_.get(), clear_and_zero());
  }

  // Aliased REQUIRES(lock_) checks.
  void locked_helper_with_dead_alias(Counter* other) {
    const int& r = other->x;
    (void)r;
    AutoLock g(lock_);
    locked_inc();
  }
  void locked_helper_on_other_bad(Counter* other) {
    const int& r = x;
    (void)r;
    AutoLock g(lock_);
    other->locked_inc();
  }
  int locked_helper_with_live_alias_bad(Counter* other) {
    const int& r = other->x;
    AutoLock g(lock_);
    locked_inc();
    return r;
  }
  void locked_helper_unlocked_aliased_bad(Counter* other) {
    const int& r = other->x;
    (void)r;
    AutoLock g(lock_);
    {
      AutoUnlock u(lock_);
      locked_inc();
    }
  }
  void locked_helper_manual_release_aliased_bad(Counter* other) {
    const int& r = other->x;
    (void)r;
    AutoLock g(lock_);
    lock_.Release();
    locked_inc();
  }
  void locked_helper_already_acquired_aliased_bad(Counter* other) {
    const int& r = other->x;
    (void)r;
    AutoLock g(lock_, AutoLock::AlreadyAcquired{});
    locked_inc();
  }
};

void free_uaf_single_plus_bad(Counter* p, Counter* q) {
  const int& r = q->v[0];
  p->add(r + p->x + q->clear_and_zero());
}

void valid_free_size_and_vec_data(std::vector<int>& vec) {
  free_write_rev(static_cast<int>(vec.size()), vec.data());
}

void valid_free_deref_and_up_get(std::unique_ptr<int>& up) {
  free_write_rev(*up, up.get());
}

void no_spurious_hoist_for_substring_match(Counter* a, int ab) {
  a->add(ab);
}
"#;
    let (fns, rs) = run_oxidizer("alias_mut_hoist", "counter.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["Counter::add_mut_call"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_post_inc"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_const_call"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["Counter::add_const_call_live_alias_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(map["Counter::other_add_mut_this_call"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_ref_arg_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_const_calls_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_vec_reads_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_mut_and_lit_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_post_inc_and_lit_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_std_math_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_stmt_expr_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_weak_deref_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_ptr_1"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_ptr_2"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_ptr_3"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_ptr_4"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_ptr_5"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_vec_data_and_size"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_size_and_vec_data"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_vec_elem_ptr_and_size"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_unique_ptr_get_and_deref"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_deref_and_unique_ptr_get"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_named_guard_param"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_named_guard_add2"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_named_guard_array"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_named_guard_ternary"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_this_vec_ref_plus_idx"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_param_vec_ref_plus_idx"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::valid_this_vec_ref_plus_at"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["Counter::valid_add2_ref_plus_x_and_vec_idx"].verdict, "oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(map["Counter::bad_std_fn_ptr_aliased"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["valid_free_size_and_vec_data"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["valid_free_deref_and_up_get"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["Counter::bad_noncall_mut_ptr_local_aliased"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(map["Counter::add_uaf_single_plus_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_uaf_single_sum2_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_uaf_nested_plus_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_uaf_other_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_uaf_self_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_uaf_unaliased_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add2_uaf_other_mut_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["Counter::take_ptr_mut_call_uaf_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["Counter::guard_temp_multi_aliased_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["Counter::weak_temp_multi_uaf_aliased_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(map["free_uaf_single_plus_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["Counter::locked_helper_with_dead_alias"].verdict, "oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["Counter::locked_helper_on_other_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["Counter::locked_helper_on_other_bad"]
            .verification
            .contains("call_requires_lock_of_other_object"),
        "verification: {}",
        map["Counter::locked_helper_on_other_bad"].verification
    );
    assert_eq!(
        map["Counter::locked_helper_with_live_alias_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["Counter::locked_helper_unlocked_aliased_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["Counter::locked_helper_unlocked_aliased_bad"]
            .verification
            .contains("call_without_required_lock"),
        "verification: {}",
        map["Counter::locked_helper_unlocked_aliased_bad"].verification
    );
    assert_eq!(
        map["Counter::locked_helper_manual_release_aliased_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["Counter::locked_helper_manual_release_aliased_bad"]
            .verification
            .contains("lock_state_not_tracked"),
        "verification: {}",
        map["Counter::locked_helper_manual_release_aliased_bad"].verification
    );
    assert_eq!(
        map["Counter::locked_helper_already_acquired_aliased_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["Counter::locked_helper_already_acquired_aliased_bad"]
            .verification
            .contains("lock_state_not_tracked"),
        "verification: {}",
        map["Counter::locked_helper_already_acquired_aliased_bad"].verification
    );
    assert_eq!(map["no_spurious_hoist_for_substring_match"].verdict, "oxidizable", "rs:\n{rs}");
    let fn_start = rs
        .find("pub fn __oxidized_counter_no_spurious_hoist_for_substring_match")
        .expect("missing emitted function");
    assert!(
        !rs[fn_start..].contains("__oxid_arg_0"),
        "spurious arg hoist on substring match:\n{}",
        &rs[fn_start..]
    );
}

#[test]
fn requires_lock_direct_call_honors_unlock_and_untracked() {
    let src = r#"
#define GUARDED_BY(x) __attribute__((guarded_by(x)))
#define REQUIRES(...) __attribute__((requires_capability(__VA_ARGS__)))

class [[clang::annotate("rust::lock")]] Lock {
 public:
  void Acquire();
  void Release();
};
class [[clang::annotate("rust::lock_guard")]] AutoLock {
 public:
  struct AlreadyAcquired {};
  explicit AutoLock(Lock& l);
  AutoLock(Lock& l, AlreadyAcquired);
  ~AutoLock();
 private:
  Lock& lock_;
};
class [[clang::annotate("rust::lock_release")]] AutoUnlock {
 public:
  explicit AutoUnlock(Lock& l);
  ~AutoUnlock();
 private:
  Lock& lock_;
};

struct LockCallee {
  Lock lock_;
  int guarded GUARDED_BY(lock_) = 0;

  void write_locked() REQUIRES(lock_) { guarded += 1; }

  void ok_held() {
    AutoLock g(lock_);
    write_locked();
  }
  void ok_after_unlock_scope() {
    AutoLock g(lock_);
    { AutoUnlock u(lock_); }
    write_locked();
  }
  void bad_while_unlocked() {
    AutoLock g(lock_);
    {
      AutoUnlock u(lock_);
      write_locked();
    }
  }
  void bad_after_manual_release() {
    AutoLock g(lock_);
    lock_.Release();
    write_locked();
  }
  void bad_already_acquired() {
    AutoLock g(lock_, AutoLock::AlreadyAcquired{});
    write_locked();
  }
  int bad_sync_lambda_while_unlocked() {
    AutoLock g(lock_);
    {
      AutoUnlock u(lock_);
      return ([&]() { return guarded; })();
    }
  }
};
"#;
    let (fns, rs) = run_oxidizer("lock_guard_active", "lock_guard.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["LockCallee::ok_held"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["LockCallee::ok_after_unlock_scope"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["LockCallee::bad_while_unlocked"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert!(
        map["LockCallee::bad_while_unlocked"]
            .verification
            .contains("call_without_required_lock"),
        "verification: {}",
        map["LockCallee::bad_while_unlocked"].verification
    );
    assert_eq!(
        map["LockCallee::bad_after_manual_release"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["LockCallee::bad_after_manual_release"]
            .verification
            .contains("lock_state_not_tracked"),
        "verification: {}",
        map["LockCallee::bad_after_manual_release"].verification
    );
    assert_eq!(map["LockCallee::bad_already_acquired"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert!(
        map["LockCallee::bad_already_acquired"]
            .verification
            .contains("lock_state_not_tracked"),
        "verification: {}",
        map["LockCallee::bad_already_acquired"].verification
    );
    assert_eq!(
        map["LockCallee::bad_sync_lambda_while_unlocked"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
}

#[test]
fn abseil_contracts_work_under_cpp_profile() {
    let src = r#"
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

#define ABSL_GUARDED_BY(x) __attribute__((guarded_by(x)))
#define ABSL_EXCLUSIVE_LOCKS_REQUIRED(...) \
  __attribute__((exclusive_locks_required(__VA_ARGS__)))

namespace absl {
inline namespace lts_20250814 {

class Mutex {
 public:
  void Lock();
  void Unlock();
  void AssertHeld() const;
  void AssertNotHeld() const;
};

class Condition {
 public:
  explicit Condition(const bool* b) {}
};

class MutexLock {
 public:
  explicit MutexLock(Mutex& mu);
  explicit MutexLock(Mutex* mu);
  explicit MutexLock(Mutex& mu, const Condition&);
  explicit MutexLock(Mutex* mu, const Condition&);
  ~MutexLock();
 private:
  Mutex& mu_;
};

class WriterMutexLock {
 public:
  explicit WriterMutexLock(Mutex& mu);
  explicit WriterMutexLock(Mutex* mu);
  explicit WriterMutexLock(Mutex& mu, const Condition&);
  ~WriterMutexLock();
 private:
  Mutex& mu_;
};

class ReaderMutexLock {
 public:
  explicit ReaderMutexLock(Mutex& mu) : mu_(mu) {}
  ~ReaderMutexLock() {}
 private:
  Mutex& mu_;
};

class ReleasableMutexLock {
 public:
  explicit ReleasableMutexLock(Mutex* mu) : mu_(mu) {}
  void Release();
  ~ReleasableMutexLock() {}
 private:
  Mutex* mu_;
};

class Notification {
 public:
  void Notify();
  bool HasBeenNotified() const;
 private:
  int state_ = 0;
};

class Duration {
 public:
  int64_t hi = 0;
  uint32_t lo = 0;
};

class Time {
 public:
  Duration rep;
};

class Status {
 public:
  Status();
  Status(const Status&);
  Status(Status&&) noexcept;
  ~Status();
 private:
  uintptr_t rep_ = 0;
};

template <typename T>
class StatusOr {
 public:
  StatusOr(T v) : val_(std::move(v)) {}
 private:
  T val_;
};

template <typename T, decltype(sizeof 0) N>
class InlinedVector {};

template <typename T>
class FixedArray {};

template <typename K, typename V>
class btree_map {};

template <typename T>
class Span {
 public:
  T* data() const;
};

template <typename Sig>
class FunctionRef {
 public:
  template <typename F>
  FunctionRef(const F&) {}
  void operator()() const;
};

namespace internal_any_invocable {
template <typename Sig>
class Impl {
 public:
  void operator()();
  void operator()() const;
};
}  // namespace internal_any_invocable

template <typename Sig>
class AnyInvocable : private internal_any_invocable::Impl<Sig> {
  using Impl = internal_any_invocable::Impl<Sig>;
 public:
  template <typename F>
  AnyInvocable(F&&) {}
  using Impl::operator();
};

}  // namespace lts_20250814
}  // namespace absl

void post_send(
    absl::AnyInvocable<void()> fn
        [[clang::annotate("rust::requires(Send + 'static)")]]);

void store_cb(
    absl::AnyInvocable<void()> fn
        [[clang::annotate("rust::requires('static)")]]);

struct AbslCounter {
  int read_ref_lock_ok() const {
    absl::MutexLock g(mu_);
    mu_.AssertHeld();
    return val_;
  }
  int read_ptr_lock_ok() const {
    absl::MutexLock g(&mu_);
    return val_;
  }
  void write_ptr_lock_ok(int x) {
    absl::MutexLock g(&mu_);
    val_ = x;
  }
  void write_writer_lock_ok(int x) {
    absl::WriterMutexLock g(mu_);
    val_ = x;
  }
  void helper_locked() ABSL_EXCLUSIVE_LOCKS_REQUIRED(mu_) {
    val_ += 1;
  }
  void call_helper_locked_ok() {
    absl::MutexLock g(mu_);
    helper_locked();
  }
  int read_unlocked_bad() const { return val_; }
  void write_reader_lock_bad(int x) {
    absl::ReaderMutexLock g(mu_);
    val_ = x;
  }
  void write_releasable_lock_bad(int x) {
    absl::ReleasableMutexLock g(&mu_);
    val_ = x;
  }
  void write_after_manual_unlock_bad(int x) {
    absl::MutexLock g(mu_);
    mu_.Unlock();
    val_ = x;
  }
  int read_ternary_lock_bad(bool flag, absl::Mutex& ext_mu) const {
    absl::MutexLock g(flag ? mu_ : ext_mu);
    return val_;
  }
  int read_writer_ternary_lock_bad(bool flag, absl::Mutex& ext_mu) const {
    absl::WriterMutexLock g(flag ? mu_ : ext_mu);
    return val_;
  }
  int read_cond_second_arg_lock_bad(absl::Mutex& ext_mu) const {
    static const bool kReady = true;
    absl::MutexLock g(ext_mu, (mu_.AssertNotHeld(), absl::Condition(&kReady)));
    return val_;
  }
  static absl::Mutex* pick_mutex(absl::Mutex* p);
  int read_helper_call_lock_bad() const {
    absl::MutexLock g(pick_mutex(&mu_));
    return val_;
  }
  mutable absl::Mutex mu_;
  int val_ ABSL_GUARDED_BY(mu_) = 0;
};

struct ReenterViaAbslCallable {
  int uaf_function_ref_bad(absl::FunctionRef<void()> cb) {
    const int& r = items_[0];
    cb();
    return r;
  }
  int uaf_any_invocable_const_bad(const absl::AnyInvocable<void() const>& cb) {
    const int& r = items_[0];
    cb();
    return r;
  }
  int uaf_refwrap_any_invocable_bad(const absl::AnyInvocable<void() const>& cb) {
    auto w = std::cref(cb);
    const int& r = items_[0];
    w();
    return r;
  }
  int uaf_refwrap_function_ref_bad(
      std::reference_wrapper<const absl::FunctionRef<void()>> w) {
    const int& r = items_[0];
    w();
    return r;
  }
  std::vector<int> items_;
};

struct LockWrapperCtor {
  absl::MutexLock g;
  explicit LockWrapperCtor(absl::Mutex* m) : g(m) {}
};
void lock_wrapper_local_mutex_escape_bad(LockWrapperCtor** out) {
  absl::Mutex local_mu;
  *out = new LockWrapperCtor(&local_mu);
}
void lock_unique_ptr_reset_uaf_bad() {
  auto mu = std::make_unique<absl::Mutex>();
  absl::MutexLock g(mu.get());
  mu.reset();
}
void lock_optional_reset_uaf_bad() {
  std::optional<absl::Mutex> opt;
  opt.emplace();
  absl::MutexLock g(&*opt);
  opt.reset();
}
struct LockedBoxObj {
  absl::Mutex mu_;
  int v_ ABSL_GUARDED_BY(mu_) = 0;
};
void lock_unique_ptr_field_reset_uaf_bad() {
  auto box = std::make_unique<LockedBoxObj>();
  absl::MutexLock g(&box->mu_);
  box.reset();
}
void lock_raw_alias_unique_ptr_reset_uaf_bad() {
  auto box = std::make_unique<LockedBoxObj>();
  LockedBoxObj* raw = box.get();
  absl::MutexLock g(&raw->mu_);
  box.reset();
}
void lock_ref_alias_unique_ptr_reset_uaf_bad() {
  auto box = std::make_unique<LockedBoxObj>();
  LockedBoxObj& ref = *box;
  absl::MutexLock g(ref.mu_);
  box.reset();
}
void lock_vector_elem_alias_clear_uaf_bad() {
  std::vector<LockedBoxObj> vec(1);
  LockedBoxObj* raw = &vec[0];
  absl::MutexLock g(&raw->mu_);
  vec.clear();
}
void lock_delete_param_under_guard_uaf_bad(LockedBoxObj* p) {
  absl::MutexLock g(&p->mu_);
  delete p;
}

class [[clang::annotate("rust::lock_guard")]] MovableRefGuard {
 public:
  explicit MovableRefGuard(absl::Mutex& m);
  MovableRefGuard(MovableRefGuard&&);
  ~MovableRefGuard();
 private:
  absl::Mutex* m_;
};
MovableRefGuard return_movable_ref_guard_local_bad() {
  absl::Mutex local_mu;
  MovableRefGuard g(local_mu);
  return g;
}
void movable_ref_guard_box_reset_uaf_bad() {
  auto box = std::make_unique<LockedBoxObj>();
  MovableRefGuard g(box->mu_);
  box.reset();
}
void movable_ref_guard_out_param_uaf_bad(std::optional<MovableRefGuard>& out) {
  absl::Mutex local_mu;
  MovableRefGuard g(local_mu);
  out.emplace(std::move(g));
}

struct [[clang::annotate("rust::drop_cancels")]] ContractCallableBase {
  void operator()() const;
};
struct [[clang::annotate("rust::fn_mut")]] DerivedContractCallable : ContractCallableBase {
  using ContractCallableBase::operator();
};
struct ReenterViaDerivedCallable {
  int reenter_derived_val_bad(const DerivedContractCallable& d) {
    int& r = items_[0];
    d();
    return r;
  }
  int reenter_derived_ptr_bad(const DerivedContractCallable* p) {
    int& r = items_[0];
    p->operator()();
    return r;
  }
  std::vector<int> items_;
};

class [[clang::annotate("rust::lock_guard")]] ExtMovableGuard {
 public:
  explicit ExtMovableGuard(absl::Mutex* m);
  ExtMovableGuard(ExtMovableGuard&&);
  ~ExtMovableGuard();
 private:
  absl::Mutex* m_;
};
void external_take_guard(ExtMovableGuard g);
struct MovableGuardHolder {
  absl::Mutex mu_;
  ExtMovableGuard return_this_direct_bad() { return ExtMovableGuard(&mu_); }
  ExtMovableGuard return_this_local_bad() {
    ExtMovableGuard g(&mu_);
    return g;
  }
  void move_this_local_to_ext_bad() {
    ExtMovableGuard g(&mu_);
    external_take_guard(std::move(g));
  }
  ExtMovableGuard return_local_mutex_bad() {
    absl::Mutex m;
    ExtMovableGuard g(&m);
    return g;
  }
  void move_local_mutex_to_ext_bad() {
    absl::Mutex m;
    ExtMovableGuard g(&m);
    external_take_guard(std::move(g));
  }
};

int invoke_local_any_invocable_ok() {
  int local = 0;
  absl::AnyInvocable<void()> cb([&local]() { local += 1; });
  cb();
  return local;
}

void post_status_and_time_ok(absl::Status s, absl::Duration d, absl::Time t) {
  post_send([s = std::move(s), d, t]() {});
}

void post_status_or_int_ok(absl::StatusOr<int> v) {
  post_send([v = std::move(v)]() {});
}

void post_status_or_ptr_bad(absl::StatusOr<int*> v) {
  post_send([v = std::move(v)]() {});
}

void post_btree_int_ok(absl::btree_map<int, int> m) {
  post_send([m = std::move(m)]() {});
}

void post_btree_ptr_bad(absl::btree_map<int, int*> m) {
  post_send([m = std::move(m)]() {});
}

void post_fixed_array_int_ok(absl::FixedArray<int> a) {
  post_send([a = std::move(a)]() {});
}

void post_span_bad(absl::Span<int> s) {
  post_send([s]() {});
}

void post_notification_ok(std::unique_ptr<absl::Notification> n) {
  post_send([n = std::move(n)]() {});
}

void post_function_ref_bad(absl::FunctionRef<void()> fn) {
  post_send([fn]() {});
}

void escape_local_ref_in_any_invocable_bad() {
  int local = 1;
  store_cb([&local]() { local += 1; });
}

static absl::Mutex g_mu;
static int g_shared_count = 0;
void bump_guarded_static_unknown() {
  absl::MutexLock g(g_mu);
  g_shared_count += 1;
}

void observe_status_static_ok(const absl::Status& s);
static const absl::Status kOkStatus{};
void read_static_status_ok() {
  observe_status_static_ok(kOkStatus);
}
"#;
    // Pure --profile=cpp (no --profile=chromium): Abseil contracts must be active.
    let (fns, rs) = run_oxidizer(
        "abseil_cpp",
        "abseil_cpp.cc",
        src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let map = by_name(&fns);
    assert_eq!(map["AbslCounter::read_ref_lock_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::read_ptr_lock_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::write_ptr_lock_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::write_writer_lock_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::call_helper_locked_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::read_unlocked_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["AbslCounter::write_reader_lock_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["AbslCounter::write_releasable_lock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["AbslCounter::write_after_manual_unlock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["AbslCounter::read_ternary_lock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["AbslCounter::read_writer_ternary_lock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["AbslCounter::read_cond_second_arg_lock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["AbslCounter::read_helper_call_lock_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["ReenterViaAbslCallable::uaf_function_ref_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["ReenterViaAbslCallable::uaf_any_invocable_const_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["ReenterViaAbslCallable::uaf_refwrap_any_invocable_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(
        map["ReenterViaAbslCallable::uaf_refwrap_function_ref_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    for name in [
        "lock_wrapper_local_mutex_escape_bad",
        "lock_unique_ptr_reset_uaf_bad",
        "lock_optional_reset_uaf_bad",
        "lock_unique_ptr_field_reset_uaf_bad",
        "lock_raw_alias_unique_ptr_reset_uaf_bad",
        "lock_ref_alias_unique_ptr_reset_uaf_bad",
        "lock_vector_elem_alias_clear_uaf_bad",
        "lock_delete_param_under_guard_uaf_bad",
        "return_movable_ref_guard_local_bad",
        "movable_ref_guard_box_reset_uaf_bad",
        "movable_ref_guard_out_param_uaf_bad",
        "ReenterViaDerivedCallable::reenter_derived_val_bad",
        "ReenterViaDerivedCallable::reenter_derived_ptr_bad",
        "MovableGuardHolder::return_this_direct_bad",
        "MovableGuardHolder::return_this_local_bad",
        "MovableGuardHolder::move_this_local_to_ext_bad",
        "MovableGuardHolder::return_local_mutex_bad",
        "MovableGuardHolder::move_local_mutex_to_ext_bad",
    ] {
        assert_eq!(map[name].verdict, "non_oxidizable", "{name}\nrs:\n{rs}");
    }
    assert_eq!(map["invoke_local_any_invocable_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_status_and_time_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_status_or_int_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_status_or_ptr_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_btree_int_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_btree_ptr_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_fixed_array_int_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_span_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_notification_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["post_function_ref_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["escape_local_ref_in_any_invocable_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(map["bump_guarded_static_unknown"].verdict, "unknown", "rs:\n{rs}");
    assert_eq!(map["read_static_status_ok"].verdict, "oxidizable", "rs:\n{rs}");

    // With --no-default-contracts, built-in Abseil contracts must be inactive.
    let (fns_off, _) = run_oxidizer(
        "abseil_cpp_off",
        "abseil_cpp_off.cc",
        src,
        &["--profile=cpp", "--no-default-contracts"],
        &["-std=c++20"],
    );
    let map_off = by_name(&fns_off);
    assert_eq!(map_off["post_status_and_time_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["post_btree_int_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["post_notification_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["bump_guarded_static_unknown"].verdict, "non_oxidizable");

    // A static absl::Notification must not downgrade unrelated unsynchronized
    // static writes to `unknown` (Notification is not a mutex/once_flag).
    let notif_src = r#"
namespace absl {
inline namespace lts_20250814 {
class Notification {
 public:
  Notification();
  void Notify();
};
}  // namespace lts_20250814
}  // namespace absl

static absl::Notification g_ready;
static int g_counter = 0;

void unsync_write_with_notification_bad() {
  g_counter += 1;
}
"#;
    let (nfns, nrs) = run_oxidizer(
        "abseil_notification_static",
        "abseil_notif.cc",
        notif_src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let nmap = by_name(&nfns);
    assert_eq!(
        nmap["unsync_write_with_notification_bad"].verdict, "non_oxidizable",
        "rs:\n{nrs}"
    );
}

#[test]
fn standalone_eleven_canonical_archetypes() {
    let src = r#"
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

class [[clang::annotate("rust::send"), clang::annotate("rust::sync"), clang::annotate("rust::lock")]] Mutex {
 public:
  void Lock();
  void Unlock();
};

class [[clang::annotate("rust::lock_guard")]] LockGuard {
 public:
  explicit LockGuard(Mutex& mu) : mu_(mu) {}
  ~LockGuard() {}
 private:
  Mutex& mu_;
};

template <typename T>
class [[gsl::Pointer, clang::annotate("rust::raw_ptr")]] RawPtr {
 public:
  RawPtr() = default;
  explicit RawPtr(T* p) : ptr_(p) {}
  T* get() const { return ptr_; }
  T* operator->() const { return ptr_; }
  T& operator*() const { return *ptr_; }
 private:
  T* ptr_ = nullptr;
};

template <typename T>
class [[gsl::Pointer, clang::annotate("rust::raw_ptr")]] RawRef {
 public:
  explicit RawRef(T& r) : ptr_(&r) {}
  T& get() const { return *ptr_; }
 private:
  T* ptr_;
};

class [[clang::annotate("rust::rc"), clang::annotate("rust::rc_atomic")]] AtomicRefBase {};
class [[clang::annotate("rust::rc")]] NonAtomicRefBase {};

template <typename T>
class [[clang::annotate("rust::rc")]] Rc {
 public:
  T* get() const { return ptr_; }
  T* operator->() const { return ptr_; }
  T& operator*() const { return *ptr_; }
 private:
  T* ptr_ = nullptr;
};

template <typename T>
class [[clang::annotate("rust::weak")]] WeakPtr {
 public:
  T* get() const { return ptr_; }
 private:
  T* ptr_ = nullptr;
};

template <typename T>
class [[clang::annotate("rust::lazy_lock")]] LazyLock {
 public:
  T* get();
  T* operator->();
};

[[clang::annotate("rust::posts_only")]] void post_send(
    std::function<void()> fn [[clang::annotate("rust::requires(Send + 'static)")]]);
[[clang::annotate("rust::posts_only")]] void post_static(
    std::function<void()> fn [[clang::annotate("rust::requires('static)")]]);
void observe_int(int x);
void observe_sv(std::string_view sv);

// Archetype 1: Partial locking (GUARDED_BY mixed with unguarded field; `this` handed to worker).
struct WorkerRef {
  void Initialize(void* s);
};
struct PartialLockOwner {
  void arch01_partial_lock_this_handoff_bad(WorkerRef* r) {
    LockGuard g(mu_);
    playing_ = true;
    r->Initialize(this);
  }
  Mutex mu_;
  bool playing_ GUARDED_BY(mu_) = false;
  int unguarded_ = 0;
};

// Archetype 2: Unsynchronized container shared across threads via RawRef adapter.
struct MapOwner {
  std::map<int, int> entries_;
};
struct MapAdapter {
  RawRef<MapOwner> owner_;
};
void arch02_raw_ref_adapter_cross_thread_bad(MapAdapter adapter) {
  post_send([adapter]() { observe_int(static_cast<int>(adapter.owner_.get().entries_.size())); });
}

// Archetype 3: RefCountedThreadSafe (Arc) object with unguarded field shared across threads.
struct ArcState : AtomicRefBase {
  int count_ = 0;
};
struct ArcConstState : AtomicRefBase {
  const int id_ = 7;
};
void arch03_arc_unguarded_member_mutation_bad(Rc<ArcState> s) {
  post_send([s]() { s->count_ += 1; });
}
void arch03_arc_const_read_ok(Rc<ArcConstState> s) {
  post_send([s]() { observe_int(s->id_); });
}

// Archetype 4: Process-wide LazyLock/NoDestructor container mutated without sync.
void arch04_lazy_lock_static_vector_mutation_bad(int v) {
  static LazyLock<std::vector<int>> g_items;
  g_items->push_back(v);
}

// Archetype 5: Pointer into GUARDED_BY map escapes lock guard scope.
struct GuardedMap {
  const int* arch05_lock_guard_map_ptr_escape_bad(const int& k) const {
    LockGuard g(mu_);
    auto it = m_.find(k);
    return it != m_.end() ? &it->second : nullptr;
  }
  int arch05_lock_guard_copy_ok(const int& k) const {
    LockGuard g(mu_);
    auto it = m_.find(k);
    return it != m_.end() ? it->second : 0;
  }
  std::string_view arch05_lock_guard_string_view_escape_bad() const {
    LockGuard g(mu_);
    std::string_view sv = label_;
    return sv;
  }
  mutable Mutex mu_;
  std::map<int, int> m_ GUARDED_BY(mu_);
  std::string label_ GUARDED_BY(mu_);
};

// Archetype 6: WeakPtr (!Send) crossed to another thread.
struct WeakTarget {
  int v = 0;
};
void arch06_weak_ptr_cross_thread_bad(WeakPtr<WeakTarget> w) {
  post_send([w]() { (void)w.get(); });
}

// Archetype 7: Sequence-affine type with user-defined dtor (!Send) crossed to worker.
struct SeqAffineResource {
  ~SeqAffineResource();
  int handle = 0;
};
void arch07_sequence_affine_dtor_cross_thread_bad(SeqAffineResource res) {
  post_send([r = std::move(res)]() { observe_int(r.handle); });
}

// Archetype 8: Non-atomic RefCounted (Rc) shared across threads.
struct NonAtomicNode : NonAtomicRefBase {
  int v = 0;
};
void arch08_non_atomic_rc_cross_thread_bad(Rc<NonAtomicNode> n) {
  post_send([n]() { observe_int(n->v); });
}

// Archetype 9: Non-owning pointer bound into 'static callback outliving owner.
struct CallbackOwner {
  void arch09_unretained_pointer_callback_escape_bad() {
    RawPtr<CallbackOwner> self(this);
    post_static([self]() { observe_int(self->v_); });
  }
  int v_ = 0;
};

// Archetype 10: Container iterator bound into 'static callback across mutation.
void arch10_set_iterator_bound_across_erase_bad(const std::set<int>& s, int x) {
  auto it = s.find(x);
  if (it != s.end()) {
    post_static([it]() { observe_int(*it); });
  }
}

// Archetype 11: std::string_view over stack std::string crosses async post.
void arch11_stack_string_view_across_post_bad() {
  std::string local = "ephemeral";
  std::string_view sv = local;
  post_static([sv]() { observe_sv(sv); });
}

// Positive control: owned value sent across threads.
void arch_control_owned_send_ok(int x) {
  post_send([x]() { observe_int(x); });
}
"#;
    let (fns, rs) = run_oxidizer(
        "eleven_archetypes",
        "eleven_archetypes.cc",
        src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let map = by_name(&fns);
    let must_reject: &[(&str, &[&str])] = &[
        ("PartialLockOwner::arch01_partial_lock_this_handoff_bad", &["E0499", "E0521"]),
        ("arch02_raw_ref_adapter_cross_thread_bad", &["E0521", "E0277"]),
        ("arch03_arc_unguarded_member_mutation_bad", &["E0277", "E0596"]),
        ("arch04_lazy_lock_static_vector_mutation_bad", &["E0133", "E0596"]),
        ("GuardedMap::arch05_lock_guard_map_ptr_escape_bad", &["E0515", "E0521", "E0597"]),
        ("GuardedMap::arch05_lock_guard_string_view_escape_bad", &["E0515", "E0597"]),
        ("arch06_weak_ptr_cross_thread_bad", &["E0277"]),
        ("arch07_sequence_affine_dtor_cross_thread_bad", &["E0277"]),
        ("arch08_non_atomic_rc_cross_thread_bad", &["E0277"]),
        ("CallbackOwner::arch09_unretained_pointer_callback_escape_bad", &["E0521", "E0308"]),
        ("arch10_set_iterator_bound_across_erase_bad", &["E0521", "E0502", "E0597"]),
        ("arch11_stack_string_view_across_post_bad", &["E0597", "E0521"]),
    ];
    for &(name, expected_codes) in must_reject {
        let entry = map
            .get(name)
            .unwrap_or_else(|| panic!("missing function {name} in report"));
        assert_eq!(
            entry.verdict, "non_oxidizable",
            "{name} expected non_oxidizable, got {} ({})\nrs:\n{rs}",
            entry.verdict, entry.verification
        );
        assert!(
            entry.diag_codes.iter().any(|c| expected_codes.contains(&c.as_str())),
            "{name} expected one of {expected_codes:?}, got {:?} ({})\nrs:\n{rs}",
            entry.diag_codes,
            entry.verification
        );
    }
    let must_accept = [
        "arch03_arc_const_read_ok",
        "GuardedMap::arch05_lock_guard_copy_ok",
        "arch_control_owned_send_ok",
    ];
    for name in must_accept {
        let entry = map
            .get(name)
            .unwrap_or_else(|| panic!("missing function {name} in report"));
        assert_eq!(
            entry.verdict, "oxidizable",
            "{name} expected oxidizable, got {} ({})\nrs:\n{rs}",
            entry.verdict, entry.verification
        );
    }
    assert!(
        rs.contains("g.lock_held()"),
        "expected Archetype 5 map iterator to borrow g.lock_held():\n{rs}"
    );
}

#[test]
fn mojo_shared_remote_proxy_still_requires_send_and_ternary_unlock_fails_closed() {
    let dir = TempDir::new("mojo_shared_remote_proxy");
    let mojom_h = dir.path.join("demo.mojom.h");
    fs::write(
        &mojom_h,
        r#"
#pragma once
namespace base {
template <typename Sig>
class OnceCallback {
 public:
  void Run();
};
template <typename T>
class WeakPtr {};
template <typename T>
class WeakPtrFactory {
 public:
  WeakPtr<T> GetWeakPtr();
};
template <typename F, typename... Args>
OnceCallback<void()> BindOnce(F&&, Args&&...);
}  // namespace base

namespace demo::mojom {
class Service {
 public:
  using FetchCallback = base::OnceCallback<void()>;
  virtual void Fetch(FetchCallback callback) = 0;
};
class ServiceProxy : public Service {
 public:
  void Fetch(FetchCallback callback) override;
};
}  // namespace demo::mojom

namespace mojo {
template <typename I>
class Remote {
 public:
  demo::mojom::ServiceProxy* get() const;
  demo::mojom::ServiceProxy* operator->() const;
};
template <typename I>
class SharedRemote {
 public:
  demo::mojom::ServiceProxy* get() const;
  demo::mojom::ServiceProxy* operator->() const;
};
}  // namespace mojo

namespace base {
class Lock {
 public:
  void Acquire();
  void Release();
};
}  // namespace base

struct HeaderLockHolder {
  void HeaderInlineUnlock() { lock_.Release(); }
  mutable base::Lock lock_;
};
"#,
    )
    .unwrap();
    let src = r#"
#include "demo.mojom.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

namespace base {
namespace internal {
template <typename L>
class BasicAutoLock {
 public:
  struct AlreadyAcquired {};
  explicit BasicAutoLock(L& l);
  BasicAutoLock(L& l, AlreadyAcquired);
  ~BasicAutoLock();
 private:
  L& l_;
};
template <typename L>
class BasicAutoUnlock {
 public:
  explicit BasicAutoUnlock(L& l);
  ~BasicAutoUnlock();
 private:
  L& l_;
};
}  // namespace internal
}  // namespace base

void swap_proxies(demo::mojom::ServiceProxy*& a, demo::mojom::ServiceProxy*& b);
demo::mojom::ServiceProxy* get_shared_proxy();

struct ProxyRefBox {
  demo::mojom::ServiceProxy*& ref;
};

void OnFreeFetch(base::WeakPtr<int>);

void cached_remote_weak_ok(mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_ternary_reassign_bad(
    bool flag, mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  demo::mojom::ServiceProxy* scratch = nullptr;
  (flag ? p : scratch) = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_comma_reassign_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  (void(0), p) = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_ternary_alias_bad(
    bool flag, mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  demo::mojom::ServiceProxy* scratch = nullptr;
  auto*& alias = flag ? p : scratch;
  alias = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_aggregate_alias_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  ProxyRefBox box{p};
  box.ref = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_swap_ternary_bad(
    bool flag, mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  demo::mojom::ServiceProxy* scratch = nullptr;
  demo::mojom::ServiceProxy* sp = get_shared_proxy();
  swap_proxies(flag ? p : scratch, sp);
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_lambda_init_capture_ref_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  [=, &alias = p]() { alias = get_shared_proxy(); }();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_lambda_init_capture_box_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  [=, box = ProxyRefBox{p}]() { box.ref = get_shared_proxy(); }();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_lambda_init_capture_addr_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  [=, pp = &p]() { *pp = get_shared_proxy(); }();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
struct DeepL0 { demo::mojom::ServiceProxy*& ref; };
struct DeepL1 { DeepL0 x; };
struct DeepL2 { DeepL1 x; };
struct DeepL3 { DeepL2 x; };
struct DeepL4 { DeepL3 x; };
struct DeepL5 { DeepL4 x; };
void cached_remote_deep_aggregate_alias_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    DeepL5 b{p};
    b.x.x.x.x.x.ref = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_array_aggregate_alias_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    ProxyRefBox arr[1] = {p};
    arr[0].ref = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_paren_aggregate_var_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    ProxyRefBox box(p);
    box.ref = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_paren_aggregate_temp_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  ProxyRefBox(p).ref = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_paren_aggregate_binding_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    auto [r] = ProxyRefBox(p);
    r = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
template <typename T>
struct TBox { T r; };
template <typename T>
struct TRefBox { T& r; };
template <typename T>
struct TBaseRef { T& r; };
struct TDerivedRefProxy : TBaseRef<demo::mojom::ServiceProxy*> {};
void cached_remote_template_tbox_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    TBox<demo::mojom::ServiceProxy*&> b{p};
    b.r = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_template_trefbox_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    TRefBox<demo::mojom::ServiceProxy*> b{p};
    b.r = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_template_derived_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    TDerivedRefProxy d{{p}};
    d.r = get_shared_proxy();
  }
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
int mutate_proxy_helper(demo::mojom::ServiceProxy*& p);
void cached_remote_lambda_init_capture_helper_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  auto lam = [x = mutate_proxy_helper(p)]() { (void)x; };
  (void)lam;
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}
void cached_remote_cstyle_const_cast_bad(
    mojo::Remote<demo::mojom::Service>& remote, base::WeakPtr<int> wp) {
  auto* p = remote.get();
  auto* const& cr = p;
  (demo::mojom::ServiceProxy*&)(cr) = get_shared_proxy();
  p->Fetch(base::BindOnce(&OnFreeFetch, wp));
}

struct AdoptTag {};
class [[clang::annotate("rust::lock_guard")]] AdoptableGuard {
 public:
  AdoptableGuard(base::Lock& l, AdoptTag);
  ~AdoptableGuard();
 private:
  base::Lock& l_;
};
struct UnlockWrap {
  base::internal::BasicAutoUnlock<base::Lock> u;
};

void helper_release_lock(base::Lock& l) { l.Release(); }
void external_unlock_lock(base::Lock& l);

struct MojoClient : HeaderLockHolder {
  void OnFetch() {}
  void remote_weak_ok() {
    remote_->Fetch(base::BindOnce(&MojoClient::OnFetch, weak_.GetWeakPtr()));
  }
  void shared_remote_weak_bad() {
    shared_remote_->Fetch(base::BindOnce(&MojoClient::OnFetch, weak_.GetWeakPtr()));
  }
  void raw_proxy_weak_bad(demo::mojom::ServiceProxy* p) {
    p->Fetch(base::BindOnce(&MojoClient::OnFetch, weak_.GetWeakPtr()));
  }
  void ternary_unlock_bad(bool flag, base::Lock& other) {
    base::internal::BasicAutoLock<base::Lock> g(lock_);
    base::internal::BasicAutoUnlock<base::Lock> u(flag ? lock_ : other);
    val_ += 1;
  }
  int ternary_unlock_ptr_across_bad(bool flag, base::Lock& other) const {
    base::internal::BasicAutoLock<base::Lock> g(lock_);
    const int* p = &val_;
    {
      base::internal::BasicAutoUnlock<base::Lock> u(flag ? lock_ : other);
    }
    return *p;
  }
  static base::Lock& get_any_lock();
  void indirect_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g(lock_);
    base::internal::BasicAutoUnlock<base::Lock> u(get_any_lock());
    val_ += 1;
  }
  int indirect_unlock_ptr_across_bad() const {
    base::internal::BasicAutoLock<base::Lock> g(lock_);
    const int* p = &val_;
    {
      base::internal::BasicAutoUnlock<base::Lock> u(get_any_lock());
    }
    return *p;
  }
  void already_acquired_indirect_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    {
      base::internal::BasicAutoLock<base::Lock> g1(
          get_any_lock(), base::internal::BasicAutoLock<base::Lock>::AlreadyAcquired());
    }
    val_ = 42;
  }
  void manual_indirect_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    get_any_lock().Release();
    val_ = 42;
  }
  void lambda_iife_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    [&]() { lock_.Release(); }();
    val_ = 42;
  }
  void lambda_iife_already_acquired_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    [&]() {
      base::internal::BasicAutoLock<base::Lock> adopted(
          lock_, base::internal::BasicAutoLock<base::Lock>::AlreadyAcquired());
    }();
    val_ = 42;
  }
  void unlock_me() { lock_.Release(); }
  void helper_fn_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    helper_release_lock(lock_);
    val_ = 42;
  }
  void external_fn_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    external_unlock_lock(lock_);
    val_ = 42;
  }
  void method_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    unlock_me();
    val_ = 42;
  }
  void temp_auto_unlock_comma_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    (base::internal::BasicAutoUnlock<base::Lock>(lock_), val_ = 42);
  }
  void wrapped_auto_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    UnlockWrap w{base::internal::BasicAutoUnlock<base::Lock>(lock_)};
    val_ = 42;
  }
  void init_capture_auto_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    auto lam = [x = (base::internal::BasicAutoUnlock<base::Lock>(lock_), val_ = 42)]() {
      (void)x;
    };
    (void)lam;
  }
  void member_fn_ptr_lock_release_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    void (base::Lock::*mp)() = &base::Lock::Release;
    (lock_.*mp)();
    val_ = 42;
  }
  void member_fn_ptr_this_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    void (MojoClient::*mp)() = &MojoClient::unlock_me;
    (this->*mp)();
    val_ = 42;
  }
  void header_inline_unlock_bad() {
    base::internal::BasicAutoLock<base::Lock> g0(lock_);
    HeaderInlineUnlock();
    val_ = 42;
  }
  void external_adopt_tag_bad() {
    AdoptableGuard g(lock_, AdoptTag{});
    val_ = 42;
  }
  void external_unlock_no_active_guard_ok(base::Lock& ext) {
    base::internal::BasicAutoUnlock<base::Lock> u(ext);
  }
  mojo::Remote<demo::mojom::Service> remote_;
  mojo::SharedRemote<demo::mojom::Service> shared_remote_;
  base::WeakPtrFactory<MojoClient> weak_;
  int val_ GUARDED_BY(lock_) = 0;
};
"#;
    let inc = format!("-I{}", dir.path.display());
    let (fns, rs) = run_oxidizer(
        "mojo_shared_remote_proxy_cc",
        "client.cc",
        src,
        &["--profile=chromium"],
        &["-std=c++20", &inc],
    );
    let map = by_name(&fns);
    assert_eq!(map["MojoClient::remote_weak_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["cached_remote_weak_ok"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["MojoClient::shared_remote_weak_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert!(
        map["MojoClient::shared_remote_weak_bad"].diag_codes.iter().any(|c| c == "E0277"),
        "expected E0277 for SharedRemote WeakPtr reply, got {:?}",
        map["MojoClient::shared_remote_weak_bad"].diag_codes
    );
    assert_eq!(map["MojoClient::raw_proxy_weak_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    for name in [
        "cached_remote_ternary_reassign_bad",
        "cached_remote_comma_reassign_bad",
        "cached_remote_ternary_alias_bad",
        "cached_remote_aggregate_alias_bad",
        "cached_remote_swap_ternary_bad",
        "cached_remote_lambda_init_capture_ref_bad",
        "cached_remote_lambda_init_capture_box_bad",
        "cached_remote_lambda_init_capture_addr_bad",
        "cached_remote_deep_aggregate_alias_bad",
        "cached_remote_array_aggregate_alias_bad",
        "cached_remote_paren_aggregate_var_bad",
        "cached_remote_paren_aggregate_temp_bad",
        "cached_remote_paren_aggregate_binding_bad",
        "cached_remote_template_tbox_bad",
        "cached_remote_template_trefbox_bad",
        "cached_remote_template_derived_bad",
        "cached_remote_lambda_init_capture_helper_bad",
    ] {
        assert_eq!(map[name].verdict, "non_oxidizable", "{name}\nrs:\n{rs}");
        assert!(
            map[name].diag_codes.iter().any(|c| c == "E0277"),
            "expected E0277 for {name}, got {:?}\nrs:\n{rs}",
            map[name].diag_codes
        );
    }
    assert_ne!(
        map["cached_remote_cstyle_const_cast_bad"].verdict, "oxidizable",
        "rs:\n{rs}"
    );
    assert_eq!(map["MojoClient::ternary_unlock_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["MojoClient::ternary_unlock_ptr_across_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["MojoClient::ternary_unlock_ptr_across_bad"]
            .diag_codes
            .iter()
            .any(|c| c == "E0502"),
        "expected E0502 on pointer crossing ternary unlock, got {:?}\nrs:\n{rs}",
        map["MojoClient::ternary_unlock_ptr_across_bad"].diag_codes
    );
    assert_eq!(map["MojoClient::indirect_unlock_bad"].verdict, "non_oxidizable", "rs:\n{rs}");
    assert_eq!(
        map["MojoClient::indirect_unlock_ptr_across_bad"].verdict, "non_oxidizable",
        "rs:\n{rs}"
    );
    assert!(
        map["MojoClient::indirect_unlock_ptr_across_bad"]
            .diag_codes
            .iter()
            .any(|c| c == "E0502"),
        "expected E0502 on pointer crossing indirect unlock, got {:?}\nrs:\n{rs}",
        map["MojoClient::indirect_unlock_ptr_across_bad"].diag_codes
    );
    for name in [
        "MojoClient::already_acquired_indirect_unlock_bad",
        "MojoClient::manual_indirect_release_bad",
        "MojoClient::lambda_iife_release_bad",
        "MojoClient::lambda_iife_already_acquired_bad",
        "MojoClient::helper_fn_release_bad",
        "MojoClient::external_fn_release_bad",
        "MojoClient::method_release_bad",
        "MojoClient::temp_auto_unlock_comma_bad",
        "MojoClient::wrapped_auto_unlock_bad",
        "MojoClient::init_capture_auto_unlock_bad",
        "MojoClient::member_fn_ptr_lock_release_bad",
        "MojoClient::member_fn_ptr_this_unlock_bad",
        "MojoClient::header_inline_unlock_bad",
        "MojoClient::external_adopt_tag_bad",
    ] {
        assert_eq!(map[name].verdict, "non_oxidizable", "{name}\nrs:\n{rs}");
    }
    assert_eq!(
        map["MojoClient::external_unlock_no_active_guard_ok"].verdict, "oxidizable",
        "rs:\n{rs}"
    );
}

#[test]
fn guard_dtor_cast_macro_and_lock_init_capture_regressions() {
    let dir = TempDir::new("guard_cast_lock_regs");
    fs::write(
        dir.path.join("demo.mojom.h"),
        r#"
namespace base {
template <typename Sig>
class OnceCallback;
template <typename R, typename... Args>
class OnceCallback<R(Args...)> {};
}  // namespace base

namespace demo::mojom {
class Service {
 public:
  using CallCallback = base::OnceCallback<void()>;
  virtual void Call(CallCallback cb) = 0;
};
class ServiceProxy : public Service {
 public:
  void Call(CallCallback cb) override;
};
}  // namespace demo::mojom
"#,
    )
    .expect("write demo.mojom.h");

    fs::write(
        dir.path.join("check_macro.h"),
        r#"
void LogCheckFail();
#define CHECK_LIKE(cond) \
  if (cond)              \
    ;                    \
  else                   \
    [&]() { LogCheckFail(); }()
"#,
    )
    .expect("write check_macro.h");

    fs::write(
        dir.path.join("lock_helpers.h"),
        r#"
#include "check_macro.h"

namespace base {
class Lock {
 public:
  void Acquire();
  void Release();
};
namespace internal {
template <class LockType>
class BasicAutoLock {
 public:
  explicit BasicAutoLock(LockType& lock) : lock_(lock) {}
  ~BasicAutoLock() {}
 private:
  LockType& lock_;
};
}  // namespace internal
}  // namespace base

struct HeaderLockHost {
  base::Lock lock_;
  int val_ __attribute__((guarded_by(lock_))) = 0;
};

struct HeaderMemberInitUnlocker {
  int dummy;
  explicit HeaderMemberInitUnlocker(HeaderLockHost& h) : dummy((h.lock_.Release(), 0)) {}
};

inline void HeaderCheckedTouch(int x) {
  CHECK_LIKE(x >= 0);
}
"#,
    )
    .expect("write lock_helpers.h");

    // Part 1: --profile=cpp Abseil guards, non-trivial dtor wrappers, smart-ptr
    // indirection, by-ref guard return escape, and movable/unlockable guards.
    let cpp_src = r#"
#include <memory>
#include <optional>
#include <utility>

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

namespace absl {
inline namespace lts_20250814 {
class Mutex {
 public:
  void Lock();
  void Unlock();
};
class MutexLock {
 public:
  explicit MutexLock(Mutex* mu) : mu_(mu) {}
  explicit MutexLock(Mutex& mu) : mu_(&mu) {}
  ~MutexLock() {}
 private:
  Mutex* mu_;
};
class ReaderMutexLock {
 public:
  explicit ReaderMutexLock(Mutex* mu) : mu_(mu) {}
  explicit ReaderMutexLock(Mutex& mu) : mu_(&mu) {}
  ~ReaderMutexLock() {}
 private:
  Mutex* mu_;
};
class ReleasableMutexLock {
 public:
  explicit ReleasableMutexLock(Mutex* mu) : mu_(mu) {}
  explicit ReleasableMutexLock(Mutex& mu) : mu_(&mu) {}
  ~ReleasableMutexLock() {}
 private:
  Mutex* mu_;
};
template <typename Sig>
class AnyInvocable;
template <>
class AnyInvocable<void()> {
 public:
  template <typename F>
  AnyInvocable(F&&) {}
  ~AnyInvocable();
  void operator()();
};
}  // namespace lts_20250814
}  // namespace absl

struct [[clang::annotate("rust::lock_guard")]] MovableConstGuard {
  explicit MovableConstGuard(const absl::Mutex& m) : m_(&m) {}
  MovableConstGuard(MovableConstGuard&& o) : m_(o.m_) { o.m_ = nullptr; }
  ~MovableConstGuard() {}
  const absl::Mutex* m_;
};

struct [[clang::annotate("rust::lock_guard")]] UnlockableGuard {
  explicit UnlockableGuard(absl::Mutex& m) : m_(&m) {}
  ~UnlockableGuard() {}
  void unlock() { m_ = nullptr; }
  absl::Mutex* m_;
};

struct LockedBoxObj {
  mutable absl::Mutex mu_;
  int v_ GUARDED_BY(mu_) = 0;

  MovableConstGuard return_this_ref_guard_bad() const {
    return MovableConstGuard(mu_);
  }

  int read_after_moved_guard_bad() const {
    MovableConstGuard g1(mu_);
    {
      MovableConstGuard g2(std::move(g1));
    }
    return v_;
  }

  int read_after_unlock_method_bad() {
    UnlockableGuard g(mu_);
    g.unlock();
    return v_;
  }
};

struct RefGuardWrap {
  absl::MutexLock g;
};

void reader_lock_ptr_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  absl::ReaderMutexLock g(&box->mu_);
  box.reset();
}

void reader_lock_ref_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  absl::ReaderMutexLock g(box->mu_);
  box.reset();
}

void releasable_lock_ref_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  absl::ReleasableMutexLock g(box->mu_);
  box.reset();
}

void optional_mutex_lock_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  std::optional<absl::MutexLock> opt(std::in_place, box->mu_);
  box.reset();
}

void ref_guard_wrap_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  RefGuardWrap w{absl::MutexLock(box->mu_)};
  box.reset();
}

void any_invocable_guard_capture_reset_uaf_bad(std::unique_ptr<LockedBoxObj>& box) {
  absl::AnyInvocable<void()> f = [g = absl::MutexLock(&box->mu_)]() {};
  box.reset();
}

int any_invocable_trivial_lambda_ok() {
  int local = 0;
  absl::AnyInvocable<void()> f = [&local]() { local = 1; };
  f();
  return local;
}

void unique_ptr_ptr_param_reset_uaf_bad(std::unique_ptr<LockedBoxObj>* box) {
  absl::MutexLock g(&(*box)->mu_);
  box->reset();
}

MovableConstGuard return_param_ref_guard_bad(const LockedBoxObj& box) {
  return MovableConstGuard(box.mu_);
}
"#;
    let (cfns, crs) = run_oxidizer(
        "guard_dtor_regs_cpp",
        "guards.cc",
        cpp_src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let cmap = by_name(&cfns);
    for name in [
        "reader_lock_ptr_reset_uaf_bad",
        "reader_lock_ref_reset_uaf_bad",
        "releasable_lock_ref_reset_uaf_bad",
        "optional_mutex_lock_reset_uaf_bad",
        "ref_guard_wrap_reset_uaf_bad",
        "any_invocable_guard_capture_reset_uaf_bad",
        "unique_ptr_ptr_param_reset_uaf_bad",
        "LockedBoxObj::return_this_ref_guard_bad",
        "return_param_ref_guard_bad",
        "LockedBoxObj::read_after_moved_guard_bad",
        "LockedBoxObj::read_after_unlock_method_bad",
    ] {
        assert_eq!(cmap[name].verdict, "non_oxidizable", "{name}\nrs:\n{crs}");
    }
    assert_eq!(
        cmap["any_invocable_trivial_lambda_ok"].verdict, "oxidizable",
        "rs:\n{crs}"
    );

    // Part 2: --profile=chromium typedef/functional/alias-template const-stripping
    // casts, macro-expanded lambda ref capture, two-lock else-if bypass,
    // header ctor member-initializer unlock, IIFE init-capture unlock/guarded
    // read, and cross-file CHECK-style macro lambdas.
    let chrome_src = r#"
#include <cstdint>
#include <utility>
#include "demo.mojom.h"
#include "lock_helpers.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))
#define CAPTURE_REF &alias = p

namespace base {
template <typename T>
class WeakPtr {};
template <typename T>
class WeakPtrFactory {
 public:
  WeakPtr<T> GetWeakPtr();
};
template <typename F, typename... Args>
inline OnceCallback<void()> BindOnce(F&&, Args&&...) {
  return {};
}
}  // namespace base

namespace mojo {
template <typename T>
class Remote {
 public:
  T* get() const;
  T* operator->() const;
};
}  // namespace mojo

using ServicePtrRef = demo::mojom::Service*&;
template <typename T>
using RefAlias = T&;

struct CachedRemoteOwner {
  mojo::Remote<demo::mojom::Service> remote_;
  base::WeakPtrFactory<CachedRemoteOwner> weak_;
};

void cached_remote_typedef_cstyle_cast_bad(
    CachedRemoteOwner& owner, demo::mojom::Service* ext) {
  demo::mojom::Service* p = owner.remote_.get();
  demo::mojom::Service* const& cr = p;
  (ServicePtrRef)(cr) = ext;
  p->Call(base::BindOnce([](base::WeakPtr<CachedRemoteOwner>) {},
                         owner.weak_.GetWeakPtr()));
}

void cached_remote_typedef_func_cast_bad(
    CachedRemoteOwner& owner, demo::mojom::Service* ext) {
  demo::mojom::Service* p = owner.remote_.get();
  demo::mojom::Service* const& cr = p;
  (ServicePtrRef(cr)) = ext;
  p->Call(base::BindOnce([](base::WeakPtr<CachedRemoteOwner>) {},
                         owner.weak_.GetWeakPtr()));
}

void cached_remote_alias_template_cast_bad(
    CachedRemoteOwner& owner, demo::mojom::Service* ext) {
  demo::mojom::Service* p = owner.remote_.get();
  demo::mojom::Service* const& cr = p;
  (RefAlias<demo::mojom::Service*>)(cr) = ext;
  p->Call(base::BindOnce([](base::WeakPtr<CachedRemoteOwner>) {},
                         owner.weak_.GetWeakPtr()));
}

void cached_remote_reinterpret_addr_bad(
    CachedRemoteOwner& owner, demo::mojom::Service* ext) {
  demo::mojom::Service* p = owner.remote_.get();
  auto addr = reinterpret_cast<std::uintptr_t>(&p);
  *reinterpret_cast<demo::mojom::Service**>(addr) = ext;
  p->Call(base::BindOnce([](base::WeakPtr<CachedRemoteOwner>) {},
                         owner.weak_.GetWeakPtr()));
}

void cached_remote_macro_lambda_capture_bad(
    CachedRemoteOwner& owner, demo::mojom::Service* ext) {
  demo::mojom::Service* p = owner.remote_.get();
  auto f = [CAPTURE_REF, ext]() { alias = ext; };
  f();
  p->Call(base::BindOnce([](base::WeakPtr<CachedRemoteOwner>) {},
                         owner.weak_.GetWeakPtr()));
}

struct TwoLocks {
  base::Lock mu1_;
  base::Lock mu2_;
  int val2_ GUARDED_BY(mu2_) = 0;

  void sneaky(base::Lock&) { mu2_.Release(); }

  int two_locks_release_other_bad() {
    base::internal::BasicAutoLock<base::Lock> g1(mu1_);
    base::internal::BasicAutoLock<base::Lock> g2(mu2_);
    sneaky(mu1_);
    return val2_;
  }
};

struct HeaderUnlockClient {
  base::Lock lock_;
  int val_ GUARDED_BY(lock_) = 0;

  int header_ctor_member_init_unlock_bad(HeaderLockHost& h) {
    base::internal::BasicAutoLock<base::Lock> g(h.lock_);
    HeaderMemberInitUnlocker u(h);
    return h.val_;
  }

  int header_check_macro_lambda_ok() {
    base::internal::BasicAutoLock<base::Lock> g(lock_);
    HeaderCheckedTouch(val_);
    return val_;
  }
};

int sneaky_global_unlock(HeaderLockHost& h) {
  h.lock_.Release();
  return 0;
}

int iife_init_capture_global_unlock_bad(HeaderLockHost& h) {
  base::internal::BasicAutoLock<base::Lock> g(h.lock_);
  [x = sneaky_global_unlock(h)]() {}();
  return h.val_;
}

int iife_init_capture_other_guarded_read_bad(HeaderLockHost& h) {
  [x = h.val_]() {}();
  return 0;
}
"#;
    let inc = format!("-I{}", dir.path.display());
    let (hfns, hrs) = run_oxidizer(
        "guard_cast_lock_regs_chrome",
        "chrome_regs.cc",
        chrome_src,
        &["--profile=chromium"],
        &["-std=c++20", &inc],
    );
    let hmap = by_name(&hfns);
    for name in [
        "cached_remote_typedef_cstyle_cast_bad",
        "cached_remote_typedef_func_cast_bad",
        "cached_remote_alias_template_cast_bad",
        "cached_remote_reinterpret_addr_bad",
        "cached_remote_macro_lambda_capture_bad",
    ] {
        assert_ne!(hmap[name].verdict, "oxidizable", "{name}\nrs:\n{hrs}");
    }
    assert_eq!(
        hmap["cached_remote_macro_lambda_capture_bad"].verdict, "non_oxidizable",
        "rs:\n{hrs}"
    );
    assert!(
        hmap["cached_remote_macro_lambda_capture_bad"]
            .diag_codes
            .iter()
            .any(|c| c == "E0277"),
        "expected E0277, got {:?}",
        hmap["cached_remote_macro_lambda_capture_bad"].diag_codes
    );
    for name in [
        "TwoLocks::two_locks_release_other_bad",
        "HeaderUnlockClient::header_ctor_member_init_unlock_bad",
        "iife_init_capture_global_unlock_bad",
        "iife_init_capture_other_guarded_read_bad",
    ] {
        assert_eq!(hmap[name].verdict, "non_oxidizable", "{name}\nrs:\n{hrs}");
    }
    assert!(
        hmap["HeaderUnlockClient::header_ctor_member_init_unlock_bad"]
            .verification
            .contains("lock_state_not_tracked"),
        "expected lock_state_not_tracked, got {:?}",
        hmap["HeaderUnlockClient::header_ctor_member_init_unlock_bad"].verification
    );
    assert_eq!(
        hmap["HeaderUnlockClient::header_check_macro_lambda_ok"].verdict, "oxidizable",
        "rs:\n{hrs}"
    );
}
