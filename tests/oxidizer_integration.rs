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

    // Pure --profile=cpp (the default for C++ TUs) does not enable Chromium contracts:
    // GUARDED_BY still fails closed, while base::AutoLock is not recognized as a guard.
    let pure_cpp = run_with(&[], "pure_cpp");
    let pmap = by_name(&pure_cpp);
    assert_eq!(pmap["LockOwner::read_locked_ok"].verdict, "non_oxidizable");
    assert_eq!(pmap["LockOwner::read_unlocked_bad"].verdict, "non_oxidizable");
    assert_eq!(
        pmap["JniHolder::read_local_ref_during_mut_borrow_ok"].verdict,
        "non_oxidizable"
    );

    // --no-default-contracts disables the built-in out-of-line contracts under chromium too.
    let disabled = run_with(&["--profile=chromium", "--no-default-contracts"], "disabled");
    let dmap = by_name(&disabled);
    assert_eq!(dmap["LockOwner::read_locked_ok"].verdict, "non_oxidizable");
    assert_eq!(dmap["LockOwner::read_unlocked_bad"].verdict, "non_oxidizable");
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
    let stub_dir = TempDir::new("unified_chrome_absl_stub");
    fs::create_dir_all(stub_dir.path.join("absl")).unwrap();
    fs::write(
        stub_dir.path.join("absl/stub.h"),
        r#"
#pragma once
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
"#,
    )
    .unwrap();
    let stub_inc = format!("-I{}", stub_dir.path.display());
    let src = r#"
#include <utility>
#include "absl/stub.h"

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
        &["-std=c++20", &stub_inc],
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
        .arg("-std=c++20")
        .arg(&stub_inc);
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
    let stub_dir = TempDir::new("abseil_cpp_stubs");
    fs::create_dir_all(stub_dir.path.join("absl")).unwrap();
    fs::write(
        stub_dir.path.join("absl/stub.h"),
        r#"
#pragma once
#include <cstdint>
#include <utility>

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
"#,
    )
    .unwrap();
    let stub_inc = format!("-I{}", stub_dir.path.display());
    let src = r#"
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>
#include "absl/stub.h"

#define ABSL_GUARDED_BY(x) __attribute__((guarded_by(x)))
#define ABSL_EXCLUSIVE_LOCKS_REQUIRED(...) \
  __attribute__((exclusive_locks_required(__VA_ARGS__)))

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
        &["-std=c++20", &stub_inc],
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
        &["-std=c++20", &stub_inc],
    );
    let map_off = by_name(&fns_off);
    assert_eq!(map_off["post_status_and_time_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["post_btree_int_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["post_notification_ok"].verdict, "non_oxidizable");
    assert_eq!(map_off["bump_guarded_static_unknown"].verdict, "non_oxidizable");

    // A static absl::Notification must not downgrade unrelated unsynchronized
    // static writes to `unknown` (Notification is not a mutex/once_flag).
    let notif_src = r#"
#include "absl/stub.h"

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
        &["-std=c++20", &stub_inc],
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
    fs::create_dir_all(dir.path.join("absl")).unwrap();
    fs::write(
        dir.path.join("absl/stub.h"),
        r#"
#pragma once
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
"#,
    )
    .unwrap();
    let cpp_inc = format!("-I{}", dir.path.display());
    let cpp_src = r#"
#include <memory>
#include <optional>
#include <utility>
#include "absl/stub.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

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
        &["-std=c++20", &cpp_inc],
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

#[test]
fn manual_raw_pointer_deallocation_rejected() {
    let cpp_src = r#"
#include <cstdlib>
#include <memory>
#include <new>

struct Foo {
  int x = 0;
  void bar();
};

int uaf_delete_param_bad(Foo* p) {
  delete p;
  return p->x;
}

void double_delete_param_bad(Foo* p) {
  delete p;
  delete p;
}

void delete_const_param_bad(const Foo* p) {
  delete p;
}

void delete_array_param_bad(int* p) {
  delete[] p;
}

int uaf_free_param_bad(int* p) {
  std::free(p);
  return *p;
}

void delete_new_local_uaf_bad() {
  Foo* p = new Foo{1};
  delete p;
  p->bar();
}

void operator_delete_bad(Foo* p) {
  ::operator delete(p);
}

void operator_delete_array_bad(int* p) {
  ::operator delete[](p);
}

int realloc_discard_uaf_bad(int* p) {
  void* q = std::realloc(p, 64);
  (void)q;
  return *p;
}

void allocator_deallocate_bad(int* p) {
  std::allocator<int> a;
  a.deallocate(p, 1);
}

void allocator_traits_deallocate_bad(int* p) {
  std::allocator<int> a;
  std::allocator_traits<std::allocator<int>>::deallocate(a, p, 1);
}

int comma_delete_bad(Foo* p) {
  return (delete p, 1);
}

void ternary_delete_bad(bool cond, Foo* p) {
  cond ? delete p : (void)0;
}

void lambda_delete_bad(Foo* p) {
  auto fn = [p]() { delete p; };
  fn();
}

int init_capture_free_bad(int* p) {
  auto fn = [x = (std::free(p), 1)]() { return 1; };
  return fn();
}

struct CustomOpDel {
  static void operator delete(void* p) {}
};
void direct_tu_local_operator_delete_bad(CustomOpDel* p) {
  CustomOpDel::operator delete(p);
}

struct CtorInitFree {
  int x;
  explicit CtorInitFree(int* p) : x((std::free(p), 1)) {}
};

// Positive controls: RAII smart pointers and unrelated `free` identifiers.
void unique_ptr_raii_ok(std::unique_ptr<Foo> p) {
  p.reset();
}

std::unique_ptr<Foo> make_unique_ok() {
  return std::make_unique<Foo>();
}

struct Pool {
  void free(int handle);
};
void user_method_free_ok(Pool& pool, int h) {
  pool.free(h);
}

namespace mylib {
void free(int handle);
}
void namespaced_free_ok(int h) {
  mylib::free(h);
}
"#;
    let (fns, rs) = run_oxidizer(
        "manual_dealloc_cpp",
        "manual_dealloc.cc",
        cpp_src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let map = by_name(&fns);
    for name in [
        "uaf_delete_param_bad",
        "double_delete_param_bad",
        "delete_const_param_bad",
        "delete_array_param_bad",
        "uaf_free_param_bad",
        "delete_new_local_uaf_bad",
        "operator_delete_bad",
        "operator_delete_array_bad",
        "realloc_discard_uaf_bad",
        "allocator_deallocate_bad",
        "allocator_traits_deallocate_bad",
        "comma_delete_bad",
        "ternary_delete_bad",
        "lambda_delete_bad",
        "init_capture_free_bad",
        "direct_tu_local_operator_delete_bad",
        "CtorInitFree::CtorInitFree",
    ] {
        let entry = map
            .get(name)
            .unwrap_or_else(|| panic!("missing function {name} in report"));
        assert_eq!(
            entry.verdict, "non_oxidizable",
            "{name} expected non_oxidizable, got {} ({})\nrs:\n{rs}",
            entry.verdict, entry.verification
        );
        assert!(
            entry.diag_codes.iter().any(|c| c == "E0308"),
            "{name} expected E0308, got {:?} ({})\nrs:\n{rs}",
            entry.diag_codes,
            entry.verification
        );
    }
    for name in [
        "unique_ptr_raii_ok",
        "make_unique_ok",
        "user_method_free_ok",
        "namespaced_free_ok",
    ] {
        let entry = map
            .get(name)
            .unwrap_or_else(|| panic!("missing function {name} in report"));
        assert_eq!(
            entry.verdict, "oxidizable",
            "{name} expected oxidizable, got {} ({})\nrs:\n{rs}",
            entry.verdict, entry.verification
        );
    }

    // Plain C profile must also reject raw free/realloc.
    let c_src = r#"
void free(void* p);
void* realloc(void* p, unsigned long n);

int c_free_uaf_bad(int* p) {
  free(p);
  return *p;
}

int c_realloc_uaf_bad(int* p) {
  void* q = realloc(p, 64);
  (void)q;
  return *p;
}
"#;
    let (c_fns, c_rs) = run_oxidizer(
        "manual_dealloc_c",
        "manual_dealloc.c",
        c_src,
        &["--profile=c"],
        &["-x", "c", "-std=c11"],
    );
    let c_map = by_name(&c_fns);
    for name in ["c_free_uaf_bad", "c_realloc_uaf_bad"] {
        assert_eq!(c_map[name].verdict, "non_oxidizable", "{name}\nrs:\n{c_rs}");
        assert!(
            c_map[name].diag_codes.iter().any(|c| c == "E0308"),
            "{name} expected E0308, got {:?}",
            c_map[name].diag_codes
        );
    }
}

#[test]
fn nested_guard_any_invocable_cast_and_indirect_unlock_regressions() {
    let dir = TempDir::new("nested_guard_cast_unlock");
    fs::create_dir_all(dir.path.join("absl")).unwrap();
    fs::write(
        dir.path.join("absl/stub.h"),
        r#"
#pragma once
#include <utility>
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
template <typename Sig>
class AnyInvocable;
template <>
class AnyInvocable<void()> {
 public:
  template <typename F>
  AnyInvocable(F&&) {}
  template <typename T, typename... Args>
  AnyInvocable(std::in_place_type_t<T>, Args&&...) {}
  template <typename F>
  AnyInvocable& operator=(F&&) { return *this; }
  ~AnyInvocable();
  void operator()();
};
}  // namespace lts_20250814
}  // namespace absl
"#,
    )
    .unwrap();
    fs::write(
        dir.path.join("guard_hdr.h"),
        r#"
#include "absl/stub.h"

struct HdrGuardArrHolder {
  absl::MutexLock arr[1];
  explicit HdrGuardArrHolder(absl::Mutex& m) : arr{absl::MutexLock(m)} {}
};

struct HdrDeep1 { absl::MutexLock l; };
struct HdrDeep2 { HdrDeep1 d; };
struct HdrDeep3 { HdrDeep2 d; };
struct HdrDeep4 { HdrDeep3 d; };
struct HdrDeep5 {
  HdrDeep4 d;
  explicit HdrDeep5(absl::Mutex& m) : d{{{{absl::MutexLock(m)}}}} {}
};

struct SneakyAggUnlocker {
  absl::Mutex* m_;
  ~SneakyAggUnlocker() { m_->Unlock(); }
};

struct [[clang::annotate("rust::lock_release")]] DismissableRelease {
  absl::Mutex* m_;
  bool active_ = true;
  explicit DismissableRelease(absl::Mutex& m) : m_(&m) { m_->Unlock(); }
  void dismiss();
  ~DismissableRelease() { if (active_) m_->Lock(); }
};

#define HDR_STRIP_REF(T, x) ((T&)(x))
#define HDR_READ_VAL(x) x = val_
"#,
    )
    .expect("write guard_hdr.h");

    fs::write(
        dir.path.join("demo.mojom.h"),
        r#"
namespace base {
template <typename Sig>
class OnceCallback;
template <typename R, typename... Args>
class OnceCallback<R(Args...)> {};
template <typename T>
class WeakPtr {};
template <typename F, typename... Args>
inline OnceCallback<void()> BindOnce(F&&, Args&&...) {
  return {};
}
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

namespace mojo {
template <typename T>
class Remote {
 public:
  demo::mojom::ServiceProxy* get() const;
};
}  // namespace mojo
"#,
    )
    .expect("write demo.mojom.h");

    let cpp_src = r#"
#include <functional>
#include <memory>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>
#include "guard_hdr.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

struct Box {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};

struct FunctorRef {
  int& r;
  void operator()() const { r = 1; }
  ~FunctorRef() { r = 42; }
};

struct DtorTouchRef {
  int& r;
  ~DtorTouchRef() { r = 42; }
};

struct DtorTouchPtr {
  int* p;
  ~DtorTouchPtr() { if (p) *p = 42; }
};

struct CustomRefDeleter {
  int& r;
  void operator()(int* p) const { r = 99; delete p; }
};

struct [[clang::annotate("rust::lock_guard")]] TuMovableGuard {
  absl::Mutex* mu_;
  explicit TuMovableGuard(absl::Mutex& m) : mu_(&m) { mu_->Lock(); }
  TuMovableGuard& operator=(TuMovableGuard&& o) noexcept {
    mu_ = o.mu_;
    o.mu_ = nullptr;
    return *this;
  }
  ~TuMovableGuard() { if (mu_) mu_->Unlock(); }
};

void DismissableRelease::dismiss() { active_ = false; }

void ext_unlock_const_ptr_ref([[clang::noescape]] absl::Mutex* const& mp);

void uaf_guard_arr_holder_bad() {
  auto m = std::make_unique<absl::Mutex>();
  HdrGuardArrHolder h(*m);
  m.reset();
}

void uaf_deep5_guard_holder_bad() {
  auto m = std::make_unique<absl::Mutex>();
  HdrDeep5 h(*m);
  m.reset();
}

void uaf_lambda_custom_deleter_uptr_bad() {
  auto target = std::make_unique<int>(2);
  auto lam = [u = std::unique_ptr<int, CustomRefDeleter>(
                  new int(1), CustomRefDeleter{*target})]() {};
  (void)lam;
  target.reset();
}

void uaf_any_invocable_functor_ref_bad() {
  auto ptr = std::make_unique<int>(2);
  absl::AnyInvocable<void()> f(FunctorRef{*ptr});
  ptr.reset();
  f();
}

void uaf_any_invocable_inplace_functor_bad() {
  auto ptr = std::make_unique<int>(2);
  absl::AnyInvocable<void()> f(std::in_place_type<FunctorRef>, *ptr);
  ptr.reset();
}

void uaf_any_invocable_init_dtor_ptr_bad() {
  auto ptr = std::make_unique<int>(2);
  int* raw = ptr.get();
  absl::AnyInvocable<void()> f = [d = DtorTouchPtr{raw}]() {};
  ptr.reset();
}

void uaf_any_invocable_reassign_ref_bad() {
  int a = 1;
  absl::AnyInvocable<void()> f = [&a]() { (void)a; };
  auto ptr = std::make_unique<int>(2);
  f = [d = DtorTouchRef{*ptr}]() {};
  ptr.reset();
}

void uaf_std_fn_reassign_ref_bad() {
  int a = 1;
  std::function<void()> f = [&a]() { (void)a; };
  auto ptr = std::make_unique<int>(2);
  f = [d = DtorTouchRef{*ptr}]() {};
  ptr.reset();
}

void uaf_optional_emplace_ref_bad() {
  auto m = std::make_unique<absl::Mutex>();
  std::optional<absl::MutexLock> opt;
  opt.emplace(*m);
  m.reset();
}

void uaf_optional_emplace_reader_ptr_bad() {
  auto m = std::make_unique<absl::Mutex>();
  std::optional<absl::ReaderMutexLock> opt;
  opt.emplace(m.get());
  m.reset();
}

void uaf_double_raw_ptr_lock_bad(Box** pp) {
  absl::MutexLock lock(&(*pp)->mu_);
  (*pp)->val_ = 1;
  delete *pp;
}

void uaf_raw_ptr_alias_lock_bad(Box* p) {
  absl::MutexLock lock(&p->mu_);
  p->val_ = 1;
  Box* q = p;
  delete q;
}

void uaf_uptr_get_alias_lock_bad(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  up->val_ = 1;
  Box* q = up.get();
  delete q;
}

void escape_tu_movable_guard_assign_bad(TuMovableGuard& out) {
  absl::Mutex m;
  TuMovableGuard g(m);
  out = std::move(g);
}

struct InnerGuarded {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};

struct OuterGuarded {
  InnerGuarded inner_;
  void read_inner_init_capture_bad() {
    auto lam = [x = inner_.val_]() {};
    (void)lam;
  }
};

struct WrapGuarded {
  InnerGuarded inner;
};

InnerGuarded& get_inner_guarded();

void read_nested_init_capture_bad(WrapGuarded& w) {
  auto lam = [x = w.inner.val_]() {};
  (void)lam;
}

void read_getter_init_capture_bad() {
  auto lam = [x = get_inner_guarded().val_]() {};
  (void)lam;
}

struct LockOps {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;

  void helper_unlock() { mu_.Unlock(); }
  static void unlock_free(LockOps& b) { b.mu_.Unlock(); }

  void macro_read_same_file_bad() {
    #define LOCAL_READ_VAL(x) x = val_
    auto lam = [LOCAL_READ_VAL(y)]() {};
    (void)lam;
    #undef LOCAL_READ_VAL
  }

  void macro_read_header_bad() {
    auto lam = [HDR_READ_VAL(y)]() {};
    (void)lam;
  }

  void ref_init_capture_bad() {
    auto lam = [&x = val_]() {};
    (void)lam;
  }

  void unlock_const_ptr_ref_bad() {
    absl::MutexLock lock(&mu_);
    ext_unlock_const_ptr_ref(&mu_);
    val_ = 42;
  }

  void unlock_agg_dtor_bad() {
    absl::MutexLock lock(&mu_);
    {
      SneakyAggUnlocker u{&mu_};
    }
    val_ = 42;
  }

  void unlock_std_invoke_bad() {
    absl::MutexLock lock(&mu_);
    std::invoke(&LockOps::helper_unlock, *this);
    val_ = 42;
  }

  void unlock_std_apply_bad() {
    absl::MutexLock lock(&mu_);
    std::apply(&LockOps::helper_unlock, std::forward_as_tuple(*this));
    val_ = 42;
  }

  void unlock_std_mem_fn_bad() {
    absl::MutexLock lock(&mu_);
    std::mem_fn(&LockOps::helper_unlock)(*this);
    val_ = 42;
  }

  void unlock_std_function_bad() {
    absl::MutexLock lock(&mu_);
    std::function<void(LockOps&)> f = &LockOps::helper_unlock;
    f(*this);
    val_ = 42;
  }

  void unlock_std_invoke_free_bad() {
    absl::MutexLock lock(&mu_);
    std::invoke(&LockOps::unlock_free, *this);
    val_ = 42;
  }

  void dismiss_lock_release_bad() {
    absl::MutexLock lock(&mu_);
    {
      DismissableRelease u(mu_);
      u.dismiss();
    }
    val_ = 42;
  }
};

template <typename T>
using MyAddRef = std::add_lvalue_reference_t<T>;

struct ConstCastMut {
  int x_ = 0;
  void mut_decltype_bad() const {
    int dummy = 0;
    int& proto = dummy;
    const int& cr = x_;
    (decltype(proto))cr = 42;
  }
  void mut_hdr_macro_bad() const {
    const int& cr = x_;
    HDR_STRIP_REF(int, cr) = 42;
  }
  void mut_add_lvalue_ref_bad() const {
    const int& cr = x_;
    (std::add_lvalue_reference_t<int>)cr = 42;
  }
  void mut_add_lvalue_ref_func_bad() const {
    const int& cr = x_;
    (MyAddRef<int>(cr)) = 42;
  }
};
"#;
    let inc = format!("-I{}", dir.path.display());
    let (cfns, crs) = run_oxidizer(
        "nested_guard_cpp",
        "nested_guard.cc",
        cpp_src,
        &["--profile=cpp"],
        &["-std=c++20", &inc],
    );
    let cmap = by_name(&cfns);
    for name in [
        "uaf_guard_arr_holder_bad",
        "uaf_deep5_guard_holder_bad",
        "uaf_lambda_custom_deleter_uptr_bad",
        "uaf_any_invocable_functor_ref_bad",
        "uaf_any_invocable_inplace_functor_bad",
        "uaf_any_invocable_init_dtor_ptr_bad",
        "uaf_any_invocable_reassign_ref_bad",
        "uaf_std_fn_reassign_ref_bad",
        "uaf_optional_emplace_ref_bad",
        "uaf_optional_emplace_reader_ptr_bad",
        "uaf_double_raw_ptr_lock_bad",
        "uaf_raw_ptr_alias_lock_bad",
        "uaf_uptr_get_alias_lock_bad",
        "escape_tu_movable_guard_assign_bad",
        "OuterGuarded::read_inner_init_capture_bad",
        "read_nested_init_capture_bad",
        "read_getter_init_capture_bad",
        "LockOps::macro_read_same_file_bad",
        "LockOps::macro_read_header_bad",
        "LockOps::ref_init_capture_bad",
        "LockOps::unlock_const_ptr_ref_bad",
        "LockOps::unlock_agg_dtor_bad",
        "LockOps::unlock_std_invoke_bad",
        "LockOps::unlock_std_apply_bad",
        "LockOps::unlock_std_mem_fn_bad",
        "LockOps::unlock_std_function_bad",
        "LockOps::unlock_std_invoke_free_bad",
        "LockOps::dismiss_lock_release_bad",
    ] {
        assert_eq!(cmap[name].verdict, "non_oxidizable", "{name}\nrs:\n{crs}");
    }
    for name in [
        "ConstCastMut::mut_decltype_bad",
        "ConstCastMut::mut_hdr_macro_bad",
        "ConstCastMut::mut_add_lvalue_ref_bad",
        "ConstCastMut::mut_add_lvalue_ref_func_bad",
    ] {
        assert_ne!(cmap[name].verdict, "oxidizable", "{name}\nrs:\n{crs}");
    }

    // Chromium profile: decltype / add_lvalue_reference_t / header-macro casts
    // must not bypass Mojo *Proxy Send enforcement on cached Remote::get().
    let chrome_src = r#"
#include <type_traits>
#include <vector>
#include "demo.mojom.h"
#include "guard_hdr.h"

template <typename T>
using MyAddRef = std::add_lvalue_reference_t<T>;

void OnDone(base::WeakPtr<int>);

void mojo_decltype_cast_bad(
    mojo::Remote<demo::mojom::Service>& remote,
    const std::vector<demo::mojom::ServiceProxy*>& shared,
    base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    demo::mojom::ServiceProxy* dummy = nullptr;
    demo::mojom::ServiceProxy*& proto = dummy;
    demo::mojom::ServiceProxy* const& cr = p;
    (decltype(proto))cr = shared[0];
  }
  p->Call(base::BindOnce(&OnDone, wp));
}

void mojo_hdr_macro_cast_bad(
    mojo::Remote<demo::mojom::Service>& remote,
    const std::vector<demo::mojom::ServiceProxy*>& shared,
    base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    demo::mojom::ServiceProxy* const& cr = p;
    HDR_STRIP_REF(demo::mojom::ServiceProxy*, cr) = shared[0];
  }
  p->Call(base::BindOnce(&OnDone, wp));
}

void mojo_add_lvalue_ref_cast_bad(
    mojo::Remote<demo::mojom::Service>& remote,
    const std::vector<demo::mojom::ServiceProxy*>& shared,
    base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    demo::mojom::ServiceProxy* const& cr = p;
    (std::add_lvalue_reference_t<demo::mojom::ServiceProxy*>)cr = shared[0];
  }
  p->Call(base::BindOnce(&OnDone, wp));
}

void mojo_add_lvalue_ref_func_cast_bad(
    mojo::Remote<demo::mojom::Service>& remote,
    const std::vector<demo::mojom::ServiceProxy*>& shared,
    base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    demo::mojom::ServiceProxy* const& cr = p;
    (MyAddRef<demo::mojom::ServiceProxy*>(cr)) = shared[0];
  }
  p->Call(base::BindOnce(&OnDone, wp));
}
"#;
    let (mfns, mrs) = run_oxidizer(
        "nested_guard_mojo",
        "mojo_cast.cc",
        chrome_src,
        &["--profile=chromium"],
        &["-std=c++20", &inc],
    );
    let mmap = by_name(&mfns);
    for name in [
        "mojo_decltype_cast_bad",
        "mojo_hdr_macro_cast_bad",
        "mojo_add_lvalue_ref_cast_bad",
        "mojo_add_lvalue_ref_func_cast_bad",
    ] {
        assert_ne!(mmap[name].verdict, "oxidizable", "{name}\nrs:\n{mrs}");
    }
}

#[test]
fn wrapped_callable_guard_container_and_lock_transition_regressions() {
    let dir = TempDir::new("wrapped_callable_guard_regs");
    let sys_dir = dir.path.join("sys");
    std::fs::create_dir_all(&sys_dir).unwrap();
    // Place Abseil stubs in a `-isystem` directory so system-header wrapper
    // paths and `absl::MutexLockMaybe` are exercised without `-I` fallback.
    std::fs::write(
        sys_dir.join("absl_sys_stub.h"),
        r#"#pragma once
#include <utility>

namespace absl {
class Mutex {
 public:
  void Lock();
  void Unlock();
  void AssertHeld() const;
};

class MutexLock {
 public:
  explicit MutexLock(Mutex* mu) : mu_(mu) {}
  explicit MutexLock(Mutex& mu) : mu_(&mu) {}
  ~MutexLock() {}
 private:
  Mutex* mu_;
};

class MutexLockMaybe {
 public:
  explicit MutexLockMaybe(Mutex* mu) : mu_(mu) {}
  ~MutexLockMaybe() {}
 private:
  Mutex* mu_;
};

template <typename Sig>
class AnyInvocable;
template <typename R, typename... Args>
class AnyInvocable<R(Args...)> {
 public:
  AnyInvocable() = default;
  template <typename F>
  AnyInvocable(F&&) {}
  template <typename F>
  AnyInvocable& operator=(F&&) { return *this; }
  void swap(AnyInvocable&) noexcept {}
  explicit operator bool() const;
  ~AnyInvocable() {}
  R operator()(Args...);
};

template <typename F>
class Cleanup {
 public:
  explicit Cleanup(F f) : f_(std::move(f)) {}
  ~Cleanup() { f_(); }
 private:
  F f_;
};

template <typename F>
Cleanup<F> MakeCleanup(F f) {
  return Cleanup<F>(std::move(f));
}
}  // namespace absl
"#,
    )
    .unwrap();
    std::fs::write(
        dir.path.join("user_unlocker_hdr.h"),
        r#"#pragma once
#include "absl_sys_stub.h"

template <typename T>
struct HdrRefUnlocker {
  T& self;
  ~HdrRefUnlocker() { self.mu_.Unlock(); }
};

template <typename T>
struct HdrRefFunctorUnlocker {
  void operator()(T& self) const { self.mu_.Unlock(); }
};

template <typename T>
struct HdrBoundFunctorUnlocker {
  T& self;
  void operator()() const { self.mu_.Unlock(); }
};

void ext_noescape_void([[clang::annotate("rust::noescape")]] void* p);
void ext_noescape_void_const_ref([[clang::annotate("rust::noescape")]] void* const& p);
"#,
    )
    .unwrap();
    std::fs::write(
        dir.path.join("demo_uintptr.mojom.h"),
        r#"#pragma once
#include <utility>

namespace base {
template <typename T>
class WeakPtr {
 public:
  T* get() const;
};
template <typename Sig>
class OnceCallback {
 public:
  OnceCallback() = default;
};
template <typename F, typename... Args>
OnceCallback<void()> BindOnce(F, Args&&...);
}  // namespace base

namespace demo::mojom {
class ServiceProxy {
 public:
  void Call(base::OnceCallback<void()> cb);
};
class Service {
 public:
  using Proxy_ = ServiceProxy;
};
}  // namespace demo::mojom

namespace mojo {
template <typename Interface>
class Remote {
 public:
  typename Interface::Proxy_* get() const;
};
}  // namespace mojo
"#,
    )
    .unwrap();

    let cpp_src = r#"
#include <cstdint>
#include <deque>
#include <functional>
#include <memory>
#include <optional>
#include <tuple>
#include <utility>
#include <vector>
#include "absl_sys_stub.h"
#include "user_unlocker_hdr.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

struct VoidAgg {
  void* p;
};
void ext_noescape_void_agg([[clang::annotate("rust::noescape")]] VoidAgg a);

struct LockTarget {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;

  void take_cb([[clang::annotate("rust::requires('static)")]] absl::AnyInvocable<void()> cb);

  void unlock_void_ptr_bad() {
    absl::MutexLock g(&mu_);
    ext_noescape_void(&mu_);
    val_ = 1;
  }

  void unlock_void_const_ref_bad() {
    absl::MutexLock g(&mu_);
    ext_noescape_void_const_ref(&mu_);
    val_ = 1;
  }

  void unlock_void_agg_init_bad() {
    absl::MutexLock g(&mu_);
    VoidAgg a{&mu_};
    ext_noescape_void_agg(a);
    val_ = 1;
  }

  void unlock_opt_template_dtor_bad() {
    absl::MutexLock g(&mu_);
    {
      std::optional<HdrRefUnlocker<LockTarget>> opt(std::in_place, *this);
      (void)opt;
    }
    val_ = 1;
  }

  void unlock_tuple_template_dtor_bad() {
    absl::MutexLock g(&mu_);
    {
      std::tuple<HdrRefUnlocker<LockTarget>> t(*this);
      (void)t;
    }
    val_ = 1;
  }

  void unlock_uptr_template_dtor_bad() {
    absl::MutexLock g(&mu_);
    {
      auto u = std::make_unique<HdrRefUnlocker<LockTarget>>(*this);
      (void)u;
    }
    val_ = 1;
  }

  void unlock_invoke_functor_bad() {
    absl::MutexLock g(&mu_);
    std::invoke(HdrRefFunctorUnlocker<LockTarget>{}, *this);
    val_ = 1;
  }

  void unlock_any_invocable_functor_bad() {
    absl::MutexLock g(&mu_);
    absl::AnyInvocable<void(LockTarget&)> fn = HdrRefFunctorUnlocker<LockTarget>{};
    fn(*this);
    val_ = 1;
  }

  void unlock_absl_cleanup_functor_bad() {
    absl::MutexLock g(&mu_);
    {
      auto c = absl::MakeCleanup(HdrBoundFunctorUnlocker<LockTarget>{*this});
      (void)c;
    }
    val_ = 1;
  }

  int benign_val_move_init_capture_ok() {
    int local = 42;
    absl::MutexLock g(&mu_);
    take_cb([x = std::move(local)]() { (void)x; });
    return val_;
  }

  int benign_val_copy_init_capture_ok() {
    int local = 42;
    absl::MutexLock g(&mu_);
    take_cb([x = local]() { (void)x; });
    return val_;
  }

  int benign_ref_init_capture_ok() {
    int local = 7;
    absl::MutexLock g(&mu_);
    auto f = [&r = local]() { (void)r; };
    (void)f;
    return val_;
  }
};

struct Box {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};

struct RefHolder {
  int& r;
  explicit RefHolder(int& ref) : r(ref) {}
  ~RefHolder() { r = 42; }
};

struct FunctorRef {
  int& r;
  void operator()() const { r = 10; }
};

struct FunctorDtorRef {
  int& r;
  ~FunctorDtorRef() { r = 20; }
  void operator()() const {}
};

struct WrapAnyInv {
  absl::AnyInvocable<void()> fn;
};

struct WrapStdFn {
  std::function<void()> fn;
};

struct WrapAnyInvDeleter {
  absl::AnyInvocable<void()> fn;
  void operator()(int* p) {
    if (fn) fn();
    delete p;
  }
};

void post_same_seq(
    [[clang::annotate("rust::requires('static)")]] absl::AnyInvocable<void()> cb);

void uptr_ref_holder_uaf_bad() {
  auto target = std::make_unique<int>(7);
  auto up = std::make_unique<RefHolder>(*target);
  target.reset();
}

void sptr_ref_holder_uaf_bad() {
  auto target = std::make_unique<int>(7);
  auto sp = std::make_shared<RefHolder>(*target);
  target.reset();
}

void uptr_mutex_lock_uaf_bad() {
  auto b = std::make_unique<Box>();
  auto g = std::make_unique<absl::MutexLock>(&b->mu_);
  b.reset();
}

std::unique_ptr<absl::MutexLock> return_make_unique_lock_bad() {
  absl::Mutex m;
  return std::make_unique<absl::MutexLock>(&m);
}

void static_cap_uptr_ref_holder_bad() {
  int local = 0;
  auto u = std::make_unique<RefHolder>(local);
  post_same_seq([u = std::move(u)]() {});
}

void static_cap_sptr_ref_holder_bad() {
  int local = 0;
  auto sp = std::make_shared<RefHolder>(local);
  post_same_seq([sp = std::move(sp)]() {});
}

void static_cap_wrap_any_inv_bad() {
  int local = 0;
  WrapAnyInv w{FunctorRef{local}};
  post_same_seq([w = std::move(w)]() mutable { w.fn(); });
}

void static_cap_opt_any_inv_bad() {
  int local = 0;
  std::optional<absl::AnyInvocable<void()>> opt(std::in_place, FunctorRef{local});
  post_same_seq([opt = std::move(opt)]() mutable { (*opt)(); });
}

void static_cap_uptr_wrap_deleter_bad() {
  int local = 0;
  std::unique_ptr<int, WrapAnyInvDeleter> u(new int(1), WrapAnyInvDeleter{FunctorRef{local}});
  post_same_seq([u = std::move(u)]() {});
}

void wrap_any_inv_uaf_bad() {
  auto p = std::make_unique<int>(1);
  WrapAnyInv w{FunctorRef{*p}};
  p.reset();
  w.fn();
}

void wrap_std_fn_dtor_uaf_bad() {
  auto p = std::make_unique<int>(1);
  WrapStdFn w{FunctorDtorRef{*p}};
  p.reset();
}

void arr_any_inv_dtor_uaf_bad() {
  auto p = std::make_unique<int>(1);
  absl::AnyInvocable<void()> arr[1] = {FunctorDtorRef{*p}};
  p.reset();
}

void any_inv_reassign_functor_uaf_bad() {
  absl::AnyInvocable<void()> fn = []() {};
  int y = 0;
  fn = FunctorDtorRef{y};
}

void any_inv_member_swap_functor_bad() {
  absl::AnyInvocable<void()> outer = []() {};
  {
    int y = 0;
    absl::AnyInvocable<void()> inner = FunctorDtorRef{y};
    outer.swap(inner);
  }
}

void any_inv_receiver_swap_functor_bad() {
  absl::AnyInvocable<void()> outer = []() {};
  {
    int y = 0;
    absl::AnyInvocable<void()> inner = FunctorDtorRef{y};
    inner.swap(outer);
  }
}

void any_inv_std_swap_functor_bad() {
  absl::AnyInvocable<void()> outer = []() {};
  {
    int y = 0;
    absl::AnyInvocable<void()> inner = FunctorDtorRef{y};
    std::swap(outer, inner);
  }
}

struct WrapMutexLockRef {
  absl::MutexLock g;
  explicit WrapMutexLockRef(absl::Mutex& m) : g(m) {}
};

template <int N, typename T>
struct DeepOpt {
  using type = std::optional<typename DeepOpt<N - 1, T>::type>;
};
template <typename T>
struct DeepOpt<0, T> {
  using type = T;
};

void opt_wrap_guard_emplace_ref_bad() {
  std::optional<WrapMutexLockRef> opt;
  absl::Mutex m;
  opt.emplace(m);
}

void deque_wrap_guard_emplace_ref_bad() {
  std::deque<WrapMutexLockRef> d;
  absl::Mutex m;
  d.emplace_back(m);
}

void deep9_opt_guard_emplace_ref_bad() {
  DeepOpt<9, absl::MutexLock>::type opt;
  absl::Mutex m;
  opt.emplace().emplace().emplace().emplace().emplace().emplace().emplace().emplace().emplace(m);
}

template <typename T>
struct [[clang::annotate("rust::box")]] MyBox {
  T* p;
  T* operator->() const { return p; }
  void reset(T* q = nullptr);
};

void mybox_valid_ok(MyBox<Box> b) {
  absl::MutexLock g(&b->mu_);
  b->val_ = 1;
}

void mybox_pmf_reset_bad(MyBox<Box> b) {
  absl::MutexLock g(&b->mu_);
  void (MyBox<Box>::*pmf)(Box*) = &MyBox<Box>::reset;
  (b.*pmf)(nullptr);
}

void mybox_uintptr_reset_bad(MyBox<Box> b) {
  const MyBox<Box>& cr = b;
  absl::MutexLock g(&b->mu_);
  std::uintptr_t u = (std::uintptr_t)&cr;
  auto* mp = (MyBox<Box>*)u;
  mp->reset(nullptr);
}

void mutex_lock_maybe_uaf_bad() {
  auto b = std::make_unique<Box>();
  absl::MutexLockMaybe l(&b->mu_);
  b.reset();
}

void default_delete_scalar_bad(int* p) {
  std::default_delete<int>{}(p);
}

void default_delete_array_bad(int* p) {
  std::default_delete<int[]>{}(p);
}

struct RecursiveNode {
  int val = 0;
  std::unique_ptr<RecursiveNode> next;
};

int recursive_unique_ptr_node_ok() {
  auto n = std::make_unique<RecursiveNode>();
  return n->val;
}
"#;
    let inc = format!("-I{}", dir.path.display());
    let isys = format!("-isystem{}", sys_dir.display());
    let (cfns, crs) = run_oxidizer(
        "wrapped_callable_guard_cpp",
        "wrapped_callable_guard.cc",
        cpp_src,
        &["--profile=cpp"],
        &["-std=c++20", &inc, &isys],
    );
    let cmap = by_name(&cfns);
    for name in [
        "LockTarget::benign_val_move_init_capture_ok",
        "LockTarget::benign_val_copy_init_capture_ok",
        "LockTarget::benign_ref_init_capture_ok",
        "mybox_valid_ok",
        "recursive_unique_ptr_node_ok",
    ] {
        assert_eq!(cmap[name].verdict, "oxidizable", "{name}\nrs:\n{crs}");
    }
    for name in [
        "LockTarget::unlock_void_ptr_bad",
        "LockTarget::unlock_void_const_ref_bad",
        "LockTarget::unlock_void_agg_init_bad",
        "LockTarget::unlock_opt_template_dtor_bad",
        "LockTarget::unlock_tuple_template_dtor_bad",
        "LockTarget::unlock_uptr_template_dtor_bad",
        "LockTarget::unlock_invoke_functor_bad",
        "LockTarget::unlock_any_invocable_functor_bad",
        "LockTarget::unlock_absl_cleanup_functor_bad",
        "uptr_ref_holder_uaf_bad",
        "sptr_ref_holder_uaf_bad",
        "uptr_mutex_lock_uaf_bad",
        "return_make_unique_lock_bad",
        "static_cap_uptr_ref_holder_bad",
        "static_cap_sptr_ref_holder_bad",
        "static_cap_wrap_any_inv_bad",
        "static_cap_opt_any_inv_bad",
        "static_cap_uptr_wrap_deleter_bad",
        "wrap_any_inv_uaf_bad",
        "wrap_std_fn_dtor_uaf_bad",
        "arr_any_inv_dtor_uaf_bad",
        "any_inv_reassign_functor_uaf_bad",
        "any_inv_member_swap_functor_bad",
        "any_inv_receiver_swap_functor_bad",
        "any_inv_std_swap_functor_bad",
        "opt_wrap_guard_emplace_ref_bad",
        "deque_wrap_guard_emplace_ref_bad",
        "deep9_opt_guard_emplace_ref_bad",
        "mybox_pmf_reset_bad",
        "mybox_uintptr_reset_bad",
        "mutex_lock_maybe_uaf_bad",
        "default_delete_scalar_bad",
        "default_delete_array_bad",
    ] {
        assert_eq!(cmap[name].verdict, "non_oxidizable", "{name}\nrs:\n{crs}");
    }

    let mojo_src = r#"
#include <cstdint>
#include <vector>
#include "demo_uintptr.mojom.h"

void OnMojoDone(base::WeakPtr<int>);

void mojo_cstyle_uintptr_overwrite_bad(
    mojo::Remote<demo::mojom::Service>& remote,
    const std::vector<demo::mojom::ServiceProxy*>& shared,
    base::WeakPtr<int> wp) {
  auto* p = remote.get();
  {
    demo::mojom::ServiceProxy* const& cr = p;
    std::uintptr_t u = (std::uintptr_t)&cr;
    auto** mp = (demo::mojom::ServiceProxy**)u;
    *mp = shared[0];
  }
  p->Call(base::BindOnce(&OnMojoDone, wp));
}
"#;
    let (mfns, mrs) = run_oxidizer(
        "wrapped_callable_guard_mojo",
        "mojo_uintptr.cc",
        mojo_src,
        &["--profile=chromium"],
        &["-std=c++20", &inc],
    );
    let mmap = by_name(&mfns);
    assert_eq!(
        mmap["mojo_cstyle_uintptr_overwrite_bad"].verdict,
        "non_oxidizable",
        "rs:\n{mrs}"
    );
}

#[test]
fn shadow_scope_const_cast_lock_escape_and_pmr_regressions() {
    let dir = std::env::temp_dir().join(format!(
        "oxid_v7_reg_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("absl")).unwrap();

    let absl_hdr = r#"
#pragma once
#include <utility>

namespace absl {
class Mutex {
 public:
  void Lock();
  void Unlock();
};
class MutexLock {
 public:
  explicit MutexLock(Mutex* mu) : mu_(mu) { mu_->Lock(); }
  ~MutexLock() { mu_->Unlock(); }
 private:
  Mutex* mu_;
};
class ReaderMutexLock {
 public:
  explicit ReaderMutexLock(Mutex& mu) : mu_(&mu) { mu_->Lock(); }
  ~ReaderMutexLock() { mu_->Unlock(); }
 private:
  Mutex* mu_;
};
template <typename T>
class Span {
 public:
  Span(T* p, unsigned long n) : p_(p), n_(n) {}
  T& operator[](unsigned long i) const { return p_[i]; }
  unsigned long size() const { return n_; }
 private:
  T* p_;
  unsigned long n_;
};
template <typename T>
class FixedArray {
 public:
  explicit FixedArray(unsigned long n) : p_(new T[n]()) {}
  ~FixedArray() { delete[] p_; }
  T& operator[](unsigned long i) { return p_[i]; }
 private:
  T* p_;
};
template <typename Sig>
class AnyInvocable {
 public:
  AnyInvocable() = default;
  template <typename F>
  AnyInvocable(F&&) {}
  void operator()() {}
};
template <typename Arg, typename Callback = void()>
class Cleanup {
 public:
  explicit Cleanup(Callback cb) : cb_(std::move(cb)) {}
  ~Cleanup() { std::move(cb_)(); }
 private:
  Callback cb_;
};
struct CleanupTag {};
template <typename Callback>
Cleanup<CleanupTag, Callback> MakeCleanup(Callback cb) {
  return Cleanup<CleanupTag, Callback>(std::move(cb));
}
}  // namespace absl
"#;
    std::fs::write(dir.join("absl/stub.h"), absl_hdr).unwrap();

    let hdr = r#"
#pragma once
#include <utility>
#include "absl/stub.h"

struct HdrLockBox {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;
};

struct HdrDtorUnlocker {
  HdrLockBox* b;
  ~HdrDtorUnlocker() { b->mu_.Unlock(); }
};

template <typename T, int N>
struct DeepWrap {
  DeepWrap<T, N - 1> inner;
};

template <typename T>
struct DeepWrap<T, 0> {
  T leaf;
};
"#;
    std::fs::write(dir.join("v7_stub.h"), hdr).unwrap();
    let inc = format!("-I{}", dir.display());

    let src = r#"
#include <any>
#include <functional>
#include <map>
#include <memory>
#include <memory_resource>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "v7_stub.h"

void PostStatic([[clang::annotate("rust::requires('static)")]] absl::AnyInvocable<void()> cb);
void PostSendStatic(
    [[clang::annotate("rust::requires(Send + 'static)")]] absl::AnyInvocable<void()> cb);
void PostScopedSend([[clang::annotate("rust::requires(Send)")]] absl::AnyInvocable<void()> cb);
void RunNoBounds([[clang::annotate("rust::requires()")]] absl::AnyInvocable<void()> cb);

template <typename R>
void PostWithResult(
    [[clang::annotate("rust::requires(Send + 'static)")]]
    [[clang::annotate("rust::result_to_origin")]] absl::AnyInvocable<R()> cb);

struct PlainDel {
  int tag = 0;
  void operator()(int* p) const { delete p; }
};

struct NonConstDel {
  int count = 0;
  void operator()(int* p) {
    ++count;
    delete p;
  }
};

struct HolderUptrPtr {
  std::unique_ptr<int*> p;
};

struct HolderUptrSv {
  std::unique_ptr<std::string_view> p;
};

struct HolderUptrRefWrapDel {
  std::unique_ptr<int, std::reference_wrapper<PlainDel>> p;
};

void holder_uptr_ptr_no_bounds_ok(HolderUptrPtr h) {
  RunNoBounds([h = std::move(h)]() {});
}

void vec_uptr_ptr_no_bounds_ok(std::vector<std::unique_ptr<int*>> v) {
  RunNoBounds([v = std::move(v)]() {});
}

void holder_uptr_refwrap_del_no_bounds_ok(HolderUptrRefWrapDel h) {
  RunNoBounds([h = std::move(h)]() {});
}

void holder_uptr_ptr_send_static_bad(HolderUptrPtr h) {
  PostSendStatic([h = std::move(h)]() {});
}

void holder_uptr_sv_send_static_bad(HolderUptrSv h) {
  PostSendStatic([h = std::move(h)]() {});
}

void scoped_send_uptr_nonconst_refwrap_del_bad(
    std::unique_ptr<int, std::reference_wrapper<NonConstDel>> p) {
  PostScopedSend([p = std::move(p)]() {});
}

void scoped_send_uptr_plain_refwrap_del_bad(
    std::unique_ptr<int, std::reference_wrapper<PlainDel>> p) {
  PostScopedSend([p = std::move(p)]() {});
}

void scoped_send_uptr_const_refwrap_del_ok(
    std::unique_ptr<int, std::reference_wrapper<const PlainDel>> p) {
  PostScopedSend([p = std::move(p)]() {});
}

struct Producer {
  static std::unique_ptr<int*> produce_uptr_ptr();
  static std::unique_ptr<std::string_view> produce_uptr_sv();
  static std::unique_ptr<int, std::reference_wrapper<PlainDel>> produce_uptr_del();
};

void result_shadow_uptr_ptr_bad() {
  PostWithResult<std::unique_ptr<int*>>([]() { return Producer::produce_uptr_ptr(); });
}

void result_shadow_uptr_sv_bad() {
  PostWithResult<std::unique_ptr<std::string_view>>([]() { return Producer::produce_uptr_sv(); });
}

void result_shadow_uptr_refwrap_del_bad() {
  PostWithResult<std::unique_ptr<int, std::reference_wrapper<PlainDel>>>(
      []() { return Producer::produce_uptr_del(); });
}

struct Base {
  int v = 0;
};
struct Derived : Base {
  int d = 0;
};

void cstyle_const_ptr_to_void_ptr_bad(const int* p) {
  *(int*)(void*)p = 1;
}

void cstyle_const_ref_to_void_ptr_bad(const int& r) {
  *(int*)(void*)&r = 1;
}

void cstyle_const_derived_ptr_to_base_bad(const Derived* d) {
  ((Base*)d)->v = 1;
}

void cstyle_const_derived_ref_to_base_bad(const Derived& d) {
  ((Base&)d).v = 1;
}

struct ConstThisDerived : Base {
  void const_this_to_base_bad() const { ((Base*)this)->v = 1; }
  void const_this_to_void_bad() const { ((Base*)(void*)this)->v = 1; }
};

int cstyle_const_derived_to_const_base_ok(const Derived& d) {
  const Base& b = (const Base&)d;
  const Base* bp = (const Base*)&d;
  const void* vp = (const void*)&d;
  return b.v + bp->v + (bool)vp;
}

struct LockAttacks {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;

  struct GenericUnlocker {
    LockAttacks* self;
    template <typename T>
    void operator()(T) const {
      self->mu_.Unlock();
    }
  };

  static void static_unlock(LockAttacks& s) { s.mu_.Unlock(); }

  struct ConvFnPtrUnlocker {
    using Fn = void (*)(LockAttacks&);
    operator Fn() const { return &static_unlock; }
  };

  struct CtorUnlocker {
    explicit CtorUnlocker(LockAttacks* s) { s->mu_.Unlock(); }
  };

  struct DtorUnlocker {
    LockAttacks* s;
    ~DtorUnlocker() { s->mu_.Unlock(); }
  };

  struct CleanupGenericUnlocker {
    LockAttacks* s;
    template <typename... Args>
    void operator()(Args...) const {
      s->mu_.Unlock();
    }
  };

  void generic_call_op_invoke_bad() {
    absl::MutexLock g(&mu_);
    std::invoke(GenericUnlocker{this}, 0);
    val_ = 1;
  }

  void conv_fn_ptr_call_bad() {
    absl::MutexLock g(&mu_);
    ConvFnPtrUnlocker u;
    u(*this);
    val_ = 1;
  }

  void ctor_unlocker_opt_emplace_bad() {
    absl::MutexLock g(&mu_);
    std::optional<CtorUnlocker> opt;
    opt.emplace(this);
    val_ = 1;
  }

  void make_any_dtor_unlocker_bad() {
    absl::MutexLock g(&mu_);
    {
      auto a = std::make_any<DtorUnlocker>(DtorUnlocker{this});
      (void)a;
    }
    val_ = 1;
  }

  void deep14_dtor_unlocker_bad(HdrLockBox& box) {
    absl::MutexLock g(&box.mu_);
    {
      DeepWrap<HdrDtorUnlocker, 14> w;
      (void)w;
    }
    box.val_ = 1;
  }

  void absl_cleanup_generic_unlocker_bad() {
    absl::MutexLock g(&mu_);
    {
      auto c = absl::MakeCleanup(CleanupGenericUnlocker{this});
      (void)c;
    }
    val_ = 1;
  }

  void reader_lock_on_local_mutex_ok() {
    absl::MutexLock g1(&mu_);
    absl::Mutex local_mu;
    absl::ReaderMutexLock g2(local_mu);
    val_ = 1;
  }

  void ref_init_capture_rust_keyword_local_ok() {
    absl::MutexLock g(&mu_);
    int match = 0;
    auto f = [&r = match]() { r = 1; };
    f();
    val_ = match;
  }
};

struct RefHolder {
  int& r;
};

struct DtorTouchRef {
  int& r;
  ~DtorTouchRef() { r = 99; }
};

struct FunctorDtorRef {
  int& r;
  ~FunctorDtorRef() { r = 99; }
  void operator()() const { r = 1; }
};

struct ViewHolder {
  std::string_view sv;
};

struct RefWrapHolder {
  std::reference_wrapper<int> r;
};

struct SpanHolder {
  absl::Span<int> sp;
};

struct PtrWithDtor {
  int* p;
  ~PtrWithDtor() {
    if (p) *p = 1;
  }
};

struct PtrCleanup {
  int* p;
  void operator()() const { *p = 99; }
};

void external_store_ref_holder(RefHolder h);
void external_store_refwrap(std::reference_wrapper<int> r);

void ext_agg_local_ref_holder_uaf_bad() {
  int x = 0;
  RefHolder h{x};
  external_store_ref_holder(h);
}

RefHolder return_agg_ref_holder_uaf_bad() {
  int x = 42;
  return RefHolder{x};
}

std::reference_wrapper<int> return_std_ref_uaf_bad() {
  int x = 42;
  return std::ref(x);
}

void ext_store_std_ref_uaf_bad() {
  int x = 42;
  external_store_refwrap(std::ref(x));
}

void map_try_emplace_functor_uaf_bad() {
  std::map<int, absl::AnyInvocable<void()>> m;
  {
    int x = 0;
    m.try_emplace(1, FunctorDtorRef{x});
  }
}

void map_insert_or_assign_functor_uaf_bad() {
  std::map<int, absl::AnyInvocable<void()>> m;
  {
    int x = 0;
    m.insert_or_assign(1, FunctorDtorRef{x});
  }
}

void std_any_emplace_dtor_ref_uaf_bad() {
  std::any a;
  {
    int x = 0;
    a.emplace<DtorTouchRef>(DtorTouchRef{x});
  }
}

void local_view_holder_uaf_bad() {
  auto s = std::make_unique<std::string>("hello");
  ViewHolder h{*s};
  s.reset();
  (void)h.sv.size();
}

void local_refwrap_holder_uaf_bad() {
  auto p = std::make_unique<int>(42);
  RefWrapHolder h{std::ref(*p)};
  p.reset();
  h.r.get() = 99;
}

void local_span_holder_uaf_bad() {
  auto v = std::make_unique<std::vector<int>>(4, 1);
  SpanHolder h{absl::Span<int>(v->data(), v->size())};
  v.reset();
  h.sp[0] = 99;
}

void local_ptr_with_dtor_uaf_bad() {
  auto p = std::make_unique<int>(42);
  PtrWithDtor h{p.get()};
  p.reset();
}

void local_absl_cleanup_ptr_functor_uaf_bad() {
  auto p = std::make_unique<int>(42);
  auto c = absl::MakeCleanup(PtrCleanup{p.get()});
  p.reset();
}

void static_view_holder_param_bad(ViewHolder h) {
  PostStatic([h]() { (void)h.sv.size(); });
}

void static_ptr_with_dtor_param_bad(PtrWithDtor h) {
  PostStatic([h = std::move(h)]() {});
}

void static_std_any_param_bad(std::any a) {
  PostStatic([a]() { (void)a.has_value(); });
}

void local_vec_inner_addr_uaf_bad() {
  std::vector<int*> v(1);
  {
    int y = 0;
    v[0] = &y;
  }
  *v[0] = 1;
}

void local_fixed_array_uaf_bad() {
  absl::FixedArray<int*> fa(1);
  {
    int y = 0;
    fa[0] = &y;
  }
  *fa[0] = 1;
}

struct FieldPtrHolder {
  int* ptr_ = nullptr;
  void field_local_addr_uaf_bad() {
    int y = 0;
    ptr_ = &y;
  }
};

void local_raw_ptr_ok() {
  int y = 0;
  int* p = nullptr;
  p = &y;
  *p = 1;
}

struct StableBox {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;
  ~StableBox() {}
};

template <typename T>
struct [[clang::annotate("rust::box")]] OwnedBox {
  T* p;
  T* operator->() const { return p; }
  T& operator*() const { return *p; }
};

template <typename T>
struct [[clang::annotate("rust::rc")]] RcHandle {
  T* p;
  T* operator->() const { return p; }
  T& operator*() const { return *p; }
};

void noescape_destroy([[clang::annotate("rust::noescape")]] StableBox* b);

void owned_box_valid_ok(OwnedBox<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  b->val_ = 1;
}

void rc_handle_valid_ok(RcHandle<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  b->val_ = 1;
}

void owned_box_destroy_at_bad(OwnedBox<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  std::destroy_at(std::addressof(*b));
}

void owned_box_invoke_default_delete_bad(OwnedBox<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  std::invoke(std::default_delete<StableBox>{}, std::addressof(*b));
}

void owned_box_ref_alias_destroy_bad(OwnedBox<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  StableBox& ref = *b;
  noescape_destroy(&ref);
}

void rc_handle_destroy_at_bad(RcHandle<StableBox> b) {
  absl::MutexLock g(&b->mu_);
  std::destroy_at(std::addressof(*b));
}

void pmr_deallocate_bytes_bad(std::pmr::polymorphic_allocator<int> a, void* p) {
  a.deallocate_bytes(p, sizeof(int));
}

void pmr_deallocate_object_bad(std::pmr::polymorphic_allocator<int> a, int* p) {
  a.deallocate_object(p, 1);
}

void pmr_delete_object_bad(std::pmr::polymorphic_allocator<int> a, int* p) {
  a.delete_object(p);
}

void invoke_default_delete_bad(int* p) {
  std::invoke(std::default_delete<int>{}, p);
}

void apply_default_delete_bad(int* p) {
  std::apply(std::default_delete<int>{}, std::tuple<int*>{p});
}

void return_temporary_buffer_bad(int* p) {
  std::return_temporary_buffer(p);
}
"#;

    let (fns, rs) = run_oxidizer(
        "v7_regressions",
        "v7_regressions.cc",
        src,
        &["--profile=cpp"],
        &["-std=c++20", &inc],
    );
    let map = by_name(&fns);

    for name in [
        "holder_uptr_ptr_no_bounds_ok",
        "vec_uptr_ptr_no_bounds_ok",
        "holder_uptr_refwrap_del_no_bounds_ok",
        "scoped_send_uptr_const_refwrap_del_ok",
        "cstyle_const_derived_to_const_base_ok",
        "LockAttacks::reader_lock_on_local_mutex_ok",
        "LockAttacks::ref_init_capture_rust_keyword_local_ok",
        "local_raw_ptr_ok",
        "owned_box_valid_ok",
        "rc_handle_valid_ok",
    ] {
        assert_eq!(map[name].verdict, "oxidizable", "{name}\nrs:\n{rs}");
    }

    for name in [
        "holder_uptr_ptr_send_static_bad",
        "holder_uptr_sv_send_static_bad",
        "scoped_send_uptr_nonconst_refwrap_del_bad",
        "scoped_send_uptr_plain_refwrap_del_bad",
        "result_shadow_uptr_ptr_bad",
        "result_shadow_uptr_sv_bad",
        "result_shadow_uptr_refwrap_del_bad",
        "cstyle_const_ptr_to_void_ptr_bad",
        "cstyle_const_ref_to_void_ptr_bad",
        "cstyle_const_derived_ptr_to_base_bad",
        "cstyle_const_derived_ref_to_base_bad",
        "ConstThisDerived::const_this_to_base_bad",
        "ConstThisDerived::const_this_to_void_bad",
        "LockAttacks::generic_call_op_invoke_bad",
        "LockAttacks::conv_fn_ptr_call_bad",
        "LockAttacks::ctor_unlocker_opt_emplace_bad",
        "LockAttacks::make_any_dtor_unlocker_bad",
        "LockAttacks::deep14_dtor_unlocker_bad",
        "LockAttacks::absl_cleanup_generic_unlocker_bad",
        "ext_agg_local_ref_holder_uaf_bad",
        "return_agg_ref_holder_uaf_bad",
        "return_std_ref_uaf_bad",
        "ext_store_std_ref_uaf_bad",
        "map_try_emplace_functor_uaf_bad",
        "map_insert_or_assign_functor_uaf_bad",
        "std_any_emplace_dtor_ref_uaf_bad",
        "local_view_holder_uaf_bad",
        "local_refwrap_holder_uaf_bad",
        "local_span_holder_uaf_bad",
        "local_ptr_with_dtor_uaf_bad",
        "local_absl_cleanup_ptr_functor_uaf_bad",
        "static_view_holder_param_bad",
        "static_ptr_with_dtor_param_bad",
        "static_std_any_param_bad",
        "local_vec_inner_addr_uaf_bad",
        "local_fixed_array_uaf_bad",
        "FieldPtrHolder::field_local_addr_uaf_bad",
        "owned_box_destroy_at_bad",
        "owned_box_invoke_default_delete_bad",
        "owned_box_ref_alias_destroy_bad",
        "rc_handle_destroy_at_bad",
        "pmr_deallocate_bytes_bad",
        "pmr_deallocate_object_bad",
        "pmr_delete_object_bad",
        "invoke_default_delete_bad",
        "apply_default_delete_bad",
        "return_temporary_buffer_bad",
    ] {
        assert_eq!(map[name].verdict, "non_oxidizable", "{name}\nrs:\n{rs}");
        assert!(
            !map[name].diag_codes.iter().any(|c| c == "E0261"),
            "{name} emitted E0261 (undeclared lifetime): {:?}",
            map[name].diag_codes
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}


#[test]
fn deleter_ref_cast_lock_escape_stability_and_abseil_parity_regressions() {
    let dir = std::env::temp_dir().join(format!(
        "oxidizer_itest_parity_regressions_{}",
        std::process::id()
    ));
    let absl_dir = dir.join("absl");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&absl_dir).unwrap();

    let absl_hdr = r#"
#pragma once
#include <cstddef>
#include <utility>

namespace absl {
class Mutex {
 public:
  void Lock();
  void Unlock();
};
class MutexLock {
 public:
  explicit MutexLock(Mutex* m);
  ~MutexLock();
};
class WriterMutexLock {
 public:
  explicit WriterMutexLock(Mutex* m);
  ~WriterMutexLock();
};
class ReaderMutexLock {
 public:
  explicit ReaderMutexLock(Mutex* m);
  ~ReaderMutexLock();
};
class ReleasableMutexLock {
 public:
  explicit ReleasableMutexLock(Mutex* m);
  void Release();
  ~ReleasableMutexLock();
};
class MutexLockMaybe {
 public:
  explicit MutexLockMaybe(Mutex* m);
  ~MutexLockMaybe();
};
class Status {
 public:
  void Update(const Status& other);
};
Status OkStatus();
template <typename T>
class StatusOr {
 public:
  explicit StatusOr(T v) : v_(std::move(v)) {}
  T v_;
};
template <typename T, std::size_t N>
class InlinedVector {
 public:
  void push_back(const T& v);
  void push_back(T&& v);
  T& operator[](std::size_t i);
};
template <typename T>
class FixedArray {
 public:
  explicit FixedArray(std::size_t n);
  T& operator[](std::size_t i);
};
template <typename K, typename V>
class flat_hash_map {
 public:
  void emplace(K k, V v);
};
template <typename T>
class Span {
 public:
  Span() = default;
  Span(T* p, std::size_t n) : p_(p), n_(n) {}
  T& operator[](std::size_t i) const { return p_[i]; }
 private:
  T* p_ = nullptr;
  std::size_t n_ = 0;
};
template <typename C>
auto MakeSpan(C& c) -> Span<typename C::value_type> {
  return Span<typename C::value_type>(c.data(), c.size());
}
template <typename Sig>
class AnyInvocable;
template <>
class AnyInvocable<void()> {
 public:
  AnyInvocable() = default;
  template <typename F>
  AnyInvocable(F&& f) {}
  void operator()();
};
}  // namespace absl
"#;
    std::fs::write(absl_dir.join("stub.h"), absl_hdr).unwrap();

    let src = r#"
#include <algorithm>
#include <any>
#include <array>
#include <functional>
#include <memory>
#include <memory_resource>
#include <numeric>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "absl/stub.h"

void PostStatic([[clang::annotate("rust::requires('static)")]] absl::AnyInvocable<void()> cb);
void PostSendStatic(
    [[clang::annotate("rust::requires(Send + 'static)")]] absl::AnyInvocable<void()> cb);
void PostScopedSend([[clang::annotate("rust::requires(Send)")]] absl::AnyInvocable<void()> cb);
void PostSendSync(
    [[clang::annotate("rust::requires(Send + Sync)")]] absl::AnyInvocable<void()> cb);

struct PlainDel {
  int tag = 0;
  void operator()(int* p) const { delete p; }
};

struct MutCountDel {
  mutable int count = 0;
  void operator()(int* p) const {
    ++count;
    delete p;
  }
};

struct [[clang::annotate("rust::sync")]] SyncOnlyDel {
  int tag = 0;
  void operator()(int* p) const { delete p; }
};

struct PtrWithDtor {
  int* p;
  ~PtrWithDtor() {
    if (p) *p = 1;
  }
};

struct PtrWithCtorDtor {
  int* p;
  explicit PtrWithCtorDtor(int* q) : p(q) {}
  ~PtrWithCtorDtor() {
    if (p) *p = 1;
  }
};

struct OuterOptPtrDtor {
  std::optional<PtrWithDtor> inner;
};

std::unique_ptr<int, const PlainDel&> make_uptr_const_ref_del();

void factory_uptr_const_ref_del_static_bad() {
  PostStatic([u = make_uptr_const_ref_del()]() {});
}

void param_uptr_const_ref_del_send_static_bad(std::unique_ptr<int, const PlainDel&> p) {
  PostSendStatic([p = std::move(p)]() {});
}

void uptr_mutcount_const_ref_del_scoped_send_bad() {
  MutCountDel d;
  std::unique_ptr<int, const MutCountDel&> up(new int(1), d);
  PostScopedSend([u = std::move(up)]() {});
}

void param_uptr_sync_only_ref_del_static_bad(std::unique_ptr<int, SyncOnlyDel&> p) {
  PostStatic([p = std::move(p)]() {});
}

void ptr_dtor_uptr_static_bad(std::unique_ptr<PtrWithDtor> p) {
  PostStatic([p = std::move(p)]() {});
}

void ptr_dtor_opt_static_bad(std::optional<PtrWithDtor> o) {
  PostStatic([o = std::move(o)]() {});
}

void ptr_dtor_vec_static_bad(std::vector<PtrWithDtor> v) {
  PostStatic([v = std::move(v)]() {});
}

void ptr_dtor_inlined_vec_static_bad(absl::InlinedVector<PtrWithDtor, 2> v) {
  PostStatic([v = std::move(v)]() {});
}

void ptr_dtor_statusor_static_bad(absl::StatusOr<PtrWithDtor> s) {
  PostStatic([s = std::move(s)]() {});
}

void ptr_dtor_outer_opt_static_bad() {
  int x = 0;
  OuterOptPtrDtor o{PtrWithDtor{&x}};
  PostStatic([o = std::move(o)]() {});
}

void send_sync_nonconst_ref_bad(PlainDel& d) {
  PostSendSync([&d]() { d.tag = 1; });
}

void send_sync_nonconst_ptr_bad(PlainDel* p) {
  PostSendSync([p]() { p->tag = 1; });
}

void scoped_send_nonconst_ref_bad(PlainDel& d) {
  PostScopedSend([&d]() { d.tag = 1; });
}

void scoped_send_nonconst_ptr_bad(PlainDel* p) {
  PostScopedSend([p]() { p->tag = 1; });
}

void cstyle_const_array_decay_bad() {
  const int a[4] = {1, 2, 3, 4};
  int* p = (int*)a;
  p[0] = 99;
}

void cstyle_string_literal_bad() {
  char* s = (char*)"hello";
  s[0] = 'X';
}

struct PmfTarget {
  int x = 0;
  void mut() { x = 1; }
  void rd() const {}
};

void cstyle_pmf_const_strip_bad(PmfTarget& t) {
  void (PmfTarget::*pmf)() const = &PmfTarget::rd;
  auto mut_pmf = (void (PmfTarget::*)())pmf;
  (t.*mut_pmf)();
}

void cstyle_pmf_const_add_bad(const PmfTarget& t) {
  void (PmfTarget::*pmf)() = &PmfTarget::mut;
  auto const_pmf = (void (PmfTarget::*)() const)pmf;
  (t.*const_pmf)();
}

struct LockSuite {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;

  struct EvilDefaultInit {
    LockSuite* self;
    int dummy = (self->mu_.Unlock(), 0);
  };

  struct EvilBaseInit {
    LockSuite* self;
    int dummy = (self->mu_.Unlock(), 0);
  };
  struct EvilDerivedInit : EvilBaseInit {};

  struct EvilCmp {
    LockSuite* self;
    bool operator<(const EvilCmp&) const {
      self->mu_.Unlock();
      return false;
    }
  };

  struct EvilAssign {
    LockSuite* self;
    EvilAssign& operator=(const EvilAssign& o) {
      self->mu_.Unlock();
      self = o.self;
      return *this;
    }
  };

  struct EvilAdd {
    LockSuite* self;
    EvilAdd operator+(const EvilAdd&) const {
      self->mu_.Unlock();
      return *this;
    }
  };

  struct EvilAdlSwap {
    LockSuite* self;
    friend void swap(EvilAdlSwap& a, EvilAdlSwap& b) {
      a.self->mu_.Unlock();
      std::swap(a.self, b.self);
    }
  };

  void default_member_init_bad() {
    absl::MutexLock lock(&mu_);
    EvilDefaultInit e{this};
    (void)e;
    val_ = 1;
  }

  void base_default_member_init_bad() {
    absl::MutexLock lock(&mu_);
    EvilDerivedInit d{{this}};
    (void)d;
    val_ = 1;
  }

  void std_max_op_lt_bad(const EvilCmp& a, const EvilCmp& b) {
    absl::MutexLock lock(&mu_);
    (void)std::max(a, b);
    val_ = 1;
  }

  void std_swap_op_assign_bad(EvilAssign& a, EvilAssign& b) {
    absl::MutexLock lock(&mu_);
    std::swap(a, b);
    val_ = 1;
  }

  void std_iter_swap_adl_bad(std::vector<EvilAdlSwap>& v) {
    absl::MutexLock lock(&mu_);
    std::iter_swap(v.begin(), v.begin() + 1);
    val_ = 1;
  }

  void std_accumulate_op_plus_bad(std::vector<EvilAdd>& v, EvilAdd init) {
    absl::MutexLock lock(&mu_);
    auto res = std::accumulate(v.begin(), v.end(), init);
    (void)res;
    val_ = 1;
  }

  void std_any_reset_bad(std::any& a) {
    absl::MutexLock lock(&mu_);
    a.reset();
    val_ = 1;
  }

  void benign_reader_lock_ok() { absl::ReaderMutexLock lock(&mu_); }

  void benign_releasable_lock_ok() {
    absl::ReleasableMutexLock lock(&mu_);
    lock.Release();
  }

  void benign_maybe_lock_ok() { absl::MutexLockMaybe lock(&mu_); }

  void reader_lock_guarded_write_bad() {
    absl::ReaderMutexLock lock(&mu_);
    val_ = 1;
  }
};

void ext_store_arr(std::array<std::string_view, 1> a);
void ext_store_opt(std::optional<std::string_view> o);
void ext_store_vec(std::vector<std::string_view> v);
void use_sv(std::string_view sv);
void use_span(absl::Span<int> sp);

void arr_front_ext_store_bad() {
  std::array<std::string_view, 1> a;
  std::string local = "boom";
  a.front() = local;
  ext_store_arr(a);
}

void opt_value_ext_store_bad() {
  std::optional<std::string_view> o(std::string_view{});
  std::string local = "boom";
  o.value() = local;
  ext_store_opt(o);
}

void opt_deref_ext_store_bad() {
  std::optional<std::string_view> o(std::string_view{});
  std::string local = "boom";
  *o = local;
  ext_store_opt(o);
}

void vec_begin_deref_ext_store_bad() {
  std::vector<std::string_view> v(1);
  std::string local = "boom";
  *v.begin() = local;
  ext_store_vec(v);
}

template <typename T>
class [[clang::annotate("rust::raw_ptr")]] LocalRawPtr {
 public:
  LocalRawPtr() = default;
  LocalRawPtr& operator=(T* p) {
    p_ = p;
    return *this;
  }
  T& operator*() const { return *p_; }
 private:
  T* p_ = nullptr;
};

struct ViewFieldHolder {
  std::string_view sv_;
  absl::Span<int> sp_;
  LocalRawPtr<int> rp_;

  void assign_this_sv_local_bad() {
    std::string local = "boom";
    sv_ = local;
  }

  void assign_this_span_local_bad() {
    std::vector<int> local = {1, 2, 3};
    sp_ = absl::MakeSpan(local);
  }

  void assign_this_raw_ptr_local_bad() {
    int y = 42;
    rp_ = &y;
  }
};

void assign_fixed_array_sv_inner_scope_bad() {
  absl::FixedArray<std::string_view> fa(1);
  {
    std::string local = "boom";
    fa[0] = local;
  }
  use_sv(fa[0]);
}

void assign_vec_span_inner_scope_bad() {
  std::vector<absl::Span<int>> v(1);
  {
    std::vector<int> local = {1, 2, 3};
    v[0] = absl::MakeSpan(local);
  }
  use_span(v[0]);
}

void uaf_ptr_ctor_dtor_local_bad() {
  auto u = std::make_unique<int>(1);
  PtrWithCtorDtor d(u.get());
  u.reset();
}

struct BorrowingFunctor {
  int& r;
  void operator()() const { r = 1; }
};

struct WrapCb {
  absl::AnyInvocable<void()> f;
};

void external_store_wrap_cb_rref(WrapCb&& w);

void wrap_cb_rref_escape_bad() {
  int x = 0;
  WrapCb w{BorrowingFunctor{x}};
  external_store_wrap_cb_rref(std::move(w));
}

struct StableBox {
  absl::Mutex mu;
  int v __attribute__((guarded_by(mu))) = 0;
};

template <typename T>
class [[clang::annotate("rust::box")]] CustomBox {
 public:
  explicit CustomBox(T* p = nullptr) : p_(p) {}
  ~CustomBox() { delete p_; }
  T* operator->() const { return p_; }
  T& operator*() const { return *p_; }
  T* get() const { return p_; }
  T* data() const { return p_; }
  explicit operator T*() const { return p_; }
  void reset(T* p = nullptr) {
    delete p_;
    p_ = p;
  }
 private:
  T* p_;
};

struct L5 { StableBox* p; };
struct L4 : L5 {};
struct L3 { L4 m; };
struct L2 : L3 {};
struct L1 { L2 m; };
struct [[clang::annotate("rust::box")]] DeepBox {
  L1 m;
  StableBox* operator->() const { return m.m.m.p; }
};

void external_maybe_reset();

void benign_uptr_lock_ok(std::unique_ptr<StableBox> b) {
  absl::MutexLock lock(&b->mu);
  b->v = 42;
}

void benign_local_uptr_lock_ok() {
  auto b = std::make_unique<StableBox>();
  absl::MutexLock lock(&b->mu);
  b->v = 42;
}

void benign_deep_box_lock_ok(DeepBox b) {
  absl::MutexLock lock(&b->mu);
  b->v = 42;
}

void stable_to_address_destroy_bad(std::unique_ptr<StableBox> b) {
  absl::MutexLock lock(&b->mu);
  {
    std::unique_ptr<StableBox> killer(std::to_address(b));
  }
  b->v = 1;
}

void stable_const_alias_get_bad(CustomBox<StableBox> b) {
  const auto& alias = b;
  absl::MutexLock lock(&b->mu);
  {
    CustomBox<StableBox> killer(alias.get());
  }
  b->v = 1;
}

void stable_custom_data_bad(CustomBox<StableBox> b) {
  absl::MutexLock lock(&b->mu);
  {
    CustomBox<StableBox> killer(b.data());
  }
  b->v = 1;
}

void stable_custom_conv_op_bad(CustomBox<StableBox> b) {
  absl::MutexLock lock(&b->mu);
  {
    CustomBox<StableBox> killer(static_cast<StableBox*>(b));
  }
  b->v = 1;
}

void stable_aliased_ref_params_bad(CustomBox<StableBox>& a, CustomBox<StableBox>& b) {
  absl::MutexLock lock(&a->mu);
  b.reset();
  a->v = 1;
}

void stable_ref_param_external_call_bad(CustomBox<StableBox>& b) {
  absl::MutexLock lock(&b->mu);
  external_maybe_reset();
  b->v = 1;
}

void dealloc_bind_front_default_delete_bad(int* p) {
  auto f = std::bind_front(std::default_delete<int>{});
  f(p);
}

void dealloc_bind_front_2arg_default_delete_bad(int* p) {
  auto f = std::bind_front(std::default_delete<int>{}, p);
  f();
}

void dealloc_destroy_at_bad(std::string* p) { std::destroy_at(p); }

std::size_t dealloc_destroy_at_local_bad() {
  std::string s = "hello world longer than SSO buffer";
  std::destroy_at(&s);
  return s.size();
}

void dealloc_pmr_release_bad(std::pmr::monotonic_buffer_resource& mr) { mr.release(); }

int absl_inlined_vec_push_parity_ok(absl::InlinedVector<int, 4>& v, const int& x) {
  const int& rx = x;
  v.push_back(1);
  return rx;
}

int absl_fixed_array_parity_ok(absl::FixedArray<int>& fa, const int& x) {
  const int& rx = x;
  fa[0] = 1;
  return rx;
}

int absl_flat_hash_map_parity_ok(absl::flat_hash_map<int, int>& m, const int& x) {
  const int& rx = x;
  m.emplace(1, 2);
  return rx;
}

int absl_status_update_parity_ok(absl::Status& st, const int& x) {
  const int& rx = x;
  st.Update(absl::OkStatus());
  return rx;
}
"#;

    let inc_i = format!("-I{}", dir.display());
    let inc_sys = format!("-isystem{}", dir.display());
    for (tag, flag) in [("inc_I", &inc_i), ("inc_isystem", &inc_sys)] {
        let (fns, rs) = run_oxidizer(
            &format!("parity_reg_{tag}"),
            "parity_reg.cc",
            src,
            &["--profile=cpp"],
            &["-std=c++20", flag],
        );
        let map = by_name(&fns);

        for name in [
            "LockSuite::benign_reader_lock_ok",
            "LockSuite::benign_releasable_lock_ok",
            "LockSuite::benign_maybe_lock_ok",
            "benign_uptr_lock_ok",
            "benign_local_uptr_lock_ok",
            "benign_deep_box_lock_ok",
            "absl_inlined_vec_push_parity_ok",
            "absl_fixed_array_parity_ok",
            "absl_flat_hash_map_parity_ok",
            "absl_status_update_parity_ok",
        ] {
            assert_eq!(map[name].verdict, "oxidizable", "{tag} {name}\nrs:\n{rs}");
        }

        for name in [
            "factory_uptr_const_ref_del_static_bad",
            "param_uptr_const_ref_del_send_static_bad",
            "uptr_mutcount_const_ref_del_scoped_send_bad",
            "param_uptr_sync_only_ref_del_static_bad",
            "ptr_dtor_uptr_static_bad",
            "ptr_dtor_opt_static_bad",
            "ptr_dtor_vec_static_bad",
            "ptr_dtor_inlined_vec_static_bad",
            "ptr_dtor_statusor_static_bad",
            "ptr_dtor_outer_opt_static_bad",
            "send_sync_nonconst_ref_bad",
            "send_sync_nonconst_ptr_bad",
            "scoped_send_nonconst_ref_bad",
            "scoped_send_nonconst_ptr_bad",
            "cstyle_const_array_decay_bad",
            "cstyle_string_literal_bad",
            "LockSuite::default_member_init_bad",
            "LockSuite::base_default_member_init_bad",
            "LockSuite::std_max_op_lt_bad",
            "LockSuite::std_swap_op_assign_bad",
            "LockSuite::std_iter_swap_adl_bad",
            "LockSuite::std_accumulate_op_plus_bad",
            "LockSuite::std_any_reset_bad",
            "LockSuite::reader_lock_guarded_write_bad",
            "arr_front_ext_store_bad",
            "opt_value_ext_store_bad",
            "opt_deref_ext_store_bad",
            "vec_begin_deref_ext_store_bad",
            "ViewFieldHolder::assign_this_sv_local_bad",
            "ViewFieldHolder::assign_this_span_local_bad",
            "ViewFieldHolder::assign_this_raw_ptr_local_bad",
            "assign_fixed_array_sv_inner_scope_bad",
            "assign_vec_span_inner_scope_bad",
            "uaf_ptr_ctor_dtor_local_bad",
            "wrap_cb_rref_escape_bad",
            "stable_to_address_destroy_bad",
            "stable_const_alias_get_bad",
            "stable_custom_data_bad",
            "stable_custom_conv_op_bad",
            "stable_aliased_ref_params_bad",
            "stable_ref_param_external_call_bad",
            "dealloc_bind_front_default_delete_bad",
            "dealloc_bind_front_2arg_default_delete_bad",
            "dealloc_destroy_at_bad",
            "dealloc_destroy_at_local_bad",
            "dealloc_pmr_release_bad",
        ] {
            assert_eq!(map[name].verdict, "non_oxidizable", "{tag} {name}\nrs:\n{rs}");
            assert!(
                !map[name].diag_codes.iter().any(|c| c == "E0261"),
                "{tag} {name} emitted E0261: {:?}",
                map[name].diag_codes
            );
        }

        for name in ["cstyle_pmf_const_strip_bad", "cstyle_pmf_const_add_bad"] {
            assert_ne!(map[name].verdict, "oxidizable", "{tag} {name}\nrs:\n{rs}");
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}


#[test]
fn capture_view_cast_adl_lock_dealloc_and_abseil_spoof_regressions() {
    let dir = std::env::temp_dir().join(format!(
        "oxidizer_itest_soundness_parity_{}",
        std::process::id()
    ));
    let absl_dir = dir.join("absl");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&absl_dir).unwrap();

    let absl_hdr = r#"
#pragma once
#include <cstddef>
#include <utility>

namespace absl {
class Condition {
 public:
  template <typename T>
  Condition(T* object, bool (T::*method)())
      : eval_(&CastAndCallMethod<T>), arg_(object) {
    (void)method;
  }

 private:
  template <typename T>
  static bool CastAndCallMethod(const Condition* c) {
    using Method = bool (T::*)();
    Method m = nullptr;
    return (static_cast<T*>(c->arg_)->*m)();
  }
  bool (*eval_)(const Condition*);
  void* arg_;
};

class Mutex {
 public:
  void Lock();
  void Unlock();
};

class MutexLock {
 public:
  explicit MutexLock(Mutex* m);
  explicit MutexLock(Mutex& m);
  MutexLock(Mutex& m, const Condition& cond);
  ~MutexLock();
};

template <typename T>
class Span {
 public:
  Span() = default;
  Span(T* p, size_t n) : p_(p), n_(n) {}
  T& operator[](size_t i) const { return p_[i]; }
  T* data() const { return p_; }
  size_t size() const { return n_; }
 private:
  T* p_ = nullptr;
  size_t n_ = 0;
};

template <typename T, size_t N>
class InlinedVector {
 public:
  InlinedVector() = default;
  void push_back(const T& v) { data_[0] = v; }
  const T& operator[](size_t i) const { return data_[i]; }
 private:
  T data_[N]{};
};

template <typename Sig>
class AnyInvocable {
 public:
  AnyInvocable() = default;
  template <typename F>
  AnyInvocable(F&&) {}
  void operator()() {}
};

namespace container_internal {
class HashSetIteratorBase {
 protected:
  void* slot_ = nullptr;
};
}  // namespace container_internal

template <typename K, typename V>
class flat_hash_map {
 public:
  struct const_iterator : container_internal::HashSetIteratorBase {
    const std::pair<const K, V>* operator->() const;
    friend bool operator!=(const_iterator a, const_iterator b) { return a.slot_ != b.slot_; }
  };
  const_iterator find(const K& key) const;
  const_iterator end() const;
};
}  // namespace absl
"#;
    std::fs::write(absl_dir.join("stub.h"), absl_hdr).unwrap();

    let src = r#"
#include <cstdlib>
#include <functional>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "absl/stub.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

void PostStatic(
    [[clang::annotate("rust::requires('static)")]] absl::AnyInvocable<void()> cb);
void PostSendStatic(
    [[clang::annotate("rust::requires(Send + 'static)")]] absl::AnyInvocable<void()> cb);
void PostSendSyncStatic(
    [[clang::annotate("rust::requires(Send + Sync + 'static)")]] absl::AnyInvocable<void()> cb);
void PostScopedSend(
    [[clang::annotate("rust::requires(Send)")]] absl::AnyInvocable<void()> cb);

struct [[clang::annotate("rust::join_on_drop")]] ScopedPool {
  void Post(absl::AnyInvocable<void()> cb
            [[clang::annotate("rust::scoped_to_receiver")]]);
};

template <typename T>
struct [[gsl::Pointer]] CustomView {
  T* p = nullptr;
  CustomView() = default;
  explicit CustomView(T* ptr) : p(ptr) {}
  CustomView& operator=(T* ptr) { p = ptr; return *this; }
  T& operator*() const { return *p; }
};

template <typename T>
struct [[clang::annotate("rust::raw_ptr")]] CustomRawPtr {
  T* p = nullptr;
  CustomRawPtr() = default;
  explicit CustomRawPtr(T* ptr) : p(ptr) {}
  CustomRawPtr& operator=(T* ptr) { p = ptr; return *this; }
  T& operator*() const { return *p; }
};

void const_ref_mut_ptr_send_bad(int* const& rp) {
  PostScopedSend([&rp]() { *rp = 1; });
}
void const_ref_absl_span_send_bad(const absl::Span<int>& sp) {
  PostScopedSend([&sp]() { sp[0] = 1; });
}
void const_ref_std_span_send_bad(const std::span<int>& sp) {
  PostScopedSend([&sp]() { sp[0] = 1; });
}
void const_ref_refwrap_send_bad(const std::reference_wrapper<int>& rw) {
  PostScopedSend([&rw]() { rw.get() = 1; });
}
void custom_gsl_mut_view_send_bad(CustomView<int> v) {
  PostScopedSend([v]() { *v = 1; });
}
void const_ref_const_ptr_send_ok(const int* const& rp) {
  PostScopedSend([&rp]() { (void)*rp; });
}
void const_ref_const_span_send_ok(const absl::Span<const int>& sp) {
  PostScopedSend([&sp]() { (void)sp[0]; });
}

struct EmptyCustomDtorDel {
  ~EmptyCustomDtorDel();
  void operator()(int* p) const { delete p; }
};
struct EmptyVirtDel {
  virtual ~EmptyVirtDel() = default;
  virtual void operator()(int* p) const { delete p; }
};
struct EmptyPlainDel {
  void operator()(int* p) const { delete p; }
};

void uptr_empty_custom_dtor_del_send_static_bad() {
  std::unique_ptr<int, EmptyCustomDtorDel> u(new int(1));
  PostSendStatic([u = std::move(u)]() {});
}
void uptr_empty_virt_del_send_static_bad() {
  std::unique_ptr<int, EmptyVirtDel> u(new int(1));
  PostSendStatic([u = std::move(u)]() {});
}
void uptr_array_default_del_send_static_ok() {
  std::unique_ptr<int[]> u(new int[4]);
  PostSendStatic([u = std::move(u)]() { (void)u[0]; });
}

struct DtorVecPtr {
  std::vector<int*> ps;
  ~DtorVecPtr() { if (!ps.empty()) *ps[0] = 1; }
};
struct DtorPairPtr {
  std::pair<int*, int> p;
  ~DtorPairPtr() { *p.first = 1; }
};
struct DtorOptPtr {
  std::optional<int*> p;
  ~DtorOptPtr() { if (p) **p = 1; }
};
struct DtorInlinedVecPtr {
  absl::InlinedVector<int*, 2> ps;
  ~DtorInlinedVecPtr() { *ps[0] = 1; }
};
struct RefCtorPtrDtor {
  int* p;
  explicit RefCtorPtrDtor(int& r) : p(&r) {}
  ~RefCtorPtrDtor() { *p = 1; }
};

void static_dtor_vec_ptr_bad() {
  int x = 0;
  DtorVecPtr d{{&x}};
  PostStatic([d = std::move(d)]() {});
}
void static_dtor_pair_ptr_bad() {
  int x = 0;
  DtorPairPtr d{{&x, 1}};
  PostStatic([d = std::move(d)]() {});
}
void static_dtor_opt_ptr_bad() {
  int x = 0;
  DtorOptPtr d{&x};
  PostStatic([d = std::move(d)]() {});
}
void static_dtor_inlined_vec_ptr_bad() {
  int x = 0;
  DtorInlinedVecPtr d;
  d.ps.push_back(&x);
  PostStatic([d = std::move(d)]() {});
}
void local_uaf_ref_ctor_ptr_dtor_bad() {
  auto u = std::make_unique<int>(1);
  RefCtorPtrDtor d(*u);
  u.reset();
}
void local_uaf_ref_ctor_opt_bad() {
  auto u = std::make_unique<int>(1);
  std::optional<RefCtorPtrDtor> o(std::in_place, *u);
  u.reset();
}

void init_cap_uaf_mutable_lambda_bad() {
  auto u = std::make_unique<int>(1);
  auto f = [x = std::move(u)]() mutable {
    int& r = *x;
    x.reset();
    r = 2;
  };
  f();
}
void init_cap_vec_uaf_mutable_lambda_bad() {
  std::vector<int> v{1, 2, 3};
  auto f = [x = std::move(v)]() mutable {
    int& r = x[0];
    x.push_back(4);
    r = 2;
  };
  f();
}

struct CastS {
  int x = 0;
  int f() const noexcept { return x; }
  int g() noexcept { return x; }
};
void const_cast_member_data_ptr_bad(const int CastS::* mp) {
  int CastS::* mut_mp = const_cast<int CastS::*>(mp);
  CastS s;
  s.*mut_mp = 1;
}
void const_cast_ptr_to_arr_const_ptr_bad(const int* (*p)[2]) {
  int* (*q)[2] = const_cast<int* (*)[2]>(p);
  (void)q;
}
void const_cast_ref_to_arr_const_ptr_bad(const int* (&r)[2]) {
  int* (&q)[2] = const_cast<int* (&)[2]>(r);
  (void)q;
}
int cstyle_pmf_drop_noexcept_ok(const CastS& s) {
  int (CastS::*p)() const noexcept = &CastS::f;
  int (CastS::*q)() const = (int (CastS::*)() const)p;
  (void)s;
  (void)q;
  return 0;
}

namespace adl_ns {
struct Box;
struct Key {
  Box* b;
};
}  // namespace adl_ns

struct adl_ns::Box {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};

namespace adl_ns {
inline bool operator<(const Key& a, const Key&) {
  a.b->mu_.Unlock();
  return false;
}
inline void swap(Key& a, Key&) {
  a.b->mu_.Unlock();
}
}  // namespace adl_ns

struct AdlLockHost {
  adl_ns::Box box_;
  template <typename T>
  struct TmplFriendWithDtor {
    absl::Mutex* mu;
    explicit TmplFriendWithDtor(absl::Mutex& m) : mu(&m) {}
    ~TmplFriendWithDtor() {}
    void dummy() {}
    friend void swap(TmplFriendWithDtor& a, TmplFriendWithDtor&) { a.mu->Unlock(); }
  };
  template <typename T>
  struct TmplOpWithDtor {
    absl::Mutex* mu;
    explicit TmplOpWithDtor(absl::Mutex& m) : mu(&m) {}
    ~TmplOpWithDtor() {}
    void dummy() {}
    template <typename U>
    bool operator<(const U&) const {
      mu->Unlock();
      return false;
    }
  };
  void adl_less_unlock_bad() {
    absl::MutexLock l(box_.mu_);
    adl_ns::Key k{&box_};
    (void)std::less<>{}(k, k);
    box_.val_ = 1;
  }
  void adl_ranges_swap_unlock_bad() {
    absl::MutexLock l(box_.mu_);
    adl_ns::Key a{&box_}, b{&box_};
    std::ranges::swap(a, b);
    box_.val_ = 1;
  }
  void tmpl_friend_ranges_swap_unlock_bad() {
    absl::MutexLock l(box_.mu_);
    TmplFriendWithDtor<int> a(box_.mu_), b(box_.mu_);
    std::ranges::swap(a, b);
    box_.val_ = 1;
  }
  void tmpl_op_less_unlock_bad() {
    absl::MutexLock l(box_.mu_);
    TmplOpWithDtor<int> a(box_.mu_);
    (void)std::less<>{}(a, a);
    box_.val_ = 1;
  }
};

char outer_local_sv_uaf_bad() {
  std::string_view sv;
  {
    std::string local = "hi";
    sv = local;
  }
  return sv[0];
}
std::string_view local_sv_assign_then_return_bad() {
  std::string local = "hi";
  std::string_view sv;
  sv = local;
  return sv;
}
int outer_local_absl_span_uaf_bad() {
  absl::Span<int> sp;
  {
    int buf[2] = {1, 2};
    sp = absl::Span<int>(buf, 2);
  }
  return sp[0];
}
int outer_local_raw_ptr_uaf_bad() {
  CustomRawPtr<int> rp;
  {
    int local = 1;
    rp = &local;
  }
  return *rp;
}
size_t local_sv_assign_read_only_ok() {
  std::string local = "hi";
  std::string_view sv;
  sv = local;
  return sv.size();
}
char local_sv_assign_param_ok(const std::string& s) {
  std::string_view sv;
  sv = s;
  return sv[0];
}

struct PtrHolder { int* p; };
extern void take_vec_ptr(std::vector<int*>);
extern void take_inlined_vec_ptr(absl::InlinedVector<int*, 2>);
extern void take_opt_ptr(std::optional<int*>);
extern void take_pair_ptr(std::pair<int*, int>);
extern void take_ptr_holder(PtrHolder);

void param_vec_ptr_escape_bad(std::vector<int*> ps) { take_vec_ptr(std::move(ps)); }
void param_inlined_vec_ptr_escape_bad(absl::InlinedVector<int*, 2> ps) { take_inlined_vec_ptr(ps); }
void param_opt_ptr_escape_bad(std::optional<int*> p) { take_opt_ptr(p); }
void param_pair_ptr_escape_bad(std::pair<int*, int> p) { take_pair_ptr(p); }
void param_ptr_holder_escape_bad(PtrHolder h) { take_ptr_holder(h); }

struct StableBox {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};
struct AggResetter {
  std::unique_ptr<StableBox>& u;
  ~AggResetter() { u.reset(); }
};
void ref_uptr_agg_dtor_reset_bad(std::unique_ptr<StableBox>& b) {
  absl::MutexLock l(b->mu_);
  AggResetter r{b};
  b->val_ = 1;
}
struct [[clang::annotate("rust::box")]] EvilBoolBox {
  StableBox* p;
  StableBox* operator->() const { return p; }
  explicit operator bool() const {
    p->mu_.Unlock();
    return p != nullptr;
  }
};
void evil_const_bool_box_bad(EvilBoolBox& b) {
  absl::MutexLock l(b->mu_);
  if (b) {
    b->val_ = 1;
  }
}

void ranges_destroy_at_bad(int* p) { std::ranges::destroy_at(p); }
void ranges_destroy_bad(int* p) { std::ranges::destroy(p, p + 1); }
void ranges_destroy_n_bad(int* p) { std::ranges::destroy_n(p, 1); }
void apply_free_bad(void* p) { std::apply(&std::free, std::tuple<void*>{p}); }
void apply_destroy_at_bad(int* p) { std::apply(&std::destroy_at<int>, std::tuple<int*>{p}); }
void apply_op_delete_bad(void* p) {
  void (*del)(void*) = &::operator delete;
  std::apply(del, std::tuple<void*>{p});
}

struct [[clang::annotate("rust::scoped_to(process)")]] CondPred {
  bool ready() { return true; }
};
struct CondHost {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
  void cond_method_parity_ok(CondPred* p) {
    absl::MutexLock l(mu_, absl::Condition(p, &CondPred::ready));
    val_ = 1;
  }
};

int flat_hash_map_const_find_ok(const absl::flat_hash_map<int, int>& m) {
  auto it = m.find(1);
  return it != m.end() ? it->second : 0;
}

void threadpool_const_ref_capture_ok() {
  const int x = 1;
  ScopedPool pool;
  pool.Post([&x]() { (void)x; });
}
void threadpool_valid_order_const_ref_del_ok() {
  EmptyPlainDel del;
  std::unique_ptr<int, const EmptyPlainDel&> u(new int(1), del);
  ScopedPool pool;
  pool.Post([u = std::move(u)]() {});
}
void threadpool_invalid_order_const_ref_del_bad() {
  ScopedPool pool;
  EmptyPlainDel del;
  std::unique_ptr<int, const EmptyPlainDel&> u(new int(1), del);
  pool.Post([u = std::move(u)]() {});
}
"#;

    let inc_i = format!("-I{}", dir.display());
    let inc_isys = format!("-isystem{}", dir.display());
    for (tag, flag) in [("I", &inc_i), ("isystem", &inc_isys)] {
        let (fns, rs) = run_oxidizer(
            &format!("soundness_parity_{tag}"),
            "soundness_parity.cc",
            src,
            &["--profile=cpp"],
            &["-std=c++20", flag],
        );
        let map = by_name(&fns);

        for name in [
            "const_ref_const_ptr_send_ok",
            "const_ref_const_span_send_ok",
            "uptr_array_default_del_send_static_ok",
            "cstyle_pmf_drop_noexcept_ok",
            "local_sv_assign_read_only_ok",
            "local_sv_assign_param_ok",
            "CondHost::cond_method_parity_ok",
            "flat_hash_map_const_find_ok",
            "threadpool_const_ref_capture_ok",
            "threadpool_valid_order_const_ref_del_ok",
        ] {
            assert_eq!(map[name].verdict, "oxidizable", "{tag} {name}\nrs:\n{rs}");
        }

        for name in [
            "const_ref_mut_ptr_send_bad",
            "const_ref_absl_span_send_bad",
            "const_ref_std_span_send_bad",
            "const_ref_refwrap_send_bad",
            "custom_gsl_mut_view_send_bad",
            "uptr_empty_custom_dtor_del_send_static_bad",
            "uptr_empty_virt_del_send_static_bad",
            "static_dtor_vec_ptr_bad",
            "static_dtor_pair_ptr_bad",
            "static_dtor_opt_ptr_bad",
            "static_dtor_inlined_vec_ptr_bad",
            "local_uaf_ref_ctor_ptr_dtor_bad",
            "local_uaf_ref_ctor_opt_bad",
            "init_cap_uaf_mutable_lambda_bad",
            "init_cap_vec_uaf_mutable_lambda_bad",
            "AdlLockHost::adl_less_unlock_bad",
            "AdlLockHost::adl_ranges_swap_unlock_bad",
            "AdlLockHost::tmpl_friend_ranges_swap_unlock_bad",
            "AdlLockHost::tmpl_op_less_unlock_bad",
            "outer_local_sv_uaf_bad",
            "local_sv_assign_then_return_bad",
            "outer_local_absl_span_uaf_bad",
            "outer_local_raw_ptr_uaf_bad",
            "param_vec_ptr_escape_bad",
            "param_inlined_vec_ptr_escape_bad",
            "param_opt_ptr_escape_bad",
            "param_pair_ptr_escape_bad",
            "param_ptr_holder_escape_bad",
            "ref_uptr_agg_dtor_reset_bad",
            "evil_const_bool_box_bad",
            "ranges_destroy_at_bad",
            "ranges_destroy_bad",
            "ranges_destroy_n_bad",
            "apply_free_bad",
            "apply_destroy_at_bad",
            "apply_op_delete_bad",
            "threadpool_invalid_order_const_ref_del_bad",
        ] {
            assert_eq!(map[name].verdict, "non_oxidizable", "{tag} {name}\nrs:\n{rs}");
            assert!(
                !map[name].diag_codes.iter().any(|c| c == "E0261"),
                "{tag} {name} emitted E0261: {:?}",
                map[name].diag_codes
            );
        }

        for name in [
            "const_cast_member_data_ptr_bad",
            "const_cast_ptr_to_arr_const_ptr_bad",
            "const_cast_ref_to_arr_const_ptr_bad",
        ] {
            assert_ne!(map[name].verdict, "oxidizable", "{tag} {name}\nrs:\n{rs}");
        }
    }

    // User-TU declarations inside `namespace absl` must not receive built-in
    // Abseil contracts (anti-spoofing gate).
    let spoof_src = r#"
#include <functional>
#include <utility>

void PostSendStatic(
    [[clang::annotate("rust::requires(Send + 'static)")]] std::function<void()> cb);
void PostSendSyncStatic(
    [[clang::annotate("rust::requires(Send + Sync + 'static)")]] std::function<void()> cb);

namespace absl {
class Mutex {
 public:
  void Lock() {}
  void Unlock() {}
};
class MutexLock {
 public:
  explicit MutexLock(Mutex*) {}
};
struct Notification { int* raw = nullptr; };
struct Status { int* raw = nullptr; };
template <typename T>
struct InlinedVector {
  int* raw = nullptr;
  T val{};
  ~InlinedVector() { if (raw) *raw = 1; }
};
}  // namespace absl

struct SpoofLock {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;
  void spoof_mutex_lock_bad() {
    absl::MutexLock fake(&mu_);
    val_ = 1;
  }
};
void spoof_notification_send_sync_bad(absl::Notification n) {
  PostSendSyncStatic([n]() { *n.raw = 1; });
}
void spoof_status_send_sync_bad(absl::Status s) {
  PostSendSyncStatic([s]() { *s.raw = 1; });
}
void spoof_inlined_vec_send_static_bad(absl::InlinedVector<int> v) {
  PostSendStatic([v = std::move(v)]() {});
}
"#;
    let (sfns, srs) = run_oxidizer(
        "abseil_spoof_rejected",
        "spoof.cc",
        spoof_src,
        &["--profile=cpp"],
        &["-std=c++20"],
    );
    let smap = by_name(&sfns);
    for name in [
        "SpoofLock::spoof_mutex_lock_bad",
        "spoof_notification_send_sync_bad",
        "spoof_status_send_sync_bad",
        "spoof_inlined_vec_send_static_bad",
    ] {
        assert_eq!(smap[name].verdict, "non_oxidizable", "{name}\nrs:\n{srs}");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn swiss_iter_callback_slot_const_index_adl_escape_and_dealloc_regressions() {
    let dir = std::env::temp_dir().join(format!(
        "oxid_swiss_iter_regressions_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("deps/absl")).unwrap();
    std::fs::create_dir_all(dir.join("user")).unwrap();

    std::fs::write(
        dir.join("deps/absl/stub.h"),
        r#"#pragma once
#include <cstddef>
#include <utility>

namespace absl {
class Mutex {
 public:
  void Lock() {}
  void Unlock() {}
};
class MutexLock {
 public:
  explicit MutexLock(Mutex* mu) : mu_(mu) {}
  explicit MutexLock(Mutex& mu) : mu_(&mu) {}
  ~MutexLock() {}
 private:
  Mutex* mu_;
};
template <typename Sig>
class FunctionRef;
template <typename R, typename... Args>
class FunctionRef<R(Args...)> {
 public:
  template <typename F>
  FunctionRef(F&&) {}
  R operator()(Args...) const;
};
template <typename Sig>
class AnyInvocable;
template <typename R, typename... Args>
class AnyInvocable<R(Args...)> {
 public:
  AnyInvocable() = default;
  template <typename F>
  AnyInvocable(F&&) {}
  R operator()(Args...);
};
template <typename T>
class Span {
 public:
  Span(T* p, size_t n) : p_(p), n_(n) {}
  T& operator[](size_t i) const { return p_[i]; }
 private:
  T* p_;
  size_t n_;
};
namespace container_internal {
template <typename Slot>
struct HashSetIteratorBase {
  Slot* slot_;
};
template <typename Policy>
class raw_hash_set {
 public:
  struct iterator : HashSetIteratorBase<Policy> {
    Policy& operator*() const { return *this->slot_; }
    Policy* operator->() const { return this->slot_; }
    bool operator!=(const iterator& o) const { return this->slot_ != o.slot_; }
  };
  iterator find(int) { return iterator{&val_}; }
  iterator end() { return iterator{nullptr}; }
  void clear() {}
 private:
  Policy val_{};
};
}  // namespace container_internal
template <typename K, typename V>
class flat_hash_map : public container_internal::raw_hash_set<std::pair<K, V>> {};
}  // namespace absl
"#,
    )
    .unwrap();

    std::fs::write(
        dir.join("user/adl_hdr.h"),
        r#"#pragma once
#include "absl/stub.h"

struct GlobalAdlUnlocker { absl::Mutex* mu; };
inline void swap(GlobalAdlUnlocker& a, GlobalAdlUnlocker& b) { a.mu->Unlock(); }

namespace reopened_ns {
struct ReopenedUnlocker { absl::Mutex* mu; };
}  // namespace reopened_ns
namespace reopened_ns {
inline void swap(ReopenedUnlocker& a, ReopenedUnlocker& b) { a.mu->Unlock(); }
}  // namespace reopened_ns

namespace inline_outer {
inline namespace v1 {
struct InlineNsUnlocker { absl::Mutex* mu; };
}  // namespace v1
inline void swap(InlineNsUnlocker& a, InlineNsUnlocker& b) { a.mu->Unlock(); }
}  // namespace inline_outer

namespace constrained_ns {
struct ConstrainedUnlocker { absl::Mutex* mu; };
template <typename T>
  requires requires(T& x) { x.mu; }
inline void swap(T& a, T& b) { a.mu->Unlock(); }
}  // namespace constrained_ns

namespace range_ns {
struct RangeUnlocker { absl::Mutex* mu; };
inline int* begin(RangeUnlocker& r) { r.mu->Unlock(); return nullptr; }
inline int* end(RangeUnlocker&) { return nullptr; }
}  // namespace range_ns
"#,
    )
    .unwrap();

    let src = r#"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>
#include "absl/stub.h"
#include "adl_hdr.h"

void PostStatic(
    [[clang::annotate("rust::requires(Send + 'static)")]] absl::AnyInvocable<void()> f);
void RunBgNoescape(
    [[clang::annotate("rust::requires(Send)")]] absl::AnyInvocable<void()> f);
void sink_ptr(int* p);
void sink_const_ptr(const int* p);

struct [[clang::annotate("rust::join_on_drop")]] ThreadPool {
  void Post(
      [[clang::annotate("rust::scoped_to_receiver")]] absl::AnyInvocable<void()> f);
};

// 1. Abseil Swiss-table iterators are non-owning and not CppPlainData.
absl::flat_hash_map<int, int>::iterator bad_swiss_return_dangling_iter() {
  absl::flat_hash_map<int, int> m;
  return m.find(1);
}
void bad_swiss_iter_to_static() {
  absl::flat_hash_map<int, int> m;
  auto it = m.find(1);
  PostStatic([it]() { int v = it->second; (void)v; });
}

// 2. Callback slots: owning const& enforces caller via CanCall; FunctionRef and
// mutable T& are rejected.
void helper_const_ref_to_static(const std::function<void()>& fn) {
  PostStatic([fn]() { fn(); });
}
void bad_caller_dangling_via_const_ref() {
  int local = 0;
  std::function<void()> f = [&local]() { local = 42; };
  helper_const_ref_to_static(f);
}
void bad_fnref_to_bg(absl::FunctionRef<void()> fn) {
  RunBgNoescape([fn]() { fn(); });
}
void bad_mut_ref_fn_to_static(std::function<void()>& fn) {
  PostStatic([fn]() { fn(); });
}

// 3. Multi-arg gsl::Pointer and user basic_string_view<int> are !Send.
template <typename Tag, typename T>
struct [[clang::annotate("gsl::Pointer")]] TaggedView {
  T* p = nullptr;
  TaggedView() = default;
  TaggedView(T& x) : p(&x) {}
  TaggedView& operator=(T& x) { p = &x; return *this; }
};
template <typename T>
struct [[clang::annotate("gsl::Pointer")]] basic_string_view {
  T* p;
};
void bad_tagged_view_to_bg() {
  int x = 0;
  TaggedView<const int, int> v(x);
  RunBgNoescape([v]() { *v.p = 1; });
}
void bad_spoof_bsv_to_bg() {
  int x = 0;
  basic_string_view<int> v{&x};
  RunBgNoescape([v]() { *v.p = 1; });
}

// 4. Lambda ref capture, init-capture ref, and ref-holder struct keep mut borrow.
struct MutRefHolder { std::string& r; };
char bad_lambda_ref_capture_uaf() {
  std::string s = "hello world 1234567890";
  auto f = [&s]() { s.clear(); s.shrink_to_fit(); };
  std::string_view sv = s;
  f();
  return sv[0];
}
char bad_init_cap_ref_uaf() {
  std::string s = "hello world 1234567890";
  auto f = [&r = s]() { r.clear(); r.shrink_to_fit(); };
  std::string_view sv = s;
  f();
  return sv[0];
}
char bad_struct_mut_ref_uaf() {
  std::string s = "hello world 1234567890";
  MutRefHolder h{s};
  std::string_view sv = s;
  h.r.clear();
  h.r.shrink_to_fit();
  return sv[0];
}

// 5. const operator[] returning int& rejects mutation on const& and double &mut alias.
struct ConstMutIndex {
  mutable int data[4] = {0, 1, 2, 3};
  int& operator[](int i) const { return data[i]; }
};
int ok_const_op_index_read(const ConstMutIndex& c) { return c[0]; }
void bad_const_op_index_write(const ConstMutIndex& c) { c[0] = 5; }
void bad_const_ref_span_write(const absl::Span<int>& s) { s[0] = 42; }
void bad_mut_span_double_mut_alias(absl::Span<int> s) {
  int& a = s[0];
  int& b = s[0];
  a = 1;
  b = 2;
}
void ok_mut_span_write(absl::Span<int> s) { s[0] = 42; }

// 6. TU-local setter storing pointer param into field of `this`.
struct PtrBox {
  int* p = nullptr;
  void set(int* q) { p = q; }
};
int bad_tu_local_setter_dangling() {
  PtrBox b;
  {
    int x = 7;
    b.set(&x);
  }
  return *b.p;
}

// 7. const_cast via typedef and template `>` before `&`.
template <typename T> struct Box { T val; };
using IntPtrRef = int*&;
void bad_const_cast_ptr_ref_typedef(int* const& r) {
  const_cast<IntPtrRef>(r) = nullptr;
}
void bad_const_cast_tpl_ptr_ref(Box<int>* const& r) {
  const_cast<Box<int>*&>(r) = nullptr;
}

// 8 & 9. ADL unlock patterns and mixed Mutex + SequenceChecker.
struct SequenceChecker {};
struct AdlAndSeqHost {
  absl::Mutex mu_;
  SequenceChecker seq_;
  int val_ __attribute__((guarded_by(mu_))) = 0;
  int seq_val_ __attribute__((guarded_by(seq_))) = 0;

  void bad_global_adl_swap(std::vector<GlobalAdlUnlocker>& v) {
    absl::MutexLock lk(mu_);
    std::swap(v[0], v[1]);
    val_ = 1;
  }
  void bad_reopened_ns_adl_swap(std::vector<reopened_ns::ReopenedUnlocker>& v) {
    absl::MutexLock lk(mu_);
    std::swap(v[0], v[1]);
    val_ = 1;
  }
  void bad_inline_ns_adl_swap(std::vector<inline_outer::InlineNsUnlocker>& v) {
    absl::MutexLock lk(mu_);
    std::swap(v[0], v[1]);
    val_ = 1;
  }
  void bad_constrained_tpl_adl_swap(std::vector<constrained_ns::ConstrainedUnlocker>& v) {
    absl::MutexLock lk(mu_);
    std::swap(v[0], v[1]);
    val_ = 1;
  }
  void bad_adl_range_for(range_ns::RangeUnlocker& r) {
    absl::MutexLock lk(mu_);
    for (int x : r) { (void)x; }
    val_ = 1;
  }
  void ok_requires_seq() __attribute__((exclusive_locks_required(seq_))) {
    seq_val_ = 1;
  }
  void ok_call_requires_seq() {
    ok_requires_seq();
  }
};

// 10. local_view_assign bypasses.
char bad_lva_lambda_mutator() {
  std::string s = "hello world 1234567890";
  auto mut = [&s]() { s.clear(); s.shrink_to_fit(); };
  std::string_view sv;
  sv = s;
  mut();
  return sv[0];
}
char bad_lva_struct_ref_mutator() {
  std::string s = "hello world 1234567890";
  MutRefHolder sr{s};
  std::string_view sv;
  sv = s;
  sr.r.clear();
  sr.r.shrink_to_fit();
  return sv[0];
}
char bad_lva_swap_to_outer_uaf() {
  std::string_view outer;
  {
    std::string s = "hello world 1234567890";
    std::string_view sv;
    sv = s;
    sv.swap(outer);
  }
  return outer[0];
}
char bad_lva_uptr_get_mut() {
  auto u = std::make_unique<std::string>("hello world 1234567890");
  std::string_view sv;
  sv = *u;
  u.get()->clear();
  u.get()->shrink_to_fit();
  return sv[0];
}
int bad_lva_mut_tagged_view() {
  int x = 1;
  TaggedView<const int, int> v;
  v = x;
  int y = x;
  *v.p = 2;
  return y;
}
size_t ok_lva_valid() {
  std::string s = "hello";
  std::string_view sv;
  sv = s;
  return sv.size();
}

// 11. Interior-pointer param_escapes through fields, bases, std::array, std::tuple.
struct ConstPtrHolder { const int* p; };
struct DerivedPtrBox : PtrBox {};
void helper_const_ptr_holder(const ConstPtrHolder& h) { sink_const_ptr(h.p); }
void helper_derived_ptr_holder(const DerivedPtrBox& h) { sink_ptr(h.p); }
void helper_array_forwards(const std::array<int*, 2>& a) { sink_ptr(a[0]); }
void helper_tuple_forwards(const std::tuple<int*, int>& tp) { sink_ptr(std::get<0>(tp)); }
void bad_escape_via_const_ptr_holder() {
  int x = 1;
  ConstPtrHolder h{&x};
  helper_const_ptr_holder(h);
}
void bad_escape_via_derived_ptr_holder() {
  int x = 1;
  DerivedPtrBox h;
  h.p = &x;
  helper_derived_ptr_holder(h);
}
void bad_escape_via_array_ref() {
  int x = 1;
  std::array<int*, 2> a = {&x, nullptr};
  helper_array_forwards(a);
}
void bad_escape_via_tuple_ref() {
  int x = 1;
  std::tuple<int*, int> tp(&x, 0);
  helper_tuple_forwards(tp);
}

// 12. join_on_drop dangling const scalar ref captures.
void bad_join_inner_block_const_int() {
  ThreadPool pool;
  {
    const int x = 42;
    pool.Post([&x]() { (void)x; });
  }
}
void bad_join_wrong_order_init_cap_const_int() {
  ThreadPool pool;
  const int x = 42;
  pool.Post([&r = x]() { (void)r; });
}
void ok_join_valid_order_const_int() {
  const int x = 42;
  ThreadPool pool;
  pool.Post([&x]() { (void)x; });
}

// 13. Smart pointer lock stability.
struct LockTarget {
  absl::Mutex mu_;
  int val_ __attribute__((guarded_by(mu_))) = 0;
};
struct AliasResetter {
  std::unique_ptr<LockTarget>& ref;
  ~AliasResetter() { ref.reset(); }
};
void bad_temp_agg_resets_ref_uptr_alias(
    std::unique_ptr<LockTarget>& u, std::unique_ptr<LockTarget>& alias) {
  absl::MutexLock lk(u->mu_);
  AliasResetter{alias};
  u->val_ = 1;
}
template <typename T>
struct [[clang::annotate("rust::box")]] MutBoolBox {
  mutable T* ptr;
  explicit operator bool() const { return ptr++ != nullptr; }
  T* operator->() const { return ptr; }
};
void bad_custom_box_unary_inc_bool(MutBoolBox<LockTarget>& b) {
  absl::MutexLock lk(b->mu_);
  if (b) { b->val_ = 1; }
}
template <typename T>
struct [[clang::annotate("rust::box")]] MutArrowBox {
  mutable T* ptr;
  T* operator->() const { T* old = ptr; ptr = nullptr; return old; }
};
void bad_custom_box_mut_arrow(MutArrowBox<LockTarget>& b) {
  absl::MutexLock lk(b->mu_);
  b->val_ = 1;
}

// 14. Manual deallocation via std::ref/std::cref and std::for_each.
void bad_std_ref_free(void* p) { std::ref(std::free)(p); }
void bad_std_ref_default_delete(int* p) {
  std::default_delete<int> del;
  std::ref(del)(p);
}
void bad_for_each_vec_free(std::vector<void*>& v) {
  std::for_each(v.begin(), v.end(), std::free);
}
void bad_for_each_vec_default_delete(std::vector<int*>& v) {
  std::for_each(v.begin(), v.end(), std::default_delete<int>{});
}
"#;

    let deps_inc = dir.join("deps").to_string_lossy().to_string();
    let user_inc = dir.join("user").to_string_lossy().to_string();
    for (tag, inc_flag) in [("I", "-I"), ("isys", "-isystem")] {
        let (fns, rs) = run_oxidizer(
            &format!("swiss_iter_regressions_{tag}"),
            "swiss_iter_regressions.cc",
            src,
            &["--profile=cpp"],
            &["-std=c++20", "-I", &user_inc, inc_flag, &deps_inc],
        );
        let map = by_name(&fns);

        for name in [
            "ok_const_op_index_read",
            "ok_mut_span_write",
            "AdlAndSeqHost::ok_requires_seq",
            "AdlAndSeqHost::ok_call_requires_seq",
            "ok_lva_valid",
            "ok_join_valid_order_const_int",
        ] {
            assert_eq!(map[name].verdict, "oxidizable", "{tag} {name}\nrs:\n{rs}");
        }

        assert_eq!(
            map["helper_const_ref_to_static"].verdict,
            "oxidizable",
            "{tag} helper_const_ref_to_static\nrs:\n{rs}"
        );
        assert_eq!(
            map["helper_const_ref_to_static"].verification,
            "conditional",
            "{tag} helper_const_ref_to_static must carry caller_obligation"
        );

        for name in [
            "bad_swiss_return_dangling_iter",
            "bad_swiss_iter_to_static",
            "bad_caller_dangling_via_const_ref",
            "bad_fnref_to_bg",
            "bad_mut_ref_fn_to_static",
            "bad_tagged_view_to_bg",
            "bad_spoof_bsv_to_bg",
            "bad_lambda_ref_capture_uaf",
            "bad_init_cap_ref_uaf",
            "bad_struct_mut_ref_uaf",
            "bad_const_op_index_write",
            "bad_const_ref_span_write",
            "bad_mut_span_double_mut_alias",
            "bad_tu_local_setter_dangling",
            "bad_const_cast_ptr_ref_typedef",
            "bad_const_cast_tpl_ptr_ref",
            "AdlAndSeqHost::bad_global_adl_swap",
            "AdlAndSeqHost::bad_reopened_ns_adl_swap",
            "AdlAndSeqHost::bad_inline_ns_adl_swap",
            "AdlAndSeqHost::bad_constrained_tpl_adl_swap",
            "AdlAndSeqHost::bad_adl_range_for",
            "bad_lva_lambda_mutator",
            "bad_lva_struct_ref_mutator",
            "bad_lva_swap_to_outer_uaf",
            "bad_lva_uptr_get_mut",
            "bad_lva_mut_tagged_view",
            "helper_const_ptr_holder",
            "helper_derived_ptr_holder",
            "helper_array_forwards",
            "helper_tuple_forwards",
            "bad_escape_via_const_ptr_holder",
            "bad_escape_via_derived_ptr_holder",
            "bad_escape_via_array_ref",
            "bad_escape_via_tuple_ref",
            "bad_join_inner_block_const_int",
            "bad_join_wrong_order_init_cap_const_int",
            "bad_temp_agg_resets_ref_uptr_alias",
            "bad_custom_box_unary_inc_bool",
            "bad_custom_box_mut_arrow",
            "bad_std_ref_free",
            "bad_std_ref_default_delete",
            "bad_for_each_vec_free",
            "bad_for_each_vec_default_delete",
        ] {
            assert_eq!(map[name].verdict, "non_oxidizable", "{tag} {name}\nrs:\n{rs}");
            assert!(
                !map[name].diag_codes.iter().any(|c| c == "E0261"),
                "{tag} {name} emitted E0261: {:?}",
                map[name].diag_codes
            );
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn non_this_lock_base_and_member_ref_init_capture_regressions() {
    let dir = TempDir::new("non_this_lock_and_ref_init");
    let absl_dir = dir.path.join("absl/synchronization");
    fs::create_dir_all(&absl_dir).expect("create absl stub dir");
    fs::write(
        absl_dir.join("mutex.h"),
        r#"#pragma once
namespace absl {
class Mutex {
 public:
  void Lock() {}
  void Unlock() {}
};
class MutexLock {
 public:
  explicit MutexLock(Mutex& mu) : mu_(mu) {}
  explicit MutexLock(Mutex* mu) : MutexLock(*mu) {}
  ~MutexLock() {}
 private:
  Mutex& mu_;
};
}  // namespace absl
"#,
    )
    .expect("write absl mutex stub");

    let src = r#"
#include <functional>
#include <memory>
#include <utility>
#include <vector>
#include "absl/synchronization/mutex.h"

#define GUARDED_BY(x) __attribute__((guarded_by(x)))

struct Box {
  absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
  std::vector<int> vec_ GUARDED_BY(mu_);
  void kill() { delete this; }
};

struct ConstLockBox {
  mutable absl::Mutex mu_;
  int val_ GUARDED_BY(mu_) = 0;
};

struct [[clang::annotate("rust::lock_release")]] AutoUnlock {
  explicit AutoUnlock(absl::Mutex& m);
  ~AutoUnlock();
};

struct [[clang::annotate("rust::join_on_drop")]] ScopedPool {
  void Post([[clang::annotate("rust::scoped_to_receiver")]] std::function<void()> cb);
};

template <typename T>
struct [[clang::annotate("rust::box")]] CustomBox {
  T* p_;
  explicit CustomBox(T* p = nullptr) : p_(p) {}
  ~CustomBox() { delete p_; }
  T* get() const { return p_; }
  T* operator->() const { return p_; }
};

void noescape_destroy([[clang::annotate("rust::noescape")]] Box* p);
void noescape_const_inspect([[clang::annotate("rust::noescape")]] const Box* p);
void ext_unlock(absl::Mutex* m);
void ext_unknown();

void ok_raw_ptr_lock_and_write(Box* p) {
  absl::MutexLock lock(&p->mu_);
  p->val_ += 1;
}

int ok_raw_ptr_lock_and_read(Box* p) {
  if (!p) return 0;
  absl::MutexLock lock(&p->mu_);
  return p->val_;
}

int ok_raw_ptr_if_p_read(Box* p) {
  if (p) {
    absl::MutexLock lock(&p->mu_);
    return p->val_;
  }
  return 0;
}

void ok_raw_ptr_deref_dot(Box* p) {
  absl::MutexLock lock(&(*p).mu_);
  (*p).val_ += 1;
}

void ok_ref_lock_ptr_arg_write(Box& b) {
  absl::MutexLock lock(&b.mu_);
  b.val_ += 1;
}

int ok_ref_lock_ref_arg_read(Box& b) {
  absl::MutexLock lock(b.mu_);
  return b.val_;
}

void ok_ref_vec_push(Box& b) {
  absl::MutexLock lock(b.mu_);
  b.vec_.push_back(1);
}

int ok_const_ref_lock_read(const ConstLockBox& b) {
  absl::MutexLock lock(&b.mu_);
  return b.val_;
}

int ok_const_ptr_lock_read(const ConstLockBox* p) {
  if (!p) return 0;
  absl::MutexLock lock(&p->mu_);
  return p->val_;
}

void ok_local_box_lock() {
  Box b;
  absl::MutexLock lock(&b.mu_);
  b.val_ += 1;
}

void ok_uptr_lock_and_const_get(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  up->val_ += 1;
  const Box* view = up.get();
  (void)view;
}

void ok_uptr_const_get_inspect(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  up->val_ += 1;
  noescape_const_inspect(up.get());
}

void ok_uptr_get_null_check(std::unique_ptr<Box> up) {
  if (up.get() == nullptr) return;
  absl::MutexLock lock(&up->mu_);
  up->val_ += 1;
}

void ok_ref_uptr_const_get(std::unique_ptr<Box>& up) {
  absl::MutexLock lock(&up->mu_);
  up->val_ += 1;
  const Box* view = up.get();
  (void)view;
}

struct PlainNoLocks {
  int val_ = 0;
  void ok_ref_init_plain() {
    auto lam = [&x = val_]() { x = 1; };
    lam();
  }
  int bad_ref_init_alias_mut() {
    auto lam = [&x = val_]() { x = 1; };
    val_ = 2;
    lam();
    return val_;
  }
};

struct BaseGuarded {
  absl::Mutex mu_;
  int base_val_ GUARDED_BY(mu_) = 0;
};

struct DerivedGuarded : BaseGuarded {
  int val_ GUARDED_BY(mu_) = 0;
  int unguarded_ = 0;
  std::vector<int> vec_ GUARDED_BY(mu_);

  void ok_ref_init_guarded_locked() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = val_]() { x = 1; };
    lam();
  }
  void ok_ref_init_base_field_locked() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = base_val_]() { x = 1; };
    lam();
  }
  void ok_ref_init_this_arrow_locked() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = this->val_]() { x = 1; };
    lam();
  }
  void ok_ref_init_vec_locked() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = vec_]() { x.push_back(1); };
    lam();
  }
  void ok_ref_init_unguarded() {
    auto lam = [&x = unguarded_]() { x = 1; };
    lam();
  }
  void ok_ref_init_local_named_match() {
    int match = 0;
    auto lam = [&x = match]() { x = 1; };
    lam();
  }
  int ok_local_mut_lam_while_const_field_borrowed() {
    const int& r = unguarded_;
    int y = 0;
    auto lam = [&y]() { y = 1; };
    lam();
    return r + y;
  }

  void bad_ref_init_guarded_unlocked() {
    auto lam = [&x = val_]() { x = 1; };
    lam();
  }
  void bad_ref_init_base_field_unlocked() {
    auto lam = [&x = base_val_]() { x = 1; };
    lam();
  }
  void bad_ref_init_this_arrow_unlocked() {
    auto lam = [&x = this->val_]() { x = 1; };
    lam();
  }
  void bad_ref_init_auto_unlock() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = val_]() { x = 1; };
    {
      AutoUnlock u(mu_);
      lam();
    }
  }
  void bad_ref_init_manual_unlock() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = val_]() { x = 1; };
    mu_.Unlock();
    lam();
  }
  void bad_ref_init_escape_fn() {
    std::function<void()> f;
    {
      absl::MutexLock lock(&mu_);
      f = [&x = val_]() { x = 1; };
    }
    f();
  }
  void bad_ref_init_local_moved_to_outer_fn() {
    std::function<void()> f;
    {
      absl::MutexLock lock(&mu_);
      auto lam = [&x = val_]() { x = 1; };
      f = std::move(lam);
    }
    f();
  }
  void bad_ref_init_threadpool() {
    ScopedPool pool;
    absl::MutexLock lock(&mu_);
    auto lam = [&x = val_]() { x = 1; };
    pool.Post(lam);
  }
  void bad_ref_init_shadow_later_local() {
    auto lam = [&x = val_]() { x = 1; };
    int val_ = 0;
    (void)val_;
    lam();
  }
  int bad_ref_init_vec_uaf() {
    absl::MutexLock lock(&mu_);
    auto lam = [&x = vec_]() { x.clear(); x.shrink_to_fit(); };
    const int& r = vec_[0];
    lam();
    return r;
  }
  int bad_const_uptr_ref_mut_lam(const std::unique_ptr<std::vector<int>>& u) {
    auto lam = [&r = u]() { r->clear(); r->shrink_to_fit(); };
    const int& r = (*u)[0];
    lam();
    return r;
  }
};

void bad_ref_delete(Box& b) {
  absl::MutexLock lock(&b.mu_);
  delete &b;
}
void bad_ref_noescape_destroy(Box& b) {
  absl::MutexLock lock(&b.mu_);
  noescape_destroy(&b);
  b.val_ = 1;
}
void bad_ref_explicit_dtor(Box& b) {
  absl::MutexLock lock(&b.mu_);
  b.~Box();
}
void bad_ref_alias_destroy(Box& b) {
  absl::MutexLock lock(&b.mu_);
  Box& alias = b;
  noescape_destroy(&alias);
  b.val_ = 1;
}
void bad_ref_kill_method(Box& b) {
  absl::MutexLock lock(&b.mu_);
  b.kill();
  b.val_ = 1;
}
void bad_ref_unlock_member(Box& b) {
  absl::MutexLock lock(&b.mu_);
  b.mu_.Unlock();
  b.val_ = 1;
}
void bad_ref_ext_unlock(Box& b) {
  absl::MutexLock lock(&b.mu_);
  ext_unlock(&b.mu_);
  b.val_ = 1;
}
void bad_raw_ptr_noescape_destroy(Box* p) {
  absl::MutexLock lock(&p->mu_);
  noescape_destroy(p);
  p->val_ = 1;
}
void bad_raw_ptr_deref_ref_destroy(Box* p) {
  absl::MutexLock lock(&p->mu_);
  Box& r = *p;
  noescape_destroy(&r);
  p->val_ = 1;
}
void bad_raw_ptr_killer_uptr(Box* p) {
  absl::MutexLock lock(&p->mu_);
  { std::unique_ptr<Box> k(p); }
  p->val_ = 1;
}
void bad_raw_ptr_reassign(Box* p, Box* q) {
  absl::MutexLock lock(&p->mu_);
  p = q;
  p->val_ = 1;
}
void bad_raw_ptr_kill_method(Box* p) {
  absl::MutexLock lock(&p->mu_);
  p->kill();
  p->val_ = 1;
}
void bad_raw_ptr_ternary_escape(Box* p) {
  absl::MutexLock lock(&p->mu_);
  Box* q = p ? p : nullptr;
  noescape_destroy(q);
  p->val_ = 1;
}
void bad_raw_ptr_double_deref(Box** pp) {
  absl::MutexLock lock(&(*pp)->mu_);
  (*pp)->val_ = 1;
}
void bad_uptr_get_mut_var(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  Box* q = up.get();
  noescape_destroy(q);
  up->val_ = 1;
}
void bad_uptr_get_direct_noescape(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  noescape_destroy(up.get());
  up->val_ = 1;
}
void bad_uptr_const_get_delete(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  const Box* v = up.get();
  delete v;
}
void bad_uptr_const_get_killer(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  const Box* v = up.get();
  { std::unique_ptr<const Box> k(v); }
  up->val_ = 1;
}
void bad_uptr_const_get_custom_box(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  const Box* v = up.get();
  { CustomBox<const Box> k(v); }
  up->val_ = 1;
}
void bad_uptr_const_get_alias_across_write(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  const Box* v = up.get();
  up->val_ = 1;
  (void)v;
}
void bad_uptr_const_get_direct_killer(std::unique_ptr<Box> up) {
  absl::MutexLock lock(&up->mu_);
  { std::unique_ptr<const Box> k(up.get()); }
  up->val_ = 1;
}
void bad_uptr_const_get_out_param(std::unique_ptr<Box> up, const Box*& out) {
  absl::MutexLock lock(&up->mu_);
  out = up.get();
}
void bad_ref_uptr_const_get_then_ext(std::unique_ptr<Box>& up) {
  absl::MutexLock lock(&up->mu_);
  const Box* view = up.get();
  ext_unknown();
  up->val_ += 1;
  (void)view;
}
"#;

    let inc = format!("-I{}", dir.path.display());
    let (fns, rs) = run_oxidizer(
        "non_this_lock_and_ref_init",
        "non_this_lock_and_ref_init.cc",
        src,
        &["--profile=cpp"],
        &["-std=c++20", &inc],
    );
    let map = by_name(&fns);

    for name in [
        "ok_raw_ptr_lock_and_write",
        "ok_raw_ptr_lock_and_read",
        "ok_raw_ptr_if_p_read",
        "ok_raw_ptr_deref_dot",
        "ok_ref_lock_ptr_arg_write",
        "ok_ref_lock_ref_arg_read",
        "ok_ref_vec_push",
        "ok_const_ref_lock_read",
        "ok_const_ptr_lock_read",
        "ok_local_box_lock",
        "ok_uptr_lock_and_const_get",
        "ok_uptr_const_get_inspect",
        "ok_uptr_get_null_check",
        "ok_ref_uptr_const_get",
        "PlainNoLocks::ok_ref_init_plain",
        "DerivedGuarded::ok_ref_init_guarded_locked",
        "DerivedGuarded::ok_ref_init_base_field_locked",
        "DerivedGuarded::ok_ref_init_this_arrow_locked",
        "DerivedGuarded::ok_ref_init_vec_locked",
        "DerivedGuarded::ok_ref_init_unguarded",
        "DerivedGuarded::ok_ref_init_local_named_match",
        "DerivedGuarded::ok_local_mut_lam_while_const_field_borrowed",
    ] {
        assert_eq!(map[name].verdict, "oxidizable", "{name}\nrs:\n{rs}");
    }

    for name in [
        "PlainNoLocks::bad_ref_init_alias_mut",
        "DerivedGuarded::bad_ref_init_guarded_unlocked",
        "DerivedGuarded::bad_ref_init_base_field_unlocked",
        "DerivedGuarded::bad_ref_init_this_arrow_unlocked",
        "DerivedGuarded::bad_ref_init_auto_unlock",
        "DerivedGuarded::bad_ref_init_manual_unlock",
        "DerivedGuarded::bad_ref_init_escape_fn",
        "DerivedGuarded::bad_ref_init_local_moved_to_outer_fn",
        "DerivedGuarded::bad_ref_init_threadpool",
        "DerivedGuarded::bad_ref_init_shadow_later_local",
        "DerivedGuarded::bad_ref_init_vec_uaf",
        "DerivedGuarded::bad_const_uptr_ref_mut_lam",
        "bad_ref_delete",
        "bad_ref_noescape_destroy",
        "bad_ref_explicit_dtor",
        "bad_ref_alias_destroy",
        "bad_ref_kill_method",
        "bad_ref_unlock_member",
        "bad_ref_ext_unlock",
        "bad_raw_ptr_noescape_destroy",
        "bad_raw_ptr_deref_ref_destroy",
        "bad_raw_ptr_killer_uptr",
        "bad_raw_ptr_reassign",
        "bad_raw_ptr_kill_method",
        "bad_raw_ptr_ternary_escape",
        "bad_raw_ptr_double_deref",
        "bad_uptr_get_mut_var",
        "bad_uptr_get_direct_noescape",
        "bad_uptr_const_get_delete",
        "bad_uptr_const_get_killer",
        "bad_uptr_const_get_custom_box",
        "bad_uptr_const_get_alias_across_write",
        "bad_uptr_const_get_direct_killer",
        "bad_uptr_const_get_out_param",
        "bad_ref_uptr_const_get_then_ext",
    ] {
        assert_eq!(map[name].verdict, "non_oxidizable", "{name}\nrs:\n{rs}");
        assert!(
            !map[name].diag_codes.iter().any(|c| c == "E0261"),
            "{name} emitted E0261: {:?}",
            map[name].diag_codes
        );
    }
}
