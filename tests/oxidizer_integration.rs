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
    for bin in [
        "clang-21",
        "/usr/lib/llvm-21/bin/clang",
        "clang",
        "clang-20",
        "clang-19",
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

struct ViewOwner {
  OwnedView borrow() const [[clang::lifetimebound]];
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

int lifetimebound_ok(ViewOwner& o) {
  OwnedView v = o.borrow();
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
    assert_eq!(map["lifetimebound_ok"].verdict, "oxidizable");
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

void mojo_proxy_ping_weak_ok(demo::mojom::ServiceProxy* proxy, base::WeakPtr<int> wp) {
  proxy->Ping(base::BindOnce([](base::WeakPtr<int>) {}, wp));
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
struct Counter {
  int x;
  int get_and_inc() {
    x += 1;
    return x;
  }
  void add(int v) { x += v; }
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
};
"#;
    let (fns, rs) = run_oxidizer("alias_mut_hoist", "counter.cc", src, &[], &["-std=c++20"]);
    let map = by_name(&fns);
    assert_eq!(map["Counter::add_mut_call"].verdict, "oxidizable", "rs:\n{rs}");
    assert_eq!(map["Counter::add_post_inc"].verdict, "oxidizable", "rs:\n{rs}");
    assert!(rs.contains("let __oxid_arg_0 ="), "expected hoisted arg in:\n{rs}");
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
