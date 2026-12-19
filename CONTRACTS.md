# Oxidizer Contract Annotations

Oxidizer relies on standard C++ attributes, Clang thread-safety annotations, and
`[[clang::annotate("rust::...")]]` contract annotations to model ownership,
aliasing, lifetime bounds, and thread-transfer invariants across translation
unit boundaries.

Bundled headers (`oxid_std_contracts.h` for C++ libc++/libstdc++ and
`oxid_kernel_contracts.h` for `--profile=linux-kernel`) and built-in
out-of-line contracts are active automatically for their respective profile
unless `--no-default-contracts` is passed:

* `src/abseil.rs`: Abseil C++ (`absl::Mutex`, `absl::MutexLock`,
  `absl::WriterMutexLock`, `absl::ReaderMutexLock`, `absl::ReleasableMutexLock`,
  `absl::MutexLockMaybe`, `absl::Cleanup`, `absl::Notification`, `absl::Status`,
  `absl::StatusOr`, `absl::Duration`, `absl::Time`, `absl::InlinedVector`,
  `absl::FixedArray`, hash/btree containers, `absl::Span`, `absl::FunctionRef`,
  `absl::AnyInvocable`), active under both `--profile=cpp` and
  `--profile=chromium`.
* `src/chrome.rs`: Chromium, Blink, Oilpan, and JNI APIs (covering type,
  method, parameter, enum-trait, lock, and Mojo `*Proxy` callback rules),
  active under `--profile=chromium`.

Custom headers can be added via `--contracts <path>`, and
`--audit-chrome-contracts <path>` audits built-in rule coverage against real
headers to detect upstream signature drift.

## Ownership, Views, and Containers

| Annotation | Applies to | Semantics |
| --- | --- | --- |
| `[[clang::annotate("rust::box")]]` | Class / template | Exclusive owning smart pointer (e.g. `std::unique_ptr`). Move-only; `release()` transfers ownership out. |
| `[[clang::annotate("rust::rc")]]` | Class / template | Reference-counted handle (e.g. `scoped_refptr`). Non-atomic by default (`!Send` across threads unless pointee has `rust::rc_atomic`). |
| `[[clang::annotate("rust::rc_atomic")]]` | Class | Pointee uses thread-safe atomic reference counting. |
| `[[clang::annotate("rust::weak")]]` | Class / template | Weak reference handle (`!Send`). Dereferencing yields a call-scoped view. |
| `[[clang::annotate("rust::raw_ptr")]]` | Class / template | Non-owning raw pointer wrapper (`!Send`, `!Sync`, lifetime-tracked). |
| `[[gsl::Pointer]]` | Class / template | Non-owning view (e.g. `std::string_view`, `std::span`, `std::reference_wrapper`). |
| `[[gsl::Owner]]` | Class / template | Owning container/object marker (does not override structural `Send`/`Sync`). |
| `[[clang::annotate("rust::owns_args")]]` | Class template | Value container whose `Send`/`Sync` composes structurally from its template type arguments (e.g. `std::vector`, `std::optional`, `std::pair`). |
| `[[clang::annotate("rust::container")]]` | Class / template | Trusted container whose pure read accessors do not run arbitrary foreign callbacks. |
| `[[clang::annotate("rust::guard")]]` | Class | Scoped access guard whose destructor ends access; references derived from it borrow the guard. |
| `[[clang::annotate("rust::once_box")]]` | Class | Write-once cell that cannot be reset while a guard borrows it. |
| `[[clang::annotate("rust::drop_cancels")]]` | Class | Member whose destructor cancels retained callbacks/pointers (e.g. timers, subscriptions). |
| `[[clang::annotate("rust::owned_by_peer")]]` | Class | Pointee lifetime guaranteed by a peer relationship. |
| `[[clang::annotate("rust::runtime_owned")]]` | Class | Lifetime owned by external runtime (e.g. `_JNIEnv`, `_jobject`). |
| `[[clang::annotate("rust::snapshot_iter")]]` | Class | Iterator operating over a snapshot safe against container mutation. |
| `[[clang::annotate("rust::inert_copy")]]` | Class | Copy/move/destroy runs no foreign user code. |

## Concurrency, Locks, and Statics

| Annotation | Applies to | Semantics |
| --- | --- | --- |
| `[[clang::annotate("rust::send")]]` | Class | Declares the type safe to move across threads (`Send`). Not inherited by derived classes. |
| `[[clang::annotate("rust::sync")]]` | Class | Declares shared references safe across threads (`Sync`). Not inherited by derived classes. |
| `[[clang::annotate("rust::atomic")]]` | Class | Atomic primitive (`Send + Sync`, safe in static storage). |
| `[[clang::annotate("rust::lazy_lock")]]` | Class / template | Thread-safe lazy initialization wrapper (e.g. `base::NoDestructor`); inner type must be `Sync`. |
| `[[clang::annotate("rust::lock")]]` | Class | Mutex/lock primitive (e.g. `base::Lock`, `base::internal::CheckedLock`, `absl::Mutex`). |
| `[[clang::annotate("rust::lock_guard")]]` | Class | Scoped exclusive lock acquisition guard (e.g. `base::AutoLock`, `absl::MutexLock`, `absl::WriterMutexLock`). Shared, releasable, or nullable guards (`absl::ReaderMutexLock`, `absl::ReleasableMutexLock`, `absl::MutexLockMaybe`) are excluded from `rust::lock_guard` and modeled as `rust::guard` instead so they retain their mutex borrow until destruction without authorizing exclusive `GUARDED_BY` writes. |
| `[[clang::annotate("rust::lock_release")]]` | Class | Scoped lock suspension guard (e.g. `base::AutoUnlock`). |
| `[[clang::annotate("rust::reentrant")]]` | Class | Reentrant lock (disables non-reentrant aliasing assumptions across external calls). |
| `GUARDED_BY(mu)` / `ABSL_GUARDED_BY(mu)` / `PT_GUARDED_BY(mu)` | Field | Enforces that `mu` (declared on this class or a base class) is held whenever the field is accessed. |
| `EXCLUSIVE_LOCKS_REQUIRED(mu)` / `ABSL_EXCLUSIVE_LOCKS_REQUIRED(mu)` / `REQUIRES(mu)` | Method | Enforces that callers hold `mu` across the call and treats `mu` as held in the method body. |

## Callbacks and Task Boundaries

| Annotation | Applies to | Semantics |
| --- | --- | --- |
| `[[clang::annotate("rust::fn_mut")]]` | Class / template | Callback/closure wrapper (e.g. `std::function`, `absl::AnyInvocable`, `absl::FunctionRef`, `base::OnceCallback`). |
| `[[clang::annotate("rust::rc_clone")]]` | Function | Callback binder whose arguments are captured into the returned callback (e.g. `base::BindOnce`). |
| `[[clang::annotate("rust::args_to_target")]]` | Function | Call whose arguments cross directly to a target sequence/thread. |
| `[[clang::annotate("rust::requires(<bounds>)")]]` | Parameter | Declares required capture bounds (`Send`, `Sync`, `'static`, joined with `+`; empty `rust::requires()` means no bounds). Checked at call sites and verified against the callee body via `CanCall`. |
| `[[clang::annotate("rust::returns(<bounds>)")]]` | Function | Declares capture bounds promised on the returned callback. |
| `[[clang::annotate("rust::runs_on_caller")]]` | Parameter | Callback executes synchronously on the calling thread before the call returns. |
| `[[clang::annotate("rust::runs_on_target_sequence")]]` | Parameter | Callback runs on the receiver's sequence; `Send` is waived only when the receiver is provably the current sequence (`rust::current_sequence`) and never reassigned or mutably aliased. |
| `[[clang::annotate("rust::current_sequence")]]` | Function | Returns a handle bound to the currently executing sequence (such as a current-sequence task runner or a sequence-bound Mojo `Remote` proxy accessor). |
| `[[clang::annotate("rust::reply_on_origin")]]` | Parameter | Reply callback runs on the origin sequence (`'static`, `Send` waived). |
| `[[clang::annotate("rust::result_to_origin")]]` | Parameter | Task return value crosses back to the origin sequence (must be `Send`). |
| `[[clang::annotate("rust::scoped_to_receiver")]]` | Parameter | Callback lifetime is bounded by a local receiver carrying `rust::join_on_drop`. |
| `[[clang::annotate("rust::join_on_drop")]]` | Class | Worker/scope type whose destructor joins all posted tasks. |
| `[[clang::annotate("rust::posts_only")]]` | Function | Function only posts work and runs no synchronous user callbacks on the caller. |
| `[[clang::annotate("rust::sequence_bound")]]` | Class | Object bound to a single sequence. |

## Lifetimes and Escapes

| Annotation | Applies to | Semantics |
| --- | --- | --- |
| `[[clang::lifetimebound]]` | Method / parameter | Return value borrows `this` (on a method) or the annotated parameter, even when the return type is a value record. |
| `[[clang::noescape]]` / `[[clang::annotate("rust::noescape")]]` | Parameter / function | Pointer or callback argument is not retained past the call. |
| `[[clang::annotate("rust::borrows_self")]]` | Method | Return value borrows `this`. |
| `[[clang::annotate("rust::scoped_to(process)")]]` | Class | Process-lifetime singleton; pointers returned from external functions may carry `'static`. |
| `[[clang::annotate("rust::retain_checked")]]` | Function / class | Retention has been audited separately. |

## Example

```cpp
class [[clang::annotate("rust::lock")]] Mutex {
 public:
  void Lock();
  void Unlock();
};

class [[clang::annotate("rust::lock_guard")]] AutoLock {
 public:
  explicit AutoLock(Mutex& m);
  ~AutoLock();
};

class Counter {
 public:
  void Increment() {
    AutoLock guard(mu_);
    count_ += 1;
  }

 private:
  Mutex mu_;
  int count_ __attribute__((guarded_by(mu_))) = 0;
};
```
