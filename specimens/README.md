# Oxidizable specimens

Each `s<nn>_<pattern>.cc` is a standalone synthetic executable that depends only
on `//base` and exercises one C++ ownership, aliasing, or cross-thread lifetime
hazard (or, for `s15_reentrant_reset_same_thread_null_deref`, a same-thread
`std::unique_ptr::reset()` null dereference that safe Rust models via `Option`).
Running a binary ends in a crash, a `CHECK` failure, or a sequence/thread-safety
`DCHECK`; none exits 0 under normal conditions.

The specimens are inputs for `oxidizer`. Building them as executables
requires a Chromium checkout, since they include `//base` headers.

## Canonical archetypes

31 of the 32 synthetic cases reduce to 11 archetypes. Within one archetype the
C++ shares the same ownership graph and thread hand-off, and the Rust shadow
model fails on the same borrow or auto-trait rule; the remaining members vary
the container or wrapper type (`std::vector`, `base::flat_map`, `std::set`,
`base::circular_deque`, `raw_ptr`, `std::ref`, `void*`). Four members of
archetype 9 use PartitionAlloc-backed `raw_ptr` or `Unretained` forms that
BackupRefPtr quarantines at runtime in processes where BRP is active.

| # | Archetype | Canonical specimen | Additional variants | Rejecting rule, rustc error |
|---|---|---|---|---|
| 1 | Partial locking: one object mixes `GUARDED_BY` fields with unguarded fields, and `this` is handed to a worker touching both | `s02_partial_lock_unguarded_callback_ptr` | `s01` | `&'static mut self` hand-off, E0499 / E0521 |
| 2 | Unsynchronized container shared across threads through a `raw_ptr` / `raw_ref` adapter | `s04_raw_ref_adapter_unlocked_flat_map` | `s03`, `s09` | Adapter holding `&'a mut Owner` moved to worker, E0521 |
| 3 | `RefCountedThreadSafe` object with an unguarded field mutated from another thread | `s07_arc_unlocked_member_mutation` | `s05`, `s06`, `s08`, `s14` | `Arc<T>` yields `&T` only (`!Sync` cell), E0277 / E0596 |
| 4 | Process-wide static (`NoDestructor`, `LazyInstance`) mutated from several threads | `s12_no_destructor_static_vector_mutation` | `s10` | Mutable static global / shared static ref, `mutable_static_global` / E0596 |
| 5 | Pointer into a `GUARDED_BY` field escapes the `AutoLock` scope | `s11_lock_guard_map_ptr_escape` | `s13` | Reference borrowed from `MutexGuard` escapes, E0515 / E0521 |
| 6 | `base::WeakPtr<T>` resolved or dropped across threads away from the sequence owning `T` | `s17_cross_thread_weak_ptr_deref` | `s16`, `s18` | `WeakPtr<T>` is `!Send`, E0277 |
| 7 | Sequence-affine destructor runs on another thread when a bound callback is dropped there | `s23_sequence_affine_dtor_cross_thread_drop` | `s24` | Bound payload is `!Send` / `!Sync`, E0277 |
| 8 | Non-atomic `base::RefCounted<T>` shared across threads | `s25_non_atomic_refcounted_cross_thread_share` | (none) | `Rc<T>` is `!Send`, E0277 |
| 9 | Non-owning pointer (`Unretained`, `raw_ptr`, `std::ref`, `void*`) bound into a callback that outlives the owner | `s21_unretained_repeating_callback_escape` | `s19`, `s20`, `s22`, `s27`, `s28`, `s29`, `s32` | `&'a mut T` captured by a `'static` callback, E0521 / E0308 |
| 10 | Container element pointer or iterator bound into a callback, container mutated before it runs | `s31_set_iterator_bound_across_erase` | `s26` | Element or iterator borrow escapes to `'static`, E0521 / E0502 |
| 11 | `std::string_view` over a stack `std::string` crosses `BindPostTaskToCurrentDefault` | `s30_stack_string_view_across_post_task` | (none) | E0597 on the local, E0521 at the post |

## Same-thread null reset: `s15_reentrant_reset_same_thread_null_deref`

`s15_reentrant_reset_same_thread_null_deref` resets a `std::unique_ptr` on the
worker thread during a nested synchronous call and then dereferences it on the
same thread. In safe Rust that state is an `Option` set to `None` (unwrapping
panics deterministically rather than corrupting memory); the cross-thread
`Unretained(this)` post in `Terminate()` is separately rejected with E0521.
