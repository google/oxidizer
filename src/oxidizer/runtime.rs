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


//! Embedded `oxid_runtime` Rust prelude, `rustc` verification runner, report
//! finalization, and `CanCall` contract-graph emission.

use super::*;


pub fn emit_oxid_runtime_mod() -> String {
    r#"pub mod oxid_runtime {
    use core::marker::PhantomData;

    /// `Derived: CppUpcast<Base>` is written by the translator for each
    /// derived-to-base conversion Clang checked, and is what `upcast` asks.
    pub trait CppUpcast<Base> {}
    impl<T> CppUpcast<T> for T {}

    /// What `CppPtr::reborrow` and `CppPtr::into_mut` ask of the pointee:
    /// a `CppPtr` is the shared view a const method's `T*` result is, and
    /// no type implements this, so a mutation through such a view is a
    /// rustc rejection that names it (`mutation_through_const_view`).
    pub trait CppMutableThroughConstView {}

    #[repr(transparent)]
    pub struct CppPtr<'a, T>(usize, PhantomData<&'a T>);
    impl<'a, T> Copy for CppPtr<'a, T> {}
    impl<'a, T> Clone for CppPtr<'a, T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }
    impl<'a, 'b, T, U> PartialEq<CppPtr<'b, U>> for CppPtr<'a, T> {
        #[inline]
        fn eq(&self, other: &CppPtr<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, T> Eq for CppPtr<'a, T> {}
    impl<'a, T> CppPtr<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppPtr(raw, PhantomData) }
        #[inline]
        pub fn null() -> Self { CppPtr(0, PhantomData) }
        #[inline]
        pub fn raw(self) -> usize { self.0 }
        #[inline]
        pub fn is_null(self) -> bool { self.0 == 0 }
        #[inline]
        pub fn as_const(self) -> CppRef<'a, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_exclusive(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn upcast<U>(self) -> CppPtr<'a, U> where T: CppUpcast<U> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'a, T> where T: CppMutableThroughConstView { CppMut(self.0, PhantomData) }
        #[inline]
        pub fn into_mut(self) -> CppMut<'a, T> where T: CppMutableThroughConstView { CppMut(self.0, PhantomData) }
        #[inline]
        pub fn as_ptr(self) -> CppPtr<'a, T> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn into_ptr(self) -> CppPtr<'a, T> { self }
    }

    #[repr(transparent)]
    pub struct CppRef<'a, T>(usize, PhantomData<&'a T>);
    impl<'a, T> Copy for CppRef<'a, T> {}
    impl<'a, T> Clone for CppRef<'a, T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }
    impl<'a, T> CppRef<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppRef(raw, PhantomData) }
        #[inline]
        pub fn raw(self) -> usize { self.0 }
        #[inline]
        pub fn as_const(self) -> CppRef<'a, T> { self }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_exclusive(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> { self }
        #[inline]
        pub fn upcast<U>(self) -> CppRef<'a, U> where T: CppUpcast<U> { CppRef(self.0, PhantomData) }
        /// A shared reference reborrows as shared. Passing the result where a
        /// `CppMut` is required is the const-correctness verdict (E0308
        /// `expected CppMut, found CppRef`).
        #[inline]
        pub fn reborrow(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn as_ptr(self) -> CppPtr<'a, T> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn unverified_rawptr(&self) -> CppUnverifiedPtr<T> {
            CppUnverifiedPtr(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppMut<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, 'b, T, U> PartialEq<CppPtr<'b, U>> for CppMut<'a, T> {
        #[inline]
        fn eq(&self, other: &CppPtr<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, 'b, T, U> PartialEq<CppMut<'b, U>> for CppPtr<'a, T> {
        #[inline]
        fn eq(&self, other: &CppMut<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, 'b, T, U> PartialEq<CppMut<'b, U>> for CppMut<'a, T> {
        #[inline]
        fn eq(&self, other: &CppMut<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, T> Eq for CppMut<'a, T> {}
    impl<'a, T> CppMut<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppMut(raw, PhantomData) }
        #[inline]
        pub fn null() -> Self { CppMut(0, PhantomData) }
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
        #[inline]
        pub fn is_null(&self) -> bool { self.0 == 0 }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn into_mut(self) -> CppMut<'a, T> {
            self
        }
        #[inline]
        pub fn upcast<U>(self) -> CppMut<'a, U> where T: CppUpcast<U> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn as_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_ptr(&self) -> CppPtr<'_, T> {
            CppPtr(self.0, PhantomData)
        }
        #[inline]
        pub fn into_ptr(self) -> CppPtr<'a, T> {
            CppPtr(self.0, PhantomData)
        }
        #[inline]
        pub fn unverified_rawptr(&self) -> CppUnverifiedPtr<T> {
            CppUnverifiedPtr(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppOwned<T>(usize, PhantomData<T>);
    impl<T> CppOwned<T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppOwned(raw, PhantomData) }
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
        #[inline]
        pub fn as_ref(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppUninitSlot<'a, T>(usize, PhantomData<fn(&'a mut T) -> &'a mut T>);
    impl<'a, T> CppUninitSlot<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppUninitSlot(raw, PhantomData) }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
    }

    #[repr(transparent)]
    pub struct CppLocalSlot<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, T> CppLocalSlot<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppLocalSlot(raw, PhantomData) }
        #[inline]
        pub fn borrow_slot(&mut self) -> CppSlotBorrow<'_, T> {
            CppSlotBorrow(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppSlotBorrow<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, T> CppSlotBorrow<'a, T> {
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
    }

    pub struct CppSlotDropGuard<'a, T> {
        slot: usize,
        drop_fn: unsafe extern "C" fn(usize),
        _marker: PhantomData<&'a mut T>,
    }
    impl<'a, T> CppSlotDropGuard<'a, T> {
        #[inline]
        pub unsafe fn from_raw(
            slot: usize,
            drop_fn: unsafe extern "C" fn(usize),
        ) -> Self {
            CppSlotDropGuard { slot, drop_fn, _marker: PhantomData }
        }
    }
    impl<'a, T> Drop for CppSlotDropGuard<'a, T> {
        #[inline]
        fn drop(&mut self) {
            unsafe { (self.drop_fn)(self.slot) };
        }
    }

    /// A local record, alive until its `CppSlotDropGuard` runs. `'a` is
    /// invariant so that it cannot be shortened below the guard's: a bound
    /// that must outlive the record (`require_send_scoped`) then reaches
    /// the guard's drop point.
    #[repr(transparent)]
    pub struct CppScopedRecord<'a, T>(usize, PhantomData<fn(&'a mut T) -> &'a mut T>);
    impl<'a, T> CppScopedRecord<'a, T> {
        #[inline]
        pub unsafe fn from_raw(ptr: usize) -> Self {
            CppScopedRecord(ptr, PhantomData)
        }
        #[inline]
        pub fn as_ref(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn view_ref(&self) -> CppRef<'a, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn into_owned(self) -> CppOwned<T> {
            CppOwned(self.0, PhantomData)
        }
        #[inline]
        pub fn lock_held(&self) -> CppRef<'_, CppLockHeld> {
            CppRef(self.0, PhantomData)
        }
        /// The held section as a callee requiring the lock receives it:
        /// borrowed from this guard, so it ends with the guard.
        #[inline]
        pub fn held_section(&self) -> CppScopedRecord<'_, CppLockHeld> {
            CppScopedRecord(self.0, PhantomData)
        }
        #[inline]
        pub fn lock_released(&mut self) -> CppMut<'_, CppLockHeld> {
            CppMut(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppUnverifiedPtr<T>(usize, PhantomData<*mut T>);
    impl<T> Copy for CppUnverifiedPtr<T> {}
    impl<T> Clone for CppUnverifiedPtr<T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }

    /// A callback built by a bind call, carrying its captures as `C`:
    /// `Send` exactly when every capture is.
    #[repr(transparent)]
    pub struct CppBound<C>(usize, PhantomData<C>);
    impl<C> CppBound<C> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppBound(raw, PhantomData) }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
    }

    /// Shared ownership of a refcounted object (`scoped_refptr` / a bound
    /// `this`). `K` is the kind of count: with `CppAtomicRefCount` the
    /// handle is `Send` and `Sync` when the pointee is `Send + Sync`, as
    /// for `Arc`; with the default `CppLocalRefCount` it is neither, as
    /// for `Rc`, whatever the pointee promises.
    pub struct CppRc<T, K = CppLocalRefCount>(PhantomData<*const T>, PhantomData<K>);
    pub struct CppAtomicRefCount;
    pub struct CppLocalRefCount;
    unsafe impl<T: Send + Sync> Send for CppRc<T, CppAtomicRefCount> {}
    unsafe impl<T: Send + Sync> Sync for CppRc<T, CppAtomicRefCount> {}

    /// A `WeakPtr`: resolved on the sequence that issued it, so never
    /// `Send`.
    pub struct CppWeak<T>(PhantomData<*mut T>);

    /// An owned value whose layout reaches no code, pointer or user type.
    pub struct CppPlainData;

    /// A pointer, reference or pointer wrapper held by a composed record:
    /// it aliases something the record does not own, so the record is
    /// neither `Send` nor `Sync` through it, as a Rust struct holding a raw
    /// pointer is.
    pub struct CppRawPointer(PhantomData<*mut ()>);

    /// A capture that aliases the caller's frame or has no contract: never
    /// `Send`.
    pub struct CppUnverifiedCapture<T>(PhantomData<*mut T>);

    /// A callback returned by a `rust::returns_send_callback` function
    /// (`base::BindPostTask`): a relay that holds the target runner and
    /// delivers the inner callback to it, run or unrun, given an inner
    /// callback that is itself `Send + 'static` (the parameter's own
    /// bound). The contract promises `Send + 'static` of the relay and
    /// nothing about sharing it: `Cell` keeps it `!Sync`.
    pub struct CppRelayedCallback(PhantomData<std::cell::Cell<()>>);

    /// A callback whose producer declares `rust::returns(Send + Sync +
    /// 'static)`, and one that declares `rust::returns('static)` (`!Send`,
    /// `!Sync`).
    pub struct CppProvidedSendSync(PhantomData<()>);
    pub struct CppProvidedStatic(PhantomData<*const ()>);
    /// `rust::returns(Sync + 'static)`: shareable, not movable to another
    /// thread (`MutexGuard` is `Sync` and `!Send`).
    pub struct CppProvidedSyncStatic(PhantomData<std::sync::MutexGuard<'static, ()>>);

    /// The check of a returned value against the function's own
    /// `rust::returns` declaration; its name in a diagnostic identifies a
    /// refuted return contract (`name_diagnostics`).
    pub fn require_returns_none<F>(f: F) -> F { f }
    pub fn require_returns_send<F: Send>(f: F) -> F { f }
    pub fn require_returns_sync<F: Sync>(f: F) -> F { f }
    pub fn require_returns_static<F: 'static>(f: F) -> F { f }
    pub fn require_returns_send_sync<F: Send + Sync>(f: F) -> F { f }
    pub fn require_returns_send_static<F: Send + 'static>(f: F) -> F { f }
    pub fn require_returns_sync_static<F: Sync + 'static>(f: F) -> F { f }
    pub fn require_returns_send_sync_static<F: Send + Sync + 'static>(f: F) -> F { f }

    /// An owning pointer wrapper (`std::unique_ptr<T, D>`) moved into a
    /// capture: `Send` when the pointee and the deleter are.
    pub struct CppBox<T, D = CppPlainData>(PhantomData<(T, D)>);

    /// A `rust::guard` object that lives only to the end of a full
    /// expression. A pointer or reference taken through it borrows this
    /// stand-in, which is declared in a block around the call.
    pub struct CppGuardTemporary;

    /// The critical section a `rust::lock_guard` local opens: a borrow a
    /// pointer read from a `GUARDED_BY` field carries, so that it ends with
    /// the guard.
    pub struct CppLockHeld;
    impl CppGuardTemporary {
        #[inline]
        pub fn borrow_mut(&mut self) -> CppMut<'_, CppGuardTemporary> {
            CppMut(self as *mut _ as usize, PhantomData)
        }
    }

    /// The task boundary: a callback handed to code outside the TU may run
    /// or be dropped on another sequence at any later time.
    #[inline]
    pub fn require_send<F: Send + 'static>(f: F) -> F { f }

    /// A callback handed to a callee whose parameter carries a
    /// retention-only contract (`noescape`): it may run on another thread,
    /// but not after the call returns, so the frame may be borrowed.
    #[inline]
    pub fn require_send_for_call<F: Send>(f: F) -> F { f }

    /// A callback handed to a `rust::reply_on_origin` parameter: run or
    /// dropped on the calling sequence at a later time, and only
    /// transported through other sequences in between, so `Send` is not
    /// required but nothing of the frame may be borrowed.
    #[inline]
    pub fn require_origin_reply<F: 'static>(f: F) -> F { f }

    /// The value a task returns to the origin sequence
    /// (`rust::result_to_origin`) crosses sequences once.
    #[inline]
    pub fn require_send_value<T: Send>() {}

    #[inline]
    pub fn require_sync_value<T: Sync>() {}

    #[inline]
    pub fn require_const_cast_mutable<T: CppMutableThroughConstView>() {}

    #[inline]
    pub fn require_owned_dealloc<T>(_owned: CppOwned<T>) {}

    /// The capture bound a callee declares with `rust::requires(...)`: one
    /// identity function per subset of `Send`, `Sync` and `'static`, so the
    /// generated code names exactly what the declaration said.
    #[inline]
    pub fn require_declared_none<F>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send<F: Send>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_sync<F: Sync>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_static<F: 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_sync<F: Send + Sync>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_static<F: Send + 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_sync_static<F: Sync + 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_sync_static<F: Send + Sync + 'static>(f: F) -> F { f }

    /// A callback posted to a `rust::join_on_drop` local: it may run on
    /// another thread until that local is destroyed, so every borrow must
    /// outlive the local. `&mut` keeps `'env` invariant, as
    /// `std::thread::Scope` does.
    #[inline]
    pub fn require_send_scoped<'env, T, F: Send + 'env>(
        _scope: &mut CppScopedRecord<'env, T>,
        f: F,
    ) -> F { f }

    #[inline]
    pub fn keep_alive<T>(_val: T) {}

    #[inline]
    pub fn alias_mut<'a, T, U>(primary: CppMut<'a, T>, _peer: &mut U) -> CppMut<'a, T> {
        primary
    }

    pub fn any_order() -> bool {
        true
    }
}"#
    .to_string()
}

pub(super) static RUSTC_VERIFY_COUNTER: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

pub fn verify_module_with_rustc_detailed(
    config: &RunConfig,
    module_name: &str,
    rust_code: &str,
    ffi_code: &str,
) -> Result<(bool, String, String), String> {
    let seq = RUSTC_VERIFY_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let base_dir = config.work_dir.clone().unwrap_or_else(std::env::temp_dir);
    let tmp_dir = base_dir.join(format!(
        "oxid_verify_{}_{}_{}",
        std::process::id(),
        module_name,
        seq
    ));
    fs::create_dir_all(&tmp_dir).map_err(|e| e.to_string())?;
    let rs_path = tmp_dir.join(format!("{module_name}.rs"));
    let lib_path = tmp_dir.join("__oxid_crate_root.rs");
    let rmeta_path = tmp_dir.join(format!("lib{module_name}.rmeta"));
    fs::write(&rs_path, rust_code).map_err(|e| e.to_string())?;
    let runtime_mod = emit_oxid_runtime_mod();
    let lib_content = format!(
        "#![allow(non_snake_case, dead_code, unused_imports, unused_mut)]\n{runtime_mod}\npub mod {module_name};\n{ffi_code}\n"
    );
    fs::write(&lib_path, &lib_content).map_err(|e| e.to_string())?;
    let rustc_bin = config.resolve_rustc_bin();
    let output = std::process::Command::new(&rustc_bin)
        .args([
            "--edition=2024",
            "--crate-type=rlib",
            "--emit=metadata",
            "--error-format=json",
            lib_path.to_str().unwrap(),
            "-o",
            rmeta_path.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("Failed to invoke rustc ({}): {e}", rustc_bin.display()))?;
    let _ = fs::remove_dir_all(&tmp_dir);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stderr, lib_content))
}

pub(super) fn extract_rustc_error_codes(stderr: &str) -> Vec<String> {
    let mut err_codes = BTreeSet::new();
    for line in stderr.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with('{') || !trimmed.contains("\"level\":\"error\"") {
            continue;
        }
        if let Some(c_pos) = trimmed.find("\"code\":{\"code\":\"") {
            let after = &trimmed[c_pos + "\"code\":{\"code\":\"".len()..];
            if let Some(end_q) = after.find('"') {
                err_codes.insert(after[..end_q].to_string());
            }
        }
    }
    err_codes.into_iter().collect()
}

pub(super) fn to_reports(
    funcs: &[analyzer::AnalyzedFunc<'_>],
    abs_path: &str,
    sym_table: &FuncSymbolTable,
) -> Vec<FunctionReport> {
    funcs
        .iter()
        .map(|f| {
            let returns_callback = analyzer::type_has_attr(
                analyzer::strip_ref(f.cursor.result_type()),
                "rust::fn_mut",
            );
            let in_main_file = f
                .cursor
                .location()
                .file
                .as_deref()
                .map(analyzer::lex_normpath)
                .as_deref()
                == Some(abs_path);
            let usr = f.cursor.usr();
            let rust_symbol = sym_table
                .get(&usr)
                .map(str::to_string)
                .unwrap_or_else(|| sanitize_ident(&f.qname));
            FunctionReport {
                name: f.qname.clone(),
                usr,
                rust_symbol,
                line: f.cursor.location().line,
                in_main_file,
                assumptions: Vec::new(),
                verification: String::new(),
                obligations: Vec::new(),
                contracts: Vec::new(),
                checks: Vec::new(),
                attempted_checks: Vec::new(),
                guarantees: if returns_callback {
                    vec!["callback_capture".to_string()]
                } else {
                    Vec::new()
                },
                hand_offs: Vec::new(),
                call_sites: Vec::new(),
                requirements: Vec::new(),
            }
        })
        .collect()
}

/// Assumptions every verdict rests on, independent of the function body:
/// the generated model is checked as if the object graph were touched by
/// one sequence at a time, and FFI entry parameters (`this`, references,
/// pointers) are taken to be valid for the duration of the call.
pub(super) const MODEL_ASSUMPTIONS: [&str; 2] = ["single_sequence_execution", "ffi_entry_axiom"];

/// Checks `rustc` performs on every translated body.
pub(super) const MODEL_CHECKS: [&str; 2] = ["borrow_lifetime", "exclusive_access"];

/// Fills each function report's tags and verification from the notes the
/// translation recorded and the result's verdict.
pub(super) fn finish_reports(res: &mut OxidationResult) {
    let noted = analyzer::take_assumptions();
    for f in &mut res.functions {
        let mut tags: BTreeSet<String> =
            MODEL_ASSUMPTIONS.iter().map(|t| t.to_string()).collect();
        if let Some(n) = noted.get(&f.usr) {
            tags.extend(n.iter().cloned());
        }
        let mut checks: BTreeSet<String> = BTreeSet::new();
        checks.extend(tags.iter().filter_map(|t| t.strip_prefix("check:")).map(str::to_string));
        tags.retain(|t| !t.starts_with("check:"));
        f.obligations = tags
            .iter()
            .filter(|t| t.starts_with("caller_obligation:") || t.starts_with("producer_obligation:"))
            .cloned()
            .collect();
        f.contracts = tags.iter().filter(|t| t.starts_with("contract:")).cloned().collect();
        f.hand_offs = tags
            .iter()
            .filter_map(|t| t.strip_prefix("hand_off:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("hand_off:"));
        f.call_sites = tags
            .iter()
            .filter_map(|t| t.strip_prefix("call_site:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("call_site:"));
        f.requirements = tags
            .iter()
            .filter_map(|t| t.strip_prefix("record:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("record:"));
        f.verification = if let Some(v) = res.excluded.get(&f.usr) {
            v.clone()
        } else if res.verified_usrs.contains(&f.usr) {
            if f.obligations.is_empty() { "unconditional" } else { "conditional" }.to_string()
        } else {
            // The loop accounts for every function; this is a module that
            // never came out clean.
            format!("not_verified:{}", res.reason.split('|').next().unwrap_or("no_clean_run"))
        };
        // Only a verified body's checks held; the model checks were asked
        // of every body some rustc run read, and of no other.
        let verified = matches!(f.verification.as_str(), "unconditional" | "conditional");
        let mut checks: Vec<String> = checks.into_iter().collect();
        if verified || res.rendered_usrs.contains(&f.usr) {
            for c in MODEL_CHECKS {
                if !checks.iter().any(|x| x == c) {
                    checks.insert(0, c.to_string());
                }
            }
        }
        if verified {
            f.checks = checks;
            f.attempted_checks = Vec::new();
        } else {
            f.guarantees.clear();
            f.checks = Vec::new();
            f.attempted_checks = checks;
        }
        f.assumptions = tags.into_iter().collect();
    }
}

/// Functions whose recorded `depends` rest on a contract the TU refuted:
/// a callee excluded with `rejected:contract_mismatch:` (its body needs
/// more than its declaration states) refutes the declaration every
/// caller checked against, and a requirement derived from a callee's
/// body (`basis: body`) falls with that callee. Read from the current
/// notes, to a fixpoint; returns the new exclusions.
pub(super) fn unresolved_by_contract(
    excluded: &HashMap<String, String>,
    qname_of: &HashMap<String, String>,
) -> Vec<(String, String)> {
    let notes = {
        let n = analyzer::take_assumptions();
        analyzer::merge_notes(n.clone());
        n
    };
    // usr -> [(callee usr, basis, slot)]
    let deps: HashMap<&String, Vec<(String, String, String)>> = notes
        .iter()
        .map(|(usr, set)| {
            let d = set
                .iter()
                .filter_map(|n| crate::diag::parse_json(n.strip_prefix("record:")?))
                .filter(|j| j.get("subject").and_then(crate::diag::Json::as_str) == Some("depends"))
                .filter_map(|j| {
                    Some((
                        j.get("usr").and_then(crate::diag::Json::as_str)?.to_string(),
                        j.get("basis").and_then(crate::diag::Json::as_str)?.to_string(),
                        j.get("slot").and_then(crate::diag::Json::as_str).unwrap_or("parameter").to_string(),
                    ))
                })
                .collect();
            (usr, d)
        })
        .collect();
    // A callee whose body refuted its parameter declaration, and one whose
    // body refuted its return declaration; each refutes only its own slot.
    let refuted_params: HashSet<&String> =
        excluded.iter().filter(|(_, v)| v.starts_with("rejected:contract_mismatch:")).map(|(u, _)| u).collect();
    let refuted_returns: HashSet<&String> =
        excluded.iter().filter(|(_, v)| v.starts_with("rejected:returns_refuted:")).map(|(u, _)| u).collect();
    let mut unresolved: HashMap<String, String> = HashMap::new();
    loop {
        let mut added = false;
        for (usr, d) in &deps {
            if excluded.contains_key(*usr) || unresolved.contains_key(*usr) {
                continue;
            }
            let hit = d.iter().find(|(callee, basis, slot)| {
                (slot == "return" && refuted_returns.contains(callee))
                    || (slot != "return" && refuted_params.contains(callee))
                    || (basis == "body" && unresolved.contains_key(callee))
            });
            if let Some((callee, _, _)) = hit {
                let name = qname_of.get(callee).cloned().unwrap_or_else(|| callee.clone());
                unresolved.insert((*usr).clone(), format!("not_verified:callee_contract_mismatch:{name}"));
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    unresolved.into_iter().collect()
}

/// Verifies one function at a time: a function the translator cannot
/// express, or that rustc rejects, is taken out (its callers reach it
/// through a thunk, as they reach any callee outside the module) and the
/// rest is rendered and checked again, until a clean rustc run or nothing
/// is left. Each verdict is then final for its function: `unconditional`
/// or `conditional` for a function present in a clean run, `rejected:<codes>`
/// for one named by rustc or by a translator verdict,


/// One function of the callback contract graph: a Rust type `Fn_*` with
/// one `CanCall<(C0, ..)>` impl whose generic parameters are the function's
/// callback slots (`analyzer::callback_slots`). A slot's condition is its
/// declared `rust::requires` bound when there is one, else what the body
/// hands the value to: bounds for consumers outside the TU (leaves), and
/// `Fn_callee: CanCall<..>` for a TU-local callee it is forwarded into
/// (edges). rustc then composes the conditions through the graph, and a
/// declared slot whose body needs more than the declaration is a type
/// error in the generated impl.
#[derive(Clone, Debug)]
pub struct ContractFn {
    pub qname: String,
    pub rust_symbol: String,
    pub cpp_line: u32,
    pub type_name: String,
    /// Parameter index of each slot, in slot order.
    pub slots: Vec<usize>,
    /// Per slot: the declared bound, if any.
    pub declared: Vec<Option<analyzer::Bounds>>,
    /// Per slot: the bounds its consumers outside the TU require.
    pub leaf: Vec<analyzer::Bounds>,
    /// Per slot: (callee USR, callee parameter index) it is forwarded to.
    pub edges: Vec<Vec<(String, usize)>>,
    /// Part of a cycle: no impl is emitted and the slot falls back to the
    /// fixpoint's requirement (`unresolved:callback_contract_cycle`).
    pub in_cycle: bool,
}

/// Builds the contract graph of the TU's functions with callback slots.
pub(super) fn contract_graph<'tu>(
    ordered_sigs: &[OxidizedFuncSig<'tu>],
    fx: &analyzer::TuEffects,
    module_name: &str,
) -> HashMap<String, ContractFn> {
    let prefix = format!("__oxidized_{module_name}_");
    let mut graph: HashMap<String, ContractFn> = HashMap::new();
    for sig in ordered_sigs {
        let slots = analyzer::callback_slots(sig.cursor);
        if slots.is_empty() {
            continue;
        }
        let usr = sig.cursor.usr();
        let mut hash: u64 = 1469598103934665603;
        for b in usr.bytes() {
            hash ^= b as u64;
            hash = hash.wrapping_mul(1099511628211);
        }
        let type_name = format!("Fn_{}_{:08x}", sanitize_ident(&sig.qname), hash as u32);
        let parents = analyzer::build_parents(sig.cursor);
        let params = sig.cursor.arguments();
        let owner = if sig.cursor.kind() != K::FUNCTION_DECL { analyzer::owning_class(sig.cursor) } else { None };
        let mut declared = Vec::new();
        let mut leaf = Vec::new();
        let mut edges = Vec::new();
        for &i in &slots {
            let p = params[i];
            declared.push(analyzer::effective_param_requires(sig.cursor, i).ok().flatten());
            let mut bounds = analyzer::Bounds::default();
            let mut fwd: Vec<(String, usize)> = Vec::new();
            for use_ in sig.cursor.walk() {
                if use_.kind() != K::DECL_REF_EXPR
                    || !use_.referenced().is_some_and(|r| r.usr() == p.usr())
                {
                    continue;
                }
                let report = analyzer::callback_value_is_handed(sig.cursor, &parents, use_, owner, fx);
                for (callee, idx) in &report.forwards {
                    if fx.local_fns.contains(callee) && !fwd.contains(&(callee.clone(), *idx)) {
                        fwd.push((callee.clone(), *idx));
                    }
                }
                for (h, site) in &report.consumers {
                    let is_edge = site
                        .as_ref()
                        .is_some_and(|s| fx.local_fns.contains(&s.callee_usr) && fwd.contains(&(s.callee_usr.clone(), s.param_index)));
                    if !is_edge {
                        bounds = bounds.union(analyzer::Requirement::of(h).bounds);
                    }
                }
            }
            leaf.push(bounds);
            edges.push(fwd);
        }
        let short_sym = sig
            .rust_symbol
            .strip_prefix(&prefix)
            .unwrap_or(&sig.rust_symbol)
            .to_string();
        graph.insert(
            usr,
            ContractFn {
                qname: sig.qname.clone(),
                rust_symbol: short_sym,
                cpp_line: sig.cursor.location().line,
                type_name,
                slots,
                declared,
                leaf,
                edges,
                in_cycle: false,
            },
        );
    }
    // Cycles: a function that reaches itself through edges gets no impl.
    let usrs: Vec<String> = graph.keys().cloned().collect();
    for start in &usrs {
        let mut stack: Vec<String> = graph[start].edges.iter().flatten().map(|(u, _)| u.clone()).collect();
        let mut seen: HashSet<String> = HashSet::new();
        while let Some(u) = stack.pop() {
            if &u == start {
                graph.get_mut(start).unwrap().in_cycle = true;
                break;
            }
            if !seen.insert(u.clone()) {
                continue;
            }
            if let Some(f) = graph.get(&u) {
                stack.extend(f.edges.iter().flatten().map(|(v, _)| v.clone()));
            }
        }
    }
    graph
}

pub(super) fn bounds_clause(b: analyzer::Bounds) -> String {
    let mut parts = Vec::new();
    if b.send {
        parts.push("Send");
    }
    if b.sync {
        parts.push("Sync");
    }
    if b.static_ {
        parts.push("'static");
    }
    parts.join(" + ")
}

/// The Rust of the contract graph: the `CanCall` trait, `need`, one type
/// and impl per function (none for a cycle member).
pub(super) fn render_contract_graph(graph: &HashMap<String, ContractFn>) -> Vec<String> {
    let mut out = vec![
        "    /// The callback contract graph: `Fn_f: CanCall<(C0, ..)>` holds when".to_string(),
        "    /// captures of types `C0, ..` may be handed to `f`'s callback slots.".to_string(),
        "    pub trait CanCall<Env> { fn verify() {} }".to_string(),
        "    pub fn need<F: CanCall<Env>, Env>() {}".to_string(),
    ];
    let mut names: Vec<&String> = graph.keys().collect();
    names.sort();
    for usr in names {
        let f = &graph[usr];
        out.push(format!("    pub struct {};", f.type_name));
        if f.in_cycle {
            continue;
        }
        let generics: Vec<String> = (0..f.slots.len()).map(|k| format!("C{k}")).collect();
        let env = format!("({},)", generics.join(", "));
        let mut header_bounds = Vec::new();
        let mut where_clauses = Vec::new();
        let mut body = Vec::new();
        for (k, g) in generics.iter().enumerate() {
            let edge_terms: Vec<String> = f.edges[k]
                .iter()
                .filter_map(|(callee, idx)| {
                    let c = graph.get(callee)?;
                    if c.in_cycle {
                        return None;
                    }
                    let j = c.slots.iter().position(|s| s == idx)?;
                    let callee_env: Vec<String> =
                        (0..c.slots.len()).map(|m| if m == j { g.clone() } else { "()".to_string() }).collect();
                    Some(format!("{}: CanCall<({},)>", c.type_name, callee_env.join(", ")))
                })
                .collect();
            match f.declared[k] {
                Some(d) => {
                    // The declaration is the impl's premise; what the body
                    // needs is asserted inside it, so a declaration weaker
                    // than its body is a type error here.
                    let clause = bounds_clause(d);
                    header_bounds.push(if clause.is_empty() { g.clone() } else { format!("{g}: {clause}") });
                    let leaf = bounds_clause(f.leaf[k]);
                    if !leaf.is_empty() {
                        body.push(format!("fn __leaf_{k}<T: {leaf}>() {{}} __leaf_{k}::<{g}>();"));
                    }
                    for t in &edge_terms {
                        let (ty, rest) = t.split_once(": CanCall<").unwrap();
                        let env = rest.trim_end_matches('>');
                        body.push(format!("need::<{ty}, {env}>();"));
                    }
                }
                None => {
                    let leaf = bounds_clause(f.leaf[k]);
                    header_bounds.push(if leaf.is_empty() { g.clone() } else { format!("{g}: {leaf}") });
                    where_clauses.extend(edge_terms);
                }
            }
        }
        let where_part = if where_clauses.is_empty() {
            String::new()
        } else {
            format!(" where {}", where_clauses.join(", "))
        };
        out.push(format!("    {} {}", crate::diag::OXID_FN_MARKER, f.rust_symbol));
        out.push(format!("    {} {}", crate::diag::CPP_LINE_MARKER, f.cpp_line));
        out.push(format!(
            "    impl<{}> CanCall<{env}> for {}{where_part} {{ fn verify() {{ {} }} }}",
            header_bounds.join(", "),
            f.type_name,
            body.join(" ")
        ));
    }
    out
}

