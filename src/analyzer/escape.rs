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


//! Pointer and reference escape/retention analysis.

use super::*;

pub(super) fn call_retains_refcounted_this(r: Option<Cursor<'_>>) -> bool {
    if decl_has_attr(r, "rust::rc_clone") {
        return true;
    }
    if decl_has_attr(r.and_then(owning_class), "rust::rc") {
        return true;
    }
    if let Some(rc) = r {
        if rc
            .arguments()
            .into_iter()
            .any(|arg| type_tree_has_attr(arg.ty(), "rust::rc", 0))
        {
            return true;
        }
    }
    false
}

pub(super) fn enclosing_ctor_initializer<'tu>(
    parents: &Parents<'tu>,
    mut cur: Cursor<'tu>,
) -> Option<(Cursor<'tu>, Cursor<'tu>)> {
    while let Some(p) = parent_of(parents, cur) {
        if p.kind() == K::CONSTRUCTOR {
            if cur.kind() != K::COMPOUND_STMT {
                return Some((p, cur));
            }
            return None;
        }
        cur = p;
    }
    None
}

/// Whether passing a pointer as `param` is covered by a contract: the callee
/// does not retain it (`noescape`), or retains it under a runtime check that
/// fails before the pointee is used after destruction
/// (`rust::retain_checked`, as `base::ObserverList` does for
/// `base::CheckedObserver`).
pub(super) fn param_retention_is_contracted(callee: Cursor<'_>, param: Cursor<'_>) -> bool {
    ["rust::noescape", "clang::noescape", "noescape", "rust::retain_checked", "rust::runs_on_caller"]
        .iter()
        .any(|a| decl_has_attr(Some(param), a) || type_tree_has_attr(param.ty(), a, 0))
        || decl_has_attr(Some(callee), "rust::noescape")
}

/// Whether the pointee of `t` is a process-lifetime or context-region type,
/// the same contracts that prove raw pointer fields.
pub(super) fn pointee_lifetime_is_contracted(t: Type<'_>, owner_def: Option<Cursor<'_>>) -> bool {
    let pd = pointee_decl(t);
    pd.is_some()
        && (is_singleton_class(pd)
            || (decl_has_attr(owner_def, "rust::scoped_to(context)") && is_context_region(pd)))
}

/// How a value derived from an escape source is represented at the current
/// node while walking up from the source towards its consumer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Flow {
    /// An lvalue naming the source object or a sub-object of it.
    Place,
    /// A pointer or pointer-like view to the source or a sub-object.
    Pointer,
    /// The callee operand of a member call whose receiver is the source.
    Receiver,
}

pub fn is_pointer_like(t: Type<'_>) -> bool {
    t.canonical().kind() == TK::POINTER
        || type_has_attr(t, "gsl::Pointer")
        || type_has_attr(t, "rust::raw_ptr")
}

fn is_non_owning_guard_handle(t: Type<'_>) -> bool {
    type_has_attr(t, "rust::lock_guard")
        || type_has_attr(t, "rust::lock_release")
        || type_has_attr(t, "rust::guard")
}

pub fn strip_ref(t: Type<'_>) -> Type<'_> {
    let ct = t.canonical();
    if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        ct.pointee()
    } else {
        ct
    }
}

pub(super) fn is_user_class_decl(d: Cursor<'_>) -> bool {
    matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE) && !d.is_in_system_header()
}

pub(super) fn same_pointer_type(a: Type<'_>, b: Type<'_>) -> bool {
    let (a, b) = (strip_ref(a), strip_ref(b));
    if !is_pointer_like(a) || !is_pointer_like(b) {
        return false;
    }
    match (pointee_decl(a), pointee_decl(b)) {
        (Some(x), Some(y)) => x.usr() == y.usr(),
        _ => a.spelling().replace("const ", "") == b.spelling().replace("const ", ""),
    }
}

/// Whether `lhs` denotes storage that lives no longer than the frame or
/// `this`: a tracked local, a chain of by-value members rooted at `this`, or
/// a standard container element reached from such storage.
pub(super) fn lhs_is_own_storage(lhs: Cursor<'_>, owner: Option<Cursor<'_>>, is_tracked: &dyn Fn(&str) -> bool) -> bool {
    let e = strip_implicit(lhs);
    match e.kind() {
        K::DECL_REF_EXPR => e.referenced().is_some_and(|r| {
            matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                && is_tracked(&r.usr())
                && r.storage_class() != StorageClass::STATIC
                && !matches!(r.ty().canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
        }),
        K::MEMBER_REF_EXPR => {
            if e.referenced().is_none_or(|r| r.kind() != K::FIELD_DECL) {
                return false;
            }
            let base = e.children();
            let Some(&b) = base.first() else {
                return owner.is_some();
            };
            let bs = strip_implicit(b);
            if bs.kind() == K::CXX_THIS_EXPR {
                return owner.is_some();
            }
            bs.ty().canonical().kind() != TK::POINTER && lhs_is_own_storage(bs, owner, is_tracked)
        }
        K::ARRAY_SUBSCRIPT_EXPR => e.children().first().is_some_and(|&b| {
            let bs = strip_implicit(b);
            bs.ty().canonical().kind() != TK::POINTER && lhs_is_own_storage(bs, owner, is_tracked)
        }),
        K::CALL_EXPR => {
            let Some(callee) = e.referenced() else {
                return false;
            };
            if callee.kind() != K::CXX_METHOD
                || !(callee.is_in_system_header() || decl_has_attr(owning_class(callee), "rust::container"))
            {
                return false;
            }
            call_parts(e).receiver.is_some_and(|r| lhs_is_own_storage(r, owner, is_tracked))
        }
        _ => false,
    }
}

/// Position of `cur` inside `call`.
pub(super) enum CallPos<'tu> {
    Callee,
    Receiver,
    Arg(usize, Cursor<'tu>),
    UnmatchedArg,
}

pub(super) fn call_position<'tu>(call: Cursor<'tu>, cur: Cursor<'tu>, parents: &Parents<'tu>) -> CallPos<'tu> {
    let parts = call_parts(call);
    let params = call.referenced().map(|c| c.arguments()).unwrap_or_default();
    for (i, (arg_c, param)) in parts.args.iter().zip(params).enumerate() {
        if is_ancestor_of(parents, *arg_c, cur) {
            return CallPos::Arg(i, param);
        }
    }
    if parts.receiver.is_some_and(|r| is_ancestor_of(parents, r, cur)) {
        return CallPos::Receiver;
    }
    if parts.callee_ref.is_some_and(|c| is_ancestor_of(parents, c, cur)) {
        return CallPos::Callee;
    }
    CallPos::UnmatchedArg
}

/// Whether a pointer of type `pointer_ty` passed as argument `i` of `call`
/// can be retained past the call. `Err(())` means the call returns something
/// derived from the pointer (a view or a forwarded reference), so the walk
/// continues from the call.
///
/// Standard library callees are assumed not to retain a pointer unless the
/// pointer type is one of their template arguments (containers of pointers,
/// `make_unique` forwarding to a user constructor), the pointee is a user
/// class (a user constructor or operator may receive it), the class is an
/// owning wrapper, or the call can run code outside the library
/// (`system_callee_runs_foreign_code`: an erased callable or deleter may
/// store whatever it is handed). Every other callee without a `noescape`
/// contract or a TU-local body is assumed to retain.
pub(super) fn arg_pointer_is_retained(
    call: Cursor<'_>,
    i: usize,
    param: Cursor<'_>,
    pointer_ty: Type<'_>,
    fx: &TuEffects,
    owner: Option<Cursor<'_>>,
    bounded_binds: &HashSet<CursorKey>,
    is_tracked: &dyn Fn(&str) -> bool,
) -> Result<bool, ()> {
    let Some(callee) = call.referenced() else {
        return Ok(true);
    };
    if param_retention_is_contracted(callee, param) {
        return Ok(false);
    }
    if decl_has_attr(Some(callee), "rust::rc_clone") && bounded_binds.contains(&call.key()) {
        return Ok(false);
    }
    // A handle derived during the walk (`JavaRef::obj()`) is checked here;
    // `escaping_sources` covers only declared sources.
    if type_has_attr(strip_ref(pointer_ty).canonical().pointee(), "rust::runtime_owned") {
        return Ok(false);
    }
    if let Some(flags) = fx.param_escapes.get(&callee.usr()) {
        return Ok(flags.get(i).copied().unwrap_or(true));
    }
    if crate::kernel::is_kernel_mode() {
        return Ok(crate::kernel::external_callee_retains_arg(callee));
    }
    let cls = owning_class(callee);
    // A non-owning view wrapper holds the pointer and nothing else, so
    // constructing one yields the pointer under another type and assigning
    // one stores the pointer wherever the receiver lives.
    if decl_has_attr(cls, "gsl::Pointer") || decl_has_attr(cls, "rust::raw_ptr") {
        if callee.kind() == K::CONSTRUCTOR {
            return Err(());
        }
        if callee.spelling() == "operator=" {
            return Ok(!call_parts(call).receiver.is_some_and(|r| lhs_is_own_storage(r, owner, is_tracked)));
        }
    }
    if !callee.is_in_system_header() && !decl_has_attr(cls, "rust::container") {
        return Ok(true);
    }
    if decl_has_attr(cls, "gsl::Pointer") || is_std_forwarding_fn(callee) {
        return Err(());
    }
    if is_non_owning_guard_handle(strip_ref(pointer_ty)) {
        return Ok(true);
    }
    if callee.kind() == K::CONSTRUCTOR
        && cls.is_some_and(|c| is_non_owning_guard_handle(c.ty()))
    {
        return Ok(true);
    }
    if decl_has_attr(cls, "rust::box") || decl_has_attr(cls, "rust::rc") {
        return Ok(true);
    }
    if pointee_decl(strip_ref(pointer_ty)).is_some_and(is_user_class_decl) {
        return Ok(true);
    }
    if system_callee_runs_foreign_code(callee, cls) {
        return Ok(true);
    }
    let in_class_args = cls.is_some_and(|c| {
        let ct = c.ty().canonical();
        (0..ct.num_template_arguments().max(0)).any(|k| {
            ct.template_argument_type(k as u32).is_some_and(|a| same_pointer_type(a, pointer_ty))
        })
    });
    let in_fn_args = callee
        .template_argument_types()
        .into_iter()
        .any(|a| same_pointer_type(a, pointer_ty));
    Ok(in_class_args || in_fn_args)
}

fn member_base_decl(member_ref: Cursor<'_>) -> Option<Cursor<'_>> {
    let mut cur = *member_ref.children().first()?;
    let mut saw_smart_ptr_deref = false;
    for _ in 0..8 {
        cur = strip_implicit(cur);
        match cur.kind() {
            K::DECL_REF_EXPR => {
                let base = cur.referenced()?;
                if saw_smart_ptr_deref && base.ty().canonical().kind() == TK::POINTER {
                    return None;
                }
                return Some(base);
            }
            K::UNARY_OPERATOR if matches!(cur.unary_operator_spelling().as_str(), "*" | "&") => {
                if saw_smart_ptr_deref {
                    return None;
                }
                cur = *cur.children().first()?;
            }
            K::CALL_EXPR => {
                let callee = cur.referenced()?;
                if !matches!(callee.spelling().as_str(), "operator->" | "operator*" | "get") {
                    return None;
                }
                let recv = call_parts(cur).receiver?;
                let rt = strip_ref(recv.ty());
                if !is_pointer_like(rt)
                    && !type_has_attr(rt, "rust::box")
                    && !type_has_attr(rt, "rust::rc")
                    && !type_has_attr(rt, "rust::weak")
                {
                    return None;
                }
                saw_smart_ptr_deref = true;
                cur = recv;
            }
            _ => return None,
        }
    }
    None
}

/// Whether `call` is a local scoped `rust::lock_guard` / `rust::lock_release`
/// variable constructor whose 0th pointer argument directly names an own
/// `rust::lock` field, a stable-handle `rust::lock` field, or a stack-local
/// `rust::lock` value, and whose guard local is never referenced after
/// initialization (so it cannot be returned or moved out).
fn is_local_scoped_lock_guard_arg<'tu>(
    fn_cursor: Cursor<'tu>,
    call: Cursor<'tu>,
    i: usize,
    owner: Option<Cursor<'tu>>,
    parents: &Parents<'tu>,
) -> bool {
    if i != 0 {
        return false;
    }
    let Some(callee) = call.referenced() else {
        return false;
    };
    if callee.kind() != K::CONSTRUCTOR {
        return false;
    }
    let cls = owning_class(callee);
    if !(decl_has_attr(cls, "rust::lock_guard") || decl_has_attr(cls, "rust::lock_release")) {
        return false;
    }
    let Some(var_decl) = strip_up(parents, call).filter(|p| {
        p.kind() == K::VAR_DECL && p.storage_class() != StorageClass::STATIC && !p.is_thread_local()
    }) else {
        return false;
    };
    if var_is_referenced_outside_init(fn_cursor, var_decl) {
        return false;
    }
    let Some(&arg0) = call_parts(call).args.first() else {
        return false;
    };
    let mut a = strip_implicit(arg0);
    if a.kind() == K::UNARY_OPERATOR && a.unary_operator_spelling() == "&" {
        let ch = a.children();
        if ch.len() != 1 {
            return false;
        }
        a = strip_implicit(ch[0]);
    }
    match a.kind() {
        K::MEMBER_REF_EXPR => {
            if !a
                .referenced()
                .is_some_and(|f| f.kind() == K::FIELD_DECL && type_has_attr(f.ty(), "rust::lock"))
            {
                return false;
            }
            if own_field_ref(a, owner).is_some() || a.children().is_empty() {
                return true;
            }
            member_base_decl(a).is_some_and(|base| {
                !base.is_thread_local()
                    && !var_is_reassigned(base)
                    && (base.kind() == K::PARM_DECL
                        || (base.kind() == K::VAR_DECL
                            && base.storage_class() != StorageClass::STATIC
                            && !is_non_owning_type(base.ty())))
            })
        }
        K::DECL_REF_EXPR => a.referenced().is_some_and(|r| {
            r.kind() == K::VAR_DECL
                && r.storage_class() != StorageClass::STATIC
                && !r.is_thread_local()
                && !matches!(
                    r.ty().canonical().kind(),
                    TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                )
                && type_has_attr(r.ty(), "rust::lock")
        }),
        _ => false,
    }
}

/// Whether `init`, a direct child of constructor `ctor`, initializes a field
/// of `owner` (libclang emits the field's `MEMBER_REF` right before it).
pub(super) fn is_own_member_initializer(ctor: Cursor<'_>, init: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
    let ch = ctor.children();
    ch.iter()
        .position(|c| c.key() == init.key())
        .and_then(|idx| idx.checked_sub(1))
        .and_then(|prev_idx| ch.get(prev_idx))
        .filter(|prev| prev.kind() == K::MEMBER_REF)
        .and_then(|prev| prev.referenced())
        .is_some_and(|f| {
            f.kind() == K::FIELD_DECL && owning_class(f).map(|c| c.usr()) == owner.map(|o| o.usr())
        })
}

/// Whether `call` constructs or feeds a `rust::drop_cancels` / `rust::weak`
/// holder that is a field of `this`, as a constructor member initializer or a
/// method call on the field. Such a holder releases what it retains no later
/// than `this` is destroyed.
pub(super) fn this_held_by_own_cancelling_field<'tu>(
    call: Cursor<'tu>,
    parents: &Parents<'tu>,
    owner: Option<Cursor<'tu>>,
) -> bool {
    let Some(callee) = call.referenced() else {
        return false;
    };
    let cls = owning_class(callee);
    if !(decl_has_attr(cls, "rust::drop_cancels") || decl_has_attr(cls, "rust::weak")) {
        return false;
    }
    if callee.kind() == K::CONSTRUCTOR {
        return enclosing_ctor_initializer(parents, call)
            .is_some_and(|(ctor_c, top_init)| is_own_member_initializer(ctor_c, top_init, owner));
    }
    let ch = call_filtered_children(call);
    let Some(&first) = ch.first() else {
        return false;
    };
    let m = strip_implicit(first);
    if m.kind() != K::MEMBER_REF_EXPR {
        return false;
    }
    m.children().first().is_some_and(|&recv| own_field_ref(recv, owner).is_some())
}

/// Sources whose address can be retained past the evaluation of `expr`:
/// `"__this__"` or the USR of a tracked local or parameter.
///
/// The walk starts at each `this`, implicit member access, and tracked
/// `DECL_REF_EXPR` under `expr`, and follows the value upward (never above
/// `expr`) through casts, address-of, dereference, member access, subscripts,
/// and calls that return views, until a consumer either keeps it or drops
/// it. Keeping it means: an argument position whose callee may retain a
/// pointer (`arg_pointer_is_retained`), assignment into storage not owned by
/// the frame or `this`, a static local, an aggregate initializer, a lambda
/// capture, or any consumer this walk does not understand.
///
/// Only pointer values are retention candidates. Binding an object to a
/// reference parameter of an external callee is treated as a call-scoped
/// borrow; for TU-local callees the parameter's own escape flag decides.
pub fn escaping_sources<'tu>(
    fn_cursor: Cursor<'tu>,
    expr: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    parents: &Parents<'tu>,
    fx: &TuEffects,
    bounded_binds: &HashSet<CursorKey>,
    is_tracked: &dyn Fn(&str) -> bool,
) -> HashSet<String> {
    let mut out = HashSet::new();
    let owner_def = owner.map(|o| o.definition().unwrap_or(o));
    let this_is_source = owner.is_some() && !is_singleton_class(owner_def);
    let refcounted = decl_has_attr(owner_def, "rust::rc");
    for n in expr.walk() {
        if n.kind() == K::LAMBDA_EXPR {
            let report = without_notes(|| callback_value_is_handed(fn_cursor, parents, n, owner, fx));
            if report.requirement.as_ref().is_some_and(|r| !r.call_bounded) {
                for ch in n.children() {
                    if ch.kind() == K::VARIABLE_REF {
                        if let Some(r) = ch.referenced() {
                            if matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                                && r.storage_class() != StorageClass::STATIC
                            {
                                let u = r.usr();
                                let t = strip_ref(r.ty());
                                if is_tracked(&u)
                                    && (lambda_captures_decl_by_ref(n, r)
                                        || (is_pointer_like(t)
                                            && !type_has_attr(t.pointee(), "rust::runtime_owned")
                                            && !pointee_lifetime_is_contracted(t, owner_def)))
                                {
                                    out.insert(u);
                                }
                            }
                        }
                    }
                }
                if let Some(lam_body) = n.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) {
                    for sub in lam_body.walk() {
                        match sub.kind() {
                            K::CXX_THIS_EXPR if this_is_source => {
                                out.insert("__this__".to_string());
                            }
                            K::MEMBER_REF_EXPR if this_is_source && sub.children().is_empty() => {
                                if sub.referenced().is_some_and(|r| {
                                    r.kind() == K::FIELD_DECL
                                        || (matches!(r.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION)
                                            && !r.is_static_method())
                                }) {
                                    out.insert("__this__".to_string());
                                }
                            }
                            K::DECL_REF_EXPR => {
                                let Some(r) = sub.referenced() else { continue };
                                if !matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                                    || r.storage_class() == StorageClass::STATIC
                                {
                                    continue;
                                }
                                let u = r.usr();
                                let t = strip_ref(r.ty());
                                if is_tracked(&u)
                                    && (lambda_captures_decl_by_ref(n, r)
                                        || (is_pointer_like(t)
                                            && !type_has_attr(t.pointee(), "rust::runtime_owned")
                                            && !pointee_lifetime_is_contracted(t, owner_def)))
                                {
                                    out.insert(u);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            continue;
        }
        let mut src_owns_local_storage = false;
        let (src, flow, ty) = match n.kind() {
            K::CXX_THIS_EXPR if this_is_source => ("__this__".to_string(), Flow::Pointer, n.ty()),
            K::MEMBER_REF_EXPR if this_is_source && n.children().is_empty() => {
                let Some(r) = n.referenced() else { continue };
                match r.kind() {
                    K::FIELD_DECL => ("__this__".to_string(), Flow::Place, r.ty()),
                    K::CXX_METHOD | K::CONVERSION_FUNCTION if !r.is_static_method() => {
                        ("__this__".to_string(), Flow::Receiver, n.ty())
                    }
                    _ => continue,
                }
            }
            K::DECL_REF_EXPR => {
                let Some(r) = n.referenced() else { continue };
                if !matches!(r.kind(), K::VAR_DECL | K::PARM_DECL) {
                    continue;
                }
                let u = r.usr();
                if !is_tracked(&u) || r.storage_class() == StorageClass::STATIC {
                    continue;
                }
                let t = strip_ref(r.ty());
                if is_pointer_like(t) || is_non_owning_guard_handle(t) {
                    if (crate::kernel::is_kernel_mode() && !is_func_kind(expr.kind()))
                        || (is_pointer_like(t)
                            && (type_has_attr(t.pointee(), "rust::runtime_owned")
                                || pointee_lifetime_is_contracted(t, owner_def)))
                    {
                        continue;
                    }
                    (u, Flow::Pointer, t)
                } else if type_has_attr(t, "rust::weak") {
                    continue;
                } else {
                    src_owns_local_storage = r.kind() == K::VAR_DECL;
                    (u, Flow::Place, t)
                }
            }
            _ => continue,
        };
        if out.contains(&src) {
            continue;
        }
        let ctx = EscapeCtx {
            fn_cursor,
            root: expr,
            owner,
            refcounted,
            src_owns_local_storage,
            parents,
            fx,
            bounded_binds,
            is_tracked,
        };
        if ctx.flow_is_retained(n, flow, ty, &src) {
            out.insert(src);
        }
    }
    out
}

pub(super) struct EscapeCtx<'a, 'tu> {
    fn_cursor: Cursor<'tu>,
    root: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    refcounted: bool,
    src_owns_local_storage: bool,
    parents: &'a Parents<'tu>,
    fx: &'a TuEffects,
    bounded_binds: &'a HashSet<CursorKey>,
    is_tracked: &'a dyn Fn(&str) -> bool,
}

impl<'tu> EscapeCtx<'_, 'tu> {
    fn flow_is_retained(&self, leaf: Cursor<'tu>, mut flow: Flow, mut ty: Type<'tu>, src: &str) -> bool {
        let parents = self.parents;
        let mut cur = leaf;
        loop {
            if cur.key() == self.root.key() {
                return self.src_owns_local_storage
                    && flow == Flow::Pointer
                    && strip_up(parents, cur).is_some_and(|p| p.kind() == K::RETURN_STMT);
            }
            let Some(up) = parent_of(parents, cur) else {
                return false;
            };
            match up.kind() {
                k if is_cast_kind(k) || k == K::CXX_DYNAMIC_CAST_EXPR => {
                    match flow {
                        Flow::Receiver => return true,
                        // Reading a pointer stored inside the source yields a
                        // pointer to something else.
                        Flow::Place if is_pointer_like(ty) => return false,
                        // Array-to-pointer decay.
                        Flow::Place if is_pointer_like(up.ty()) => flow = Flow::Pointer,
                        _ => {}
                    }
                    ty = up.ty();
                }
                K::UNARY_OPERATOR => match up.unary_operator_spelling().as_str() {
                    "&" => {
                        flow = Flow::Pointer;
                        ty = up.ty();
                    }
                    "*" => {
                        flow = Flow::Place;
                        ty = up.ty();
                    }
                    _ => return false,
                },
                K::BINARY_OPERATOR => {
                    let op = up.binary_operator_spelling();
                    let ch = up.children();
                    let is_lhs = ch.first().is_some_and(|&l| is_ancestor_of(parents, l, cur));
                    if op == "=" {
                        if is_lhs || flow != Flow::Pointer {
                            return false;
                        }
                        return !ch.first().is_some_and(|&l| lhs_is_own_storage(l, self.owner, self.is_tracked));
                    }
                    if flow == Flow::Pointer && is_pointer_like(up.ty()) && matches!(op.as_str(), "+" | "-") {
                        ty = up.ty();
                    } else {
                        return false;
                    }
                }
                K::COMPOUND_ASSIGN_OPERATOR => return false,
                K::CONDITIONAL_OPERATOR => {
                    if up.children().first().is_some_and(|&c| is_ancestor_of(parents, c, cur)) {
                        return false;
                    }
                    ty = up.ty();
                }
                K::MEMBER_REF_EXPR => {
                    let Some(r) = up.referenced() else {
                        return true;
                    };
                    match r.kind() {
                        K::FIELD_DECL => {
                            flow = Flow::Place;
                            ty = r.ty();
                        }
                        K::CXX_METHOD | K::CONVERSION_FUNCTION => flow = Flow::Receiver,
                        _ => return true,
                    }
                }
                K::ARRAY_SUBSCRIPT_EXPR => {
                    if !up.children().first().is_some_and(|&b| is_ancestor_of(parents, b, cur)) {
                        return false;
                    }
                    flow = Flow::Place;
                    ty = up.ty();
                }
                K::CALL_EXPR => {
                    let callee = up.referenced();
                    match call_position(up, cur, parents) {
                        CallPos::Callee | CallPos::Receiver => {
                            if callee.is_some_and(|c| {
                                c.spelling() == "release"
                                    && decl_has_attr_matching(
                                        owning_class(c),
                                        crate::attrs::ContractAttr::is_owning_wrapper,
                                    )
                            }) {
                                return false;
                            }
                            let ret = callee
                                .map(|c| c.result_type())
                                .filter(|t| t.kind() != TK::INVALID)
                                .unwrap_or_else(|| up.ty());
                            if type_has_attr(ret, "rust::weak") || !is_non_owning_type(ret) {
                                return false;
                            }
                            flow = if is_pointer_like(ret) { Flow::Pointer } else { Flow::Place };
                            ty = up.ty();
                        }
                        CallPos::UnmatchedArg => {
                            if crate::kernel::is_kernel_mode() {
                                let retains = callee
                                    .is_some_and(crate::kernel::external_callee_retains_arg);
                                if retains
                                    && self.src_owns_local_storage
                                    && crate::kernel::body_unlinks_local(self.fn_cursor, up, src)
                                {
                                    return false;
                                }
                                return retains;
                            }
                            return flow != Flow::Place;
                        }
                        CallPos::Arg(i, param) => {
                            if flow == Flow::Receiver {
                                return true;
                            }
                            if flow == Flow::Place {
                                let pk = param.ty().canonical().kind();
                                if !matches!(pk, TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                                    return false;
                                }
                                if i == 0
                                    && callee.is_some_and(|c| {
                                        c.kind() == K::CONSTRUCTOR
                                            && owning_class(c)
                                                .is_some_and(|cls| is_non_owning_guard_handle(cls.ty()))
                                    })
                                    && !strip_up(parents, up).is_some_and(|p| {
                                        p.kind() == K::VAR_DECL
                                            && p.storage_class() != StorageClass::STATIC
                                            && !p.is_thread_local()
                                    })
                                {
                                    return true;
                                }
                                return callee
                                    .and_then(|c| self.fx.param_escapes.get(&c.usr()))
                                    .is_some_and(|flags| flags.get(i).copied().unwrap_or(true));
                            }
                            if is_local_scoped_lock_guard_arg(
                                self.fn_cursor,
                                up,
                                i,
                                self.owner,
                                parents,
                            ) {
                                return false;
                            }
                            if src == "__this__"
                                && ((self.refcounted && call_retains_refcounted_this(callee))
                                    || this_held_by_own_cancelling_field(up, parents, self.owner))
                            {
                                return false;
                            }
                            match arg_pointer_is_retained(
                                up,
                                i,
                                param,
                                ty,
                                self.fx,
                                self.owner,
                                self.bounded_binds,
                                self.is_tracked,
                            ) {
                                Ok(retained) => {
                                    if retained
                                        && crate::kernel::is_kernel_mode()
                                        && self.src_owns_local_storage
                                        && crate::kernel::body_unlinks_local(self.fn_cursor, up, src)
                                    {
                                        return false;
                                    }
                                    return retained;
                                }
                                Err(()) => {
                                    flow = Flow::Pointer;
                                    ty = up.ty();
                                }
                            }
                        }
                    }
                }
                // An element of a braced list is still the same pointer or
                // view, now inside a temporary aggregate; what receives the
                // aggregate decides.
                K::INIT_LIST_EXPR => {
                    if flow == Flow::Receiver {
                        return true;
                    }
                    ty = up.ty();
                }
                K::VAR_DECL => return up.storage_class() == StorageClass::STATIC && flow == Flow::Pointer,
                // A member initializer of a field of `this` is own storage.
                K::CONSTRUCTOR => {
                    return match flow {
                        Flow::Place => false,
                        Flow::Pointer => !is_own_member_initializer(up, cur, self.owner),
                        Flow::Receiver => true,
                    };
                }
                K::RETURN_STMT => return self.src_owns_local_storage && flow == Flow::Pointer,
                K::CXX_DELETE_EXPR
                | K::DECL_STMT
                | K::COMPOUND_STMT
                | K::IF_STMT
                | K::WHILE_STMT
                | K::DO_STMT
                | K::FOR_STMT
                | K::SWITCH_STMT
                | K::CASE_STMT
                | K::CXX_FOR_RANGE_STMT => return false,
                _ => return flow != Flow::Place,
            }
            cur = up;
        }
    }
}

