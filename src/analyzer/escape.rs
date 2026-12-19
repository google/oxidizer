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

fn is_guard_or_owning_guard_container(
    t: Type<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
) -> bool {
    without_notes(|| is_guard_or_owning_guard_container_inner(t, depth, seen))
}

fn is_guard_or_owning_guard_container_inner(
    t: Type<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
) -> bool {
    if depth > 16 {
        return true;
    }
    let ct = strip_ref(t).canonical();
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return is_guard_or_owning_guard_container_inner(ct.array_element_type(), depth + 1, seen);
    }
    if is_non_owning_guard_handle(ct) {
        return true;
    }
    if ct.kind() != TK::RECORD {
        return false;
    }
    let decl = type_decl(ct).map(|d| d.definition().unwrap_or(d));
    if let Some(d) = decl {
        let usr = d.usr();
        if !usr.is_empty() && !seen.insert(usr) {
            return false;
        }
    }
    if type_has_attr(ct, "rust::owns_args")
        || type_has_attr(ct, "rust::box")
        || type_has_attr(ct, "rust::rc")
        || type_has_attr(ct, "rust::container")
        || decl.is_some_and(|d| d.is_in_system_header() || crate::abseil::is_trusted_library_decl(d))
    {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|a| is_guard_or_owning_guard_container_inner(a, depth + 1, seen))
        }) {
            return true;
        }
        if decl.is_some_and(|d| d.is_in_system_header() || crate::abseil::is_trusted_library_decl(d))
        {
            return false;
        }
    }
    ct.fields()
        .into_iter()
        .any(|f| is_guard_or_owning_guard_container_inner(f.ty(), depth + 1, seen))
        || ct
            .base_classes()
            .into_iter()
            .any(|b| is_guard_or_owning_guard_container_inner(b.ty(), depth + 1, seen))
}

pub fn is_std_reference_wrapper(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    ct.kind() == TK::RECORD
        && type_decl(ct).is_some_and(|d| {
            qualified_namespaces(d) == ["std"] && d.spelling() == "reference_wrapper"
        })
}

/// Whether constructing a value of type `t` (via constructor, free factory, or
/// aggregate init) captures a reference or non-owning view inside a value that
/// should be tracked as `Flow::Pointer`, excluding direct `gsl::Pointer` views
/// and iterators that already have separate call-scoped borrow handling.
fn is_borrowing_value_result(t: Type<'_>) -> bool {
    without_notes(|| {
        let sr = strip_ref(t);
        if type_has_attr(sr, "rust::weak") {
            return false;
        }
        is_ref_or_guard_record(t)
            || is_std_any(t)
            || is_std_reference_wrapper(t)
            || (is_non_owning_type(t)
                && !is_pointer_like(t)
                && !type_decl(sr.canonical()).is_some_and(is_non_owning_view_decl))
    })
}
/// Whether `callee` is a mutating container, assignment, or swap method that
/// may retain an argument into the receiver (excluding invocations, pure
/// lookup/erasure methods, and ordinary methods of user classes).
fn is_fn_mut_storage_op(callee: Cursor<'_>) -> bool {
    if callee.kind() != K::CXX_METHOD || callee.is_const_method() {
        return false;
    }
    let name = callee.spelling();
    if matches!(name.as_str(), "operator=" | "swap") {
        return true;
    }
    let cls_is_container_or_callable = owning_class(callee).is_some_and(|cls| {
        without_notes(|| {
            cls.is_in_system_header()
                || crate::abseil::is_trusted_library_decl(cls)
                || type_has_own_attr(cls.ty(), "rust::fn_mut")
                || is_std_any(cls.ty())
                || type_has_own_attr(cls.ty(), "rust::owns_args")
                || type_has_own_attr(cls.ty(), "rust::container")
                || type_has_own_attr(cls.ty(), "rust::box")
                || type_has_own_attr(cls.ty(), "rust::rc")
        })
    });
    cls_is_container_or_callable
        && !matches!(
            name.as_str(),
            "operator()"
                | "Run"
                | "find"
                | "erase"
                | "count"
                | "contains"
                | "lower_bound"
                | "upper_bound"
                | "equal_range"
                | "at"
                | "operator[]"
        )
}

/// Whether `decl` (of a borrowing-value type) may actually hold a borrow of a
/// frame object: parameters, reference/guard records, locals whose initializer
/// references frame values, or locals mutated via assignment, non-const
/// reference/pointer passing, or a non-const method taking arguments.
fn borrowing_var_may_borrow_frame(
    fn_cursor: Cursor<'_>,
    parents: &Parents<'_>,
    decl: Cursor<'_>,
    t: Type<'_>,
) -> bool {
    if decl.kind() == K::PARM_DECL
        || is_ref_or_guard_record(t)
        || decl_init_may_borrow_frame(decl)
    {
        return true;
    }
    let usr = decl.usr();
    if usr.is_empty() {
        return true;
    }
    fn_cursor.walk().into_iter().any(|n| {
        if n.kind() != K::DECL_REF_EXPR || n.referenced().is_none_or(|r| r.usr() != usr) {
            return false;
        }
        if direct_node_mutation(n, parents).0 || passed_to_nonconst_param(n, parents) {
            return true;
        }
        let Some(up) = strip_up(parents, n) else {
            return false;
        };
        match up.kind() {
            K::MEMBER_REF_EXPR => match up.referenced().map(|r| r.kind()) {
                Some(K::FIELD_DECL) => member_ref_mutates(up, parents),
                Some(K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE) => {
                    up.referenced().is_some_and(|m| {
                        !m.is_const_method()
                            && (m.result_type().canonical().kind() != TK::VOID
                                || strip_up(parents, up).is_none_or(|call| {
                                    call.kind() != K::CALL_EXPR || !call_args(call).is_empty()
                                }))
                    })
                }
                _ => false,
            },
            K::CALL_EXPR => up.referenced().is_some_and(|m| {
                m.kind() == K::CXX_METHOD
                    && !m.is_const_method()
                    && (m.result_type().canonical().kind() != TK::VOID || !call_args(up).is_empty())
            }),
            _ => false,
        }
    })
}

/// Whether `decl` is a local `VAR_DECL` whose initializer references any local
/// variable, parameter, or `this` (so it could have captured a frame borrow).
fn decl_init_may_borrow_frame(decl: Cursor<'_>) -> bool {
    decl.children()
        .into_iter()
        .filter(|c| {
            !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                && !c.kind().is_attribute()
        })
        .any(|init| {
            init.walk().into_iter().any(|n| match n.kind() {
                K::CXX_THIS_EXPR => true,
                K::MEMBER_REF_EXPR if n.children().is_empty() => true,
                K::DECL_REF_EXPR => n.referenced().is_some_and(|r| {
                    matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                        && r.storage_class() != StorageClass::STATIC
                }),
                _ => false,
            })
        })
}

/// Whether `decl` is a local `VAR_DECL` holding an unverified `rust::fn_mut`
/// whose initializer may have captured a frame borrow (e.g. a non-lambda
/// functor holding a local reference) rather than being tracked by `callbacks.rs`.
fn is_unverified_local_fn_mut_var(decl: Cursor<'_>) -> bool {
    decl.kind() == K::VAR_DECL
        && decl.storage_class() != StorageClass::STATIC
        && type_contains_fn_mut(decl.ty())
        && !is_verified_callback_decl(decl)
        && decl_init_may_borrow_frame(decl)
}

/// Whether `decl` is a top-level `rust::fn_mut` parameter or local whose value
/// is already tracked by `callbacks.rs` (lambda, bind call, contract-declared
/// return, parameter copy, or empty default-init).
fn is_verified_callback_decl(decl: Cursor<'_>) -> bool {
    if !type_has_attr(strip_ref(decl.ty()), "rust::fn_mut") {
        return false;
    }
    if decl.kind() == K::PARM_DECL {
        return true;
    }
    if decl.kind() != K::VAR_DECL {
        return false;
    }
    let Some(init) = decl
        .children()
        .into_iter()
        .filter(|c| {
            !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                && !c.kind().is_attribute()
        })
        .last()
    else {
        return false;
    };
    let mut cur = strip_implicit(init);
    for _ in 0..4 {
        if cur.kind() == K::LAMBDA_EXPR || is_bind_call(cur) {
            return true;
        }
        if cur.kind() == K::DECL_REF_EXPR
            && cur.referenced().is_some_and(|r| r.kind() == K::PARM_DECL)
        {
            return true;
        }
        if cur.kind() == K::CALL_EXPR {
            if let Some(callee) = cur.referenced() {
                if returns_contract(callee).is_ok_and(|o| o.is_some()) {
                    return true;
                }
                if callee.kind() == K::CONSTRUCTOR || is_std_forwarding_fn(callee) {
                    let args = call_args(cur);
                    if args.len() == 1 {
                        cur = strip_implicit(args[0]);
                        continue;
                    }
                    if args.is_empty() && decl_has_attr(owning_class(callee), "rust::fn_mut") {
                        return true;
                    }
                }
            }
        }
        break;
    }
    false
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
    matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE)
        && !d.is_in_system_header()
        && !crate::abseil::is_trusted_library_decl(d)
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
            let cls = owning_class(callee);
            if callee.kind() != K::CXX_METHOD
                || !(callee.is_in_system_header()
                    || crate::abseil::is_trusted_library_decl(callee)
                    || decl_has_attr(cls, "rust::container")
                    || decl_has_attr(cls, "rust::owns_args"))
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
fn enclosing_scope<'tu>(parents: &Parents<'tu>, mut cur: Cursor<'tu>) -> Option<Cursor<'tu>> {
    while let Some(p) = parent_of(parents, cur) {
        if matches!(
            p.kind(),
            K::COMPOUND_STMT
                | K::IF_STMT
                | K::SWITCH_STMT
                | K::WHILE_STMT
                | K::DO_STMT
                | K::FOR_STMT
                | K::CXX_FOR_RANGE_STMT
        ) {
            return Some(p);
        }
        cur = p;
    }
    None
}

pub fn view_type_is_const_only(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    if ct.kind() != TK::RECORD {
        return false;
    }
    if let Some(d) = type_decl(ct) {
        let name = d.spelling();
        let trusted_sv_ns = matches!(
            qualified_namespaces(d).last().map(String::as_str),
            Some("std" | "absl" | "base" | "blink")
        );
        if matches!(
            name.as_str(),
            "basic_string_view" | "string_view" | "cstring_view" | "StringPiece"
        ) && (is_std_or_abseil_header(d) || !crate::chrome::builtin_decl_contracts(d).is_empty())
            && trusted_sv_ns
        {
            return true;
        }
        if is_std_or_abseil_header(d) && is_non_owning_view_decl(d) {
            if let Some(deref) = ct
                .methods()
                .into_iter()
                .find(|m| m.spelling() == "operator*" && m.arguments().is_empty())
            {
                let res = deref.result_type();
                if res.kind() != TK::INVALID {
                    return pointee_chain_is_const(strip_ref(res));
                }
            }
        }
    }
    let n = ct.num_template_arguments();
    let mut saw_type_arg = false;
    for i in 0..n.max(0) {
        if let Some(arg) = ct.template_argument_type(i as u32) {
            saw_type_arg = true;
            if !is_const_type(arg) {
                return false;
            }
        }
    }
    let mut saw_ptr_or_ref_field = false;
    let mut check_fields = |rec: Type<'_>| -> bool {
        for f in rec.fields() {
            let fc = f.ty().canonical();
            if matches!(fc.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                saw_ptr_or_ref_field = true;
                if !is_const_type(fc.pointee()) {
                    return false;
                }
            }
        }
        true
    };
    if !check_fields(ct) {
        return false;
    }
    for b in ct.base_classes() {
        if !check_fields(b.ty().canonical()) {
            return false;
        }
    }
    saw_type_arg || saw_ptr_or_ref_field
}

fn local_view_assign_is_safe<'tu>(
    ctx: &EscapeCtx<'_, 'tu>,
    call: Cursor<'tu>,
    src_var: Cursor<'tu>,
) -> bool {
    if !ctx.allow_local_view_assign {
        return false;
    }
    let result_discarded = strip_up(ctx.parents, call).is_some_and(|p| match p.kind() {
        K::COMPOUND_STMT
        | K::CASE_STMT
        | K::DEFAULT_STMT
        | K::LABEL_STMT
        | K::CXX_FOR_RANGE_STMT => true,
        K::IF_STMT | K::WHILE_STMT | K::SWITCH_STMT => {
            !p.children().first().is_some_and(|&cond| is_ancestor_of(ctx.parents, cond, call))
        }
        K::DO_STMT => {
            !p.children().last().is_some_and(|&cond| is_ancestor_of(ctx.parents, cond, call))
        }
        K::FOR_STMT => true,
        _ => false,
    });
    if !result_discarded {
        return false;
    }
    let Some(lhs_expr) = call_parts(call).receiver else {
        return false;
    };
    let lhs_e = strip_implicit(lhs_expr);
    if lhs_e.kind() != K::DECL_REF_EXPR {
        return false;
    }
    let Some(lhs_var) = lhs_e.referenced() else {
        return false;
    };
    if lhs_var.kind() != K::VAR_DECL
        || !(ctx.is_tracked)(&lhs_var.usr())
        || lhs_var.storage_class() == StorageClass::STATIC
        || matches!(
            lhs_var.ty().canonical().kind(),
            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
        )
        || !(type_has_attr(lhs_var.ty(), "gsl::Pointer")
            || type_has_attr(lhs_var.ty(), "rust::raw_ptr"))
    {
        return false;
    }
    let src_usr = src_var.usr();
    let lhs_usr = lhs_var.usr();
    if src_usr.is_empty() || lhs_usr.is_empty() || src_usr == lhs_usr {
        return false;
    }
    let (Some(src_scope), Some(lhs_scope)) = (
        enclosing_scope(ctx.parents, src_var),
        enclosing_scope(ctx.parents, lhs_var),
    ) else {
        return false;
    };
    if !is_ancestor_of(ctx.parents, src_scope, lhs_scope)
        || src_var.extent().start_offset >= lhs_var.extent().start_offset
    {
        return false;
    }
    let mut outermost_loop: Option<Cursor<'tu>> = None;
    let mut cur = call;
    while let Some(p) = parent_of(ctx.parents, cur) {
        if matches!(
            p.kind(),
            K::FOR_STMT | K::WHILE_STMT | K::DO_STMT | K::CXX_FOR_RANGE_STMT
        ) {
            outermost_loop = Some(p);
        }
        cur = p;
    }
    let has_goto = ctx
        .fn_cursor
        .walk()
        .into_iter()
        .any(|n| matches!(n.kind(), K::GOTO_STMT | K::INDIRECT_GOTO_STMT));
    let earliest_reexec = if has_goto {
        0
    } else if let Some(lp) = outermost_loop {
        lp.extent().start_offset
    } else {
        call.extent().end_offset
    };
    let mut_view = !view_type_is_const_only(lhs_var.ty());
    let src_ty = strip_ref(src_var.ty());
    let src_has_indirection = is_pointer_like(src_ty)
        || type_has_attr(src_ty, "rust::box")
        || type_has_attr(src_ty, "rust::rc");
    let src_def_end = src_var.extent().end_offset;
    for n in ctx.fn_cursor.walk() {
        if n.kind() == K::LAMBDA_EXPR && !is_ancestor_of(ctx.parents, call, n) {
            let mut captures_src_mutably = false;
            for ch in n.children() {
                if ch.kind() == K::VARIABLE_REF
                    && ch.referenced().is_some_and(|r| r.usr() == src_usr)
                    && (lambda_captures_decl_by_ref(n, src_var) || mut_view || src_has_indirection)
                {
                    captures_src_mutably = true;
                } else if ch.kind() == K::VAR_DECL {
                    let cap_is_ref_or_ptr = matches!(
                        ch.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER
                    ) || is_non_owning_type(ch.ty());
                    if (cap_is_ref_or_ptr || mut_view || src_has_indirection)
                        && ch.walk().into_iter().any(|sub| {
                            sub.kind() == K::DECL_REF_EXPR
                                && sub.referenced().is_some_and(|r| r.usr() == src_usr)
                        })
                    {
                        captures_src_mutably = true;
                    }
                }
            }
            if !captures_src_mutably {
                if let Some(lam_body) =
                    n.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT)
                {
                    if lam_body.walk().into_iter().any(|sub| {
                        sub.kind() == K::DECL_REF_EXPR
                            && sub.referenced().is_some_and(|r| r.usr() == src_usr)
                            && (lambda_captures_decl_by_ref(n, src_var)
                                || mut_view
                                || src_has_indirection)
                    }) {
                        captures_src_mutably = true;
                    }
                }
            }
            if !captures_src_mutably && !n.children().iter().any(|c| c.kind() == K::VAR_DECL) {
                let src_name = src_var.spelling();
                if !src_name.is_empty() {
                    if let Some(entries) = lambda_introducer(n) {
                        captures_src_mutably = entries.iter().any(|e| match e {
                            IntroducerEntry::Named { by_ref, init_tokens, .. }
                                if !init_tokens.is_empty() =>
                            {
                                let mentions_src = init_tokens.iter().any(|t| t == &src_name);
                                mentions_src
                                    && (*by_ref
                                        || mut_view
                                        || src_has_indirection
                                        || init_tokens.iter().any(|t| t == "&"))
                            }
                            _ => false,
                        });
                    }
                }
            }
            if captures_src_mutably {
                return false;
            }
            continue;
        }
        if n.kind() != K::DECL_REF_EXPR || n.referenced().is_none_or(|r| r.usr() != src_usr) {
            continue;
        }
        let off = n.extent().start_offset;
        if off <= src_def_end {
            continue;
        }
        let is_call_arg = is_ancestor_of(ctx.parents, call, n);
        if !is_call_arg {
            if let Some(up) = strip_up(ctx.parents, n) {
                if up.kind() == K::VAR_DECL
                    && matches!(
                        up.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    )
                    && (src_has_indirection || !is_const_type(up.ty().canonical().pointee()))
                {
                    return false;
                }
                if up.kind() == K::UNARY_OPERATOR
                    && up.unary_operator_spelling() == "&"
                    && (src_has_indirection || !pointee_chain_is_const(up.ty().canonical().pointee()))
                {
                    return false;
                }
                if init_list_binds_ref_field(up, n, ctx.parents, !src_has_indirection) {
                    return false;
                }
                let call_node = match up.kind() {
                    K::CALL_EXPR => Some(up),
                    K::MEMBER_REF_EXPR => {
                        strip_up(ctx.parents, up).filter(|p| p.kind() == K::CALL_EXPR)
                    }
                    _ => None,
                };
                if let Some(cn) = call_node {
                    let is_ctor = cn.referenced().is_some_and(|c| c.kind() == K::CONSTRUCTOR);
                    if (is_ctor || is_non_owning_type(cn.ty()))
                        && (passed_to_nonconst_param(n, ctx.parents)
                            || (src_has_indirection && is_non_owning_type(cn.ty())))
                    {
                        return false;
                    }
                    let rt = cn.ty().canonical();
                    let yields_mut_handle = (matches!(
                        rt.kind(),
                        TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    ) && !pointee_chain_is_const(rt.pointee()))
                        || (cn
                            .referenced()
                            .is_some_and(|m| m.kind() == K::CXX_METHOD && !m.is_const_method())
                            && is_non_owning_type(rt)
                            && !view_type_is_const_only(rt));
                    if yields_mut_handle {
                        if let Some(cp) = strip_up(ctx.parents, cn) {
                            let stored = match cp.kind() {
                                K::VAR_DECL => {
                                    is_pointer_like(cp.ty()) || is_non_owning_type(cp.ty())
                                }
                                K::INIT_LIST_EXPR
                                | K::CXX_PAREN_LIST_INIT_EXPR
                                | K::BINARY_OPERATOR
                                | K::CALL_EXPR => true,
                                _ => false,
                            };
                            if stored {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        if off >= earliest_reexec && !is_call_arg {
            if mut_view {
                return false;
            }
            if direct_node_mutation(n, ctx.parents).0
                || passed_to_nonconst_param(n, ctx.parents)
                || member_or_deref_mutates(n, ctx.parents)
            {
                return false;
            }
            if let Some(up) = strip_up(ctx.parents, n) {
                let check_accessor_call = |cn: Cursor<'tu>| -> bool {
                    let rt = cn.ty().canonical();
                    matches!(rt.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                        && !pointee_chain_is_const(rt.pointee())
                        && subobject_lvalue_mutates(cn, ctx.parents, 0)
                };
                match up.kind() {
                    K::MEMBER_REF_EXPR => {
                        if up.referenced().is_some_and(|m| {
                            matches!(
                                m.kind(),
                                K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
                            ) && !m.is_const_method()
                        }) {
                            return false;
                        }
                        if let Some(cn) =
                            strip_up(ctx.parents, up).filter(|p| p.kind() == K::CALL_EXPR)
                        {
                            if check_accessor_call(cn) {
                                return false;
                            }
                        }
                    }
                    K::CALL_EXPR => {
                        if up.referenced().is_some_and(|m| {
                            m.kind() == K::CXX_METHOD && !m.is_const_method()
                        }) || check_accessor_call(up)
                        {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let lhs_ctx = EscapeCtx {
        fn_cursor: ctx.fn_cursor,
        root: ctx.fn_cursor,
        owner: ctx.owner,
        refcounted: ctx.refcounted,
        local_src_decl: Some(src_var),
        allow_local_view_assign: false,
        carries_interior_pointers: false,
        parents: ctx.parents,
        fx: ctx.fx,
        bounded_binds: ctx.bounded_binds,
        is_tracked: ctx.is_tracked,
    };
    let lhs_ty = strip_ref(lhs_var.ty());
    for n in ctx.fn_cursor.walk() {
        if n.kind() == K::LAMBDA_EXPR {
            let captures_lhs = n.walk().into_iter().any(|sub| {
                matches!(sub.kind(), K::VARIABLE_REF | K::DECL_REF_EXPR)
                    && sub.referenced().is_some_and(|r| r.usr() == lhs_usr)
            });
            if captures_lhs {
                let report = without_notes(|| {
                    callback_value_is_handed(ctx.fn_cursor, ctx.parents, n, ctx.owner, ctx.fx)
                });
                if report.requirement.as_ref().is_some_and(|r| !r.call_bounded) {
                    return false;
                }
            }
            continue;
        }
        if n.kind() != K::DECL_REF_EXPR || n.referenced().is_none_or(|r| r.usr() != lhs_usr) {
            continue;
        }
        if is_ancestor_of(ctx.parents, lhs_expr, n) {
            continue;
        }
        if lhs_ctx.flow_is_retained(n, Flow::Pointer, lhs_ty, &lhs_usr) {
            return false;
        }
    }
    true
}

pub(super) fn arg_pointer_is_retained<'tu>(
    ctx: &EscapeCtx<'_, 'tu>,
    call: Cursor<'tu>,
    i: usize,
    param: Cursor<'tu>,
    pointer_ty: Type<'tu>,
) -> Result<bool, ()> {
    let Some(callee) = call.referenced() else {
        return Ok(true);
    };
    if param_retention_is_contracted(callee, param) {
        return Ok(false);
    }
    if decl_has_attr(Some(callee), "rust::rc_clone") && ctx.bounded_binds.contains(&call.key()) {
        return Ok(false);
    }
    // A handle derived during the walk (`JavaRef::obj()`) is checked here;
    // `escaping_sources` covers only declared sources.
    if type_has_attr(strip_ref(pointer_ty).canonical().pointee(), "rust::runtime_owned") {
        return Ok(false);
    }
    if is_std_forwarding_fn(callee) {
        return Err(());
    }
    let cls = owning_class(callee);
    if is_non_owning_guard_handle(strip_ref(pointer_ty))
        || is_guard_or_owning_guard_container(call.ty(), 0, &mut HashSet::new())
    {
        return Ok(true);
    }
    if cls.is_some_and(|c| is_guard_or_owning_guard_container(c.ty(), 0, &mut HashSet::new()))
        && (callee.kind() == K::CONSTRUCTOR || is_fn_mut_storage_op(callee))
    {
        return Ok(true);
    }
    if cls.is_some_and(|c| type_contains_fn_mut(c.ty())) && is_fn_mut_storage_op(callee) {
        return Ok(true);
    }
    // A non-owning view wrapper holds the pointer and nothing else, so
    // constructing one yields the pointer under another type and assigning
    // one stores the pointer wherever the receiver lives. Checked before
    // `fx.param_escapes` so TU-local view wrappers follow the same rule.
    if decl_has_attr(cls, "gsl::Pointer") || decl_has_attr(cls, "rust::raw_ptr") {
        if callee.kind() == K::CONSTRUCTOR {
            return Err(());
        }
        if callee.spelling() == "operator=" {
            if let Some(src_var) = ctx.local_src_decl {
                return Ok(!local_view_assign_is_safe(ctx, call, src_var));
            }
            return Ok(!call_parts(call)
                .receiver
                .is_some_and(|r| lhs_is_own_storage(r, ctx.owner, ctx.is_tracked)));
        }
        if callee.kind() == K::CXX_METHOD && !callee.is_const_method() {
            if !ctx.allow_local_view_assign || ctx.local_src_decl.is_some() {
                return Ok(true);
            }
            return Ok(!call_parts(call)
                .receiver
                .is_some_and(|r| lhs_is_own_storage(r, ctx.owner, ctx.is_tracked)));
        }
    }
    if callee.kind() == K::CONSTRUCTOR
        && cls.is_some_and(|c| {
            !is_std_or_abseil_header(c)
                && is_non_owning_type(c.ty())
                && !type_has_attr(c.ty(), "rust::weak")
        })
    {
        return Err(());
    }
    if let Some(flags) = ctx.fx.param_escapes.get(&callee.usr()) {
        return Ok(flags.get(i).copied().unwrap_or(true));
    }
    if crate::kernel::is_kernel_mode() {
        return Ok(crate::kernel::external_callee_retains_arg(callee));
    }
    if callee.kind() == K::CONSTRUCTOR
        && cls.is_some_and(|c| {
            is_non_owning_type(c.ty()) && !type_has_attr(c.ty(), "rust::weak")
        })
        && type_decl(strip_ref(pointer_ty).canonical())
            .map(|d| d.definition().unwrap_or(d).usr())
            .filter(|u| !u.is_empty())
            == type_decl(strip_ref(call.ty()).canonical())
                .map(|d| d.definition().unwrap_or(d).usr())
                .filter(|u| !u.is_empty())
    {
        return Err(());
    }
    if !callee.is_in_system_header()
        && !crate::abseil::is_trusted_library_decl(callee)
        && !decl_has_attr(cls, "rust::container")
    {
        return Ok(true);
    }
    if decl_has_attr(cls, "gsl::Pointer") {
        return Err(());
    }
    if decl_has_attr(cls, "rust::box") || decl_has_attr(cls, "rust::rc") {
        return Ok(true);
    }
    let is_std_iterator_arg = type_decl(strip_ref(pointer_ty).canonical())
        .is_some_and(|d| is_std_or_abseil_header(d) && is_non_owning_view_decl(d));
    let cls_is_container =
        decl_has_attr(cls, "rust::container") || decl_has_attr(cls, "rust::owns_args");
    if is_std_iterator_arg {
        if cls_is_container && callee.spelling() == "erase" {
            return Ok(false);
        }
        if is_std_or_abseil_header(callee)
            && is_scalar_kind(callee.result_type().canonical().kind())
            && matches!(
                callee.spelling().as_str(),
                "operator=="
                    | "operator!="
                    | "operator<"
                    | "operator<="
                    | "operator>"
                    | "operator>="
                    | "operator<=>"
                    | "operator-"
                    | "distance"
            )
        {
            return Ok(false);
        }
    }
    if pointee_decl(strip_ref(pointer_ty)).is_some_and(is_user_class_decl) {
        return Ok(true);
    }
    if system_callee_runs_foreign_code(callee, cls) {
        return Ok(true);
    }
    if ctx.carries_interior_pointers && cls.is_none() {
        let ret = callee.result_type();
        let ret_inner = strip_ref(ret);
        if is_pointer_like(ret_inner) || is_non_owning_type(ret_inner) {
            return Err(());
        }
    }
    if is_readonly_std_ranges_cpo(callee, cls) && is_non_owning_type(callee.result_type()) {
        return Err(());
    }
    let in_class_args = cls.is_some_and(|c| {
        let ct = c.ty().canonical();
        (0..ct.num_template_arguments().max(0)).any(|k| {
            ct.template_argument_type(k as u32).is_some_and(|a| same_pointer_type(a, pointer_ty))
        })
    });
    if callee.kind() == K::CONSTRUCTOR
        && cls_is_container
        && !in_class_args
        && cls.is_some_and(|c| {
            let ct = c.ty().canonical();
            (0..ct.num_template_arguments().max(0))
                .all(|k| ct.template_argument_type(k as u32).is_none_or(|a| !is_non_owning_type(a)))
        })
    {
        return Ok(false);
    }
    let in_fn_args = callee
        .template_argument_types()
        .into_iter()
        .any(|a| same_pointer_type(a, pointer_ty));
    if !in_class_args
        && !in_fn_args
        && is_std_ranges_cpo(callee, cls)
        && is_non_owning_type(callee.result_type())
    {
        return Err(());
    }
    Ok(in_class_args || in_fn_args)
}

fn lock_guard_used_unsafely_outside_init(
    fn_cursor: Cursor<'_>,
    parents: &Parents<'_>,
    var_decl: Cursor<'_>,
    allow_zero_arg_void_calls: bool,
) -> bool {
    let u = var_decl.usr();
    if u.is_empty() {
        return true;
    }
    fn_cursor.walk().into_iter().any(|n| {
        if !matches!(n.kind(), K::DECL_REF_EXPR | K::VARIABLE_REF)
            || !n.referenced().is_some_and(|r| r.usr() == u)
        {
            return false;
        }
        if !allow_zero_arg_void_calls || n.kind() != K::DECL_REF_EXPR {
            return true;
        }
        let Some(up) = strip_up(parents, n).filter(|p| p.kind() == K::MEMBER_REF_EXPR) else {
            return true;
        };
        if !up.referenced().is_some_and(|m| {
            m.kind() == K::CXX_METHOD && m.result_type().canonical().kind() == TK::VOID
        }) {
            return true;
        }
        !strip_up(parents, up)
            .is_some_and(|call| call.kind() == K::CALL_EXPR && call_args(call).is_empty())
    })
}

/// Whether `call` is a local scoped `rust::lock_guard`, `rust::lock_release`,
/// or Abseil lock `rust::guard` variable constructor whose 0th pointer
/// argument directly names an own `rust::lock` field, a stable-handle
/// `rust::lock` field, or a stack-local `rust::lock` value, and whose guard
/// local cannot escape the frame.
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
    let is_abseil_guard = decl_has_attr(cls, "rust::guard")
        && cls.is_some_and(|c| {
            crate::abseil::is_lock_guard(&qualified_namespaces(c), &c.spelling())
        });
    if !(decl_has_attr(cls, "rust::lock_guard")
        || decl_has_attr(cls, "rust::lock_release")
        || is_abseil_guard)
    {
        return false;
    }
    let Some(var_decl) = strip_up(parents, call).filter(|p| {
        p.kind() == K::VAR_DECL && p.storage_class() != StorageClass::STATIC && !p.is_thread_local()
    }) else {
        return false;
    };
    if lock_guard_used_unsafely_outside_init(fn_cursor, parents, var_decl, is_abseil_guard) {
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
            member_base_is_stable(fn_cursor, a)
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
    escaping_sources_inner(
        fn_cursor,
        expr,
        owner,
        parents,
        fx,
        bounded_binds,
        is_tracked,
        false,
    )
}

pub(super) fn escaping_sources_for_place_params<'tu>(
    fn_cursor: Cursor<'tu>,
    expr: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    parents: &Parents<'tu>,
    fx: &TuEffects,
    bounded_binds: &HashSet<CursorKey>,
    is_tracked: &dyn Fn(&str) -> bool,
) -> HashSet<String> {
    escaping_sources_inner(
        fn_cursor,
        expr,
        owner,
        parents,
        fx,
        bounded_binds,
        is_tracked,
        true,
    )
}

fn escaping_sources_inner<'tu>(
    fn_cursor: Cursor<'tu>,
    expr: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    parents: &Parents<'tu>,
    fx: &TuEffects,
    bounded_binds: &HashSet<CursorKey>,
    is_tracked: &dyn Fn(&str) -> bool,
    start_ref_params_as_place: bool,
) -> HashSet<String> {
    let mut out = HashSet::new();
    let owner_def = owner.map(|o| o.definition().unwrap_or(o));
    let this_is_source = owner.is_some() && !is_singleton_class(owner_def);
    let refcounted = decl_has_attr(owner_def, "rust::rc");
    for n in expr.walk() {
        if n.kind() == K::LAMBDA_EXPR {
            let report = without_notes(|| callback_value_is_handed(fn_cursor, parents, n, owner, fx));
            if report.requirement.as_ref().is_some_and(|r| {
                !r.retention_bounded() || (report.through_storage && !r.call_bounded)
            }) {
                let record_lambda_escape_ref =
                    |out: &mut HashSet<String>, r: Cursor<'tu>, by_ref: bool| {
                        if !matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                            || r.storage_class() == StorageClass::STATIC
                        {
                            return;
                        }
                        let u = r.usr();
                        let t = strip_ref(r.ty());
                        let borrowing = is_borrowing_value_result(t)
                            && borrowing_var_may_borrow_frame(fn_cursor, parents, r, t);
                        if is_tracked(&u)
                            && (by_ref
                                || borrowing
                                || (is_pointer_like(t)
                                    && !type_has_attr(t.pointee(), "rust::runtime_owned")
                                    && !pointee_lifetime_is_contracted(t, owner_def)))
                        {
                            out.insert(u);
                        }
                    };
                for ch in n.children() {
                    if ch.kind() == K::VARIABLE_REF {
                        if let Some(r) = ch.referenced() {
                            record_lambda_escape_ref(&mut out, r, lambda_captures_decl_by_ref(n, r));
                        }
                    } else if ch.kind() == K::VAR_DECL {
                        let cap_by_ref = matches!(
                            ch.ty().canonical().kind(),
                            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                        );
                        for sub in ch.walk() {
                            if sub.kind() == K::DECL_REF_EXPR {
                                if let Some(r) = sub.referenced() {
                                    record_lambda_escape_ref(&mut out, r, cap_by_ref);
                                }
                            }
                        }
                    }
                }
                if !n.children().iter().any(|c| c.kind() == K::VAR_DECL) {
                    let has_non_owning_cap_field = n.ty().fields().into_iter().any(|f| {
                        is_non_owning_type(f.ty()) && !type_has_attr(f.ty(), "rust::weak")
                    });
                    if let Some(entries) = lambda_introducer(n) {
                        for entry in entries {
                            if let IntroducerEntry::Named { by_ref, init_tokens, .. } = entry {
                                if init_tokens.is_empty() {
                                    continue;
                                }
                                let lam_off = n.extent().start_offset;
                                let takes_addr = init_tokens.iter().any(|t| t == "&");
                                for tok in &init_tokens {
                                    let is_ident = tok.chars().next().is_some_and(|c| {
                                        c.is_ascii_alphabetic() || c == '_'
                                    });
                                    if !is_ident {
                                        continue;
                                    }
                                    let best = fn_cursor
                                        .walk()
                                        .into_iter()
                                        .filter(|d| {
                                            matches!(d.kind(), K::VAR_DECL | K::PARM_DECL)
                                                && d.spelling() == *tok
                                                && is_tracked(&d.usr())
                                                && d.extent().start_offset < lam_off
                                                && (d.kind() == K::PARM_DECL
                                                    || enclosing_scope(parents, *d).is_some_and(
                                                        |sc| is_ancestor_of(parents, sc, n),
                                                    ))
                                        })
                                        .max_by_key(|d| d.extent().start_offset);
                                    if let Some(d) = best {
                                        record_lambda_escape_ref(
                                            &mut out,
                                            d,
                                            by_ref || takes_addr || has_non_owning_cap_field,
                                        );
                                    }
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
                                record_lambda_escape_ref(
                                    &mut out,
                                    r,
                                    lambda_captures_decl_by_ref(n, r),
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
            continue;
        }
        let mut local_src_decl: Option<Cursor<'tu>> = None;
        let mut carries_interior_pointers = false;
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
                let is_ref_param = r.kind() == K::PARM_DECL
                    && matches!(
                        r.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    );
                let is_borrowing_var = is_ref_or_guard_record(t)
                    || is_std_reference_wrapper(t)
                    || ((is_borrowing_value_result(t)
                        || (is_non_owning_type(t) && !type_has_attr(t, "rust::weak")))
                        && borrowing_var_may_borrow_frame(fn_cursor, parents, r, t));
                if !(start_ref_params_as_place && is_ref_param)
                    && (is_pointer_like(t) || is_non_owning_guard_handle(t) || is_borrowing_var)
                {
                    if (is_pointer_like(t) && crate::kernel::is_kernel_mode() && !is_func_kind(expr.kind()))
                        || (is_pointer_like(t)
                            && (type_has_attr(t.pointee(), "rust::runtime_owned")
                                || pointee_lifetime_is_contracted(t, owner_def)))
                    {
                        continue;
                    }
                    if r.kind() == K::VAR_DECL && !is_pointer_like(t) {
                        local_src_decl = Some(r);
                    }
                    if is_borrowing_var && !is_pointer_like(t) {
                        carries_interior_pointers = true;
                    }
                    (u, Flow::Pointer, t)
                } else if type_has_attr(t, "rust::weak") {
                    continue;
                } else {
                    if r.kind() == K::VAR_DECL {
                        local_src_decl = Some(r);
                    }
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
            local_src_decl,
            allow_local_view_assign: true,
            carries_interior_pointers,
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
    local_src_decl: Option<Cursor<'tu>>,
    allow_local_view_assign: bool,
    carries_interior_pointers: bool,
    parents: &'a Parents<'tu>,
    fx: &'a TuEffects,
    bounded_binds: &'a HashSet<CursorKey>,
    is_tracked: &'a dyn Fn(&str) -> bool,
}

impl<'tu> EscapeCtx<'_, 'tu> {
    fn flow_is_retained(&self, leaf: Cursor<'tu>, mut flow: Flow, mut ty: Type<'tu>, src: &str) -> bool {
        let parents = self.parents;
        let leaf_is_unverified_local_fn_mut = leaf.kind() == K::DECL_REF_EXPR
            && leaf.referenced().is_some_and(is_unverified_local_fn_mut_var);
        let mut cur = leaf;
        loop {
            if cur.key() == self.root.key() {
                return self.local_src_decl.is_some()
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
                        // Reading a pointer stored inside an owning source yields a
                        // pointer to something else; a borrowing carrier forwards its
                        // interior pointers.
                        Flow::Place if is_pointer_like(ty) => {
                            if self.carries_interior_pointers {
                                flow = Flow::Pointer;
                            } else {
                                return false;
                            }
                        }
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
                        if self.local_src_decl.is_some() {
                            if !self.allow_local_view_assign {
                                return true;
                            }
                            let is_direct_local_ptr = ch.first().is_some_and(|&l| {
                                let e = strip_implicit(l);
                                e.kind() == K::DECL_REF_EXPR
                                    && e.referenced().is_some_and(|r| {
                                        r.kind() == K::VAR_DECL
                                            && (self.is_tracked)(&r.usr())
                                            && r.storage_class() != StorageClass::STATIC
                                            && r.ty().canonical().kind() == TK::POINTER
                                    })
                            });
                            return !is_direct_local_ptr;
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
                            let ft = strip_ref(r.ty());
                            flow = if self.carries_interior_pointers
                                && (is_pointer_like(ft) || is_non_owning_type(ft))
                            {
                                Flow::Pointer
                            } else {
                                Flow::Place
                            };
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
                    let et = strip_ref(up.ty());
                    flow = if self.carries_interior_pointers
                        && (is_pointer_like(et) || is_non_owning_type(et))
                    {
                        Flow::Pointer
                    } else {
                        Flow::Place
                    };
                    ty = up.ty();
                }
                K::CALL_EXPR => {
                    let callee = up.referenced();
                    match call_position(up, cur, parents) {
                        CallPos::Callee | CallPos::Receiver => {
                            if callee.is_some_and(|c| c.spelling() == "swap")
                                && (is_ref_or_guard_record(ty)
                                    || leaf_is_unverified_local_fn_mut
                                    || (is_pointer_like(ty)
                                        && (!self.allow_local_view_assign
                                            || self.local_src_decl.is_some()
                                            || !call_parts(up).args.first().is_some_and(|&a| {
                                                lhs_is_own_storage(a, self.owner, self.is_tracked)
                                            }))))
                            {
                                return true;
                            }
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
                            let ret_inner = strip_ref(ret);
                            flow = if is_pointer_like(ret)
                                || (self.carries_interior_pointers
                                    && (is_pointer_like(ret_inner)
                                        || is_non_owning_type(ret_inner)))
                            {
                                Flow::Pointer
                            } else {
                                Flow::Place
                            };
                            ty = up.ty();
                        }
                        CallPos::UnmatchedArg => {
                            if crate::kernel::is_kernel_mode() {
                                let retains = callee
                                    .is_some_and(crate::kernel::external_callee_retains_arg);
                                if retains
                                    && self.local_src_decl.is_some()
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
                                if callee.is_some_and(is_std_forwarding_fn) {
                                    flow = Flow::Place;
                                    ty = up.ty();
                                    cur = up;
                                    continue;
                                }
                                let carries_borrow_by_value =
                                    is_ref_or_guard_record(ty) || leaf_is_unverified_local_fn_mut;
                                let pk = param.ty().canonical().kind();
                                if !matches!(pk, TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                                    && !carries_borrow_by_value
                                {
                                    return false;
                                }
                                if is_non_owning_guard_handle(strip_ref(ty)) {
                                    return true;
                                }
                                let is_direct_local_var_ctor = callee
                                    .is_some_and(|c| c.kind() == K::CONSTRUCTOR)
                                    && strip_up(parents, up).is_some_and(|p| {
                                        p.kind() == K::VAR_DECL
                                            && p.storage_class() != StorageClass::STATIC
                                            && !p.is_thread_local()
                                    });
                                if callee.is_some_and(|c| {
                                    owning_class(c).is_some_and(|cls| {
                                        is_guard_or_owning_guard_container(
                                            cls.ty(),
                                            0,
                                            &mut HashSet::new(),
                                        )
                                    }) && (c.kind() == K::CONSTRUCTOR || is_fn_mut_storage_op(c))
                                }) && !is_direct_local_var_ctor
                                {
                                    return true;
                                }
                                if callee.is_some_and(|c| {
                                    let cls_has_fn_mut = owning_class(c)
                                        .is_some_and(|cls| type_contains_fn_mut(cls.ty()));
                                    let val_is_benign_fn_mut =
                                        type_contains_fn_mut(ty) && !leaf_is_unverified_local_fn_mut;
                                    let storage_on_fn_mut =
                                        cls_has_fn_mut && is_fn_mut_storage_op(c) && !val_is_benign_fn_mut;
                                    let non_local_fn_mut_ctor = cls_has_fn_mut
                                        && c.kind() == K::CONSTRUCTOR
                                        && !is_direct_local_var_ctor
                                        && !val_is_benign_fn_mut;
                                    let swap_carrying = c.spelling() == "swap"
                                        && ((cls_has_fn_mut && !val_is_benign_fn_mut)
                                            || carries_borrow_by_value);
                                    storage_on_fn_mut || non_local_fn_mut_ctor || swap_carrying
                                }) {
                                    return true;
                                }
                                if callee.is_some_and(|c| {
                                    is_fn_mut_storage_op(c)
                                        && owning_class(c).is_some_and(|cls| {
                                            without_notes(|| {
                                                (type_has_attr(cls.ty(), "rust::owns_args")
                                                    || type_has_attr(cls.ty(), "rust::container")
                                                    || type_has_attr(cls.ty(), "rust::box")
                                                    || type_has_attr(cls.ty(), "rust::rc"))
                                                    && (is_ref_or_guard_record(cls.ty())
                                                        || is_borrowing_value_result(cls.ty()))
                                            })
                                        })
                                }) {
                                    return true;
                                }
                                let is_same_type_ctor = callee
                                    .is_some_and(|c| c.kind() == K::CONSTRUCTOR)
                                    && type_decl(strip_ref(ty).canonical())
                                        .map(|d| d.definition().unwrap_or(d).usr())
                                        .filter(|u| !u.is_empty())
                                        == type_decl(strip_ref(up.ty()).canonical())
                                            .map(|d| d.definition().unwrap_or(d).usr())
                                            .filter(|u| !u.is_empty());
                                if !is_same_type_ctor
                                    && (is_borrowing_value_result(up.ty())
                                        || type_has_attr(strip_ref(up.ty()), "gsl::Pointer")
                                        || type_has_attr(strip_ref(up.ty()), "rust::raw_ptr"))
                                    && callee.is_some_and(|c| {
                                        c.kind() == K::CONSTRUCTOR || owning_class(c).is_none()
                                    })
                                {
                                    flow = Flow::Pointer;
                                    ty = up.ty();
                                    cur = up;
                                    continue;
                                }
                                if leaf_is_unverified_local_fn_mut
                                    && !is_direct_local_var_ctor
                                    && callee.is_none_or(|c| {
                                        !param_retention_is_contracted(c, param)
                                            && !self.fx.param_escapes.contains_key(&c.usr())
                                    })
                                {
                                    return true;
                                }
                                let table = if leaf_is_unverified_local_fn_mut {
                                    &self.fx.param_escapes
                                } else {
                                    &self.fx.param_place_escapes
                                };
                                return callee
                                    .and_then(|c| table.get(&c.usr()))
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
                            match arg_pointer_is_retained(self, up, i, param, ty) {
                                Ok(retained) => {
                                    if retained
                                        && crate::kernel::is_kernel_mode()
                                        && self.local_src_decl.is_some()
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
                // An element of a braced or parenthesized aggregate initializer
                // is still the same pointer or view, now inside a temporary
                // aggregate; what receives the aggregate decides.
                K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
                    if flow == Flow::Receiver {
                        return true;
                    }
                    if flow == Flow::Place && is_borrowing_value_result(up.ty()) {
                        flow = Flow::Pointer;
                    }
                    ty = up.ty();
                }
                K::VAR_DECL => {
                    if parent_of(parents, up).is_some_and(|l| l.kind() == K::LAMBDA_EXPR) {
                        ty = up.ty();
                    } else if !self.allow_local_view_assign {
                        return flow != Flow::Place
                            || matches!(
                                up.ty().canonical().kind(),
                                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                            );
                    } else {
                        return up.storage_class() == StorageClass::STATIC
                            && (flow == Flow::Pointer || leaf_is_unverified_local_fn_mut);
                    }
                }
                K::LAMBDA_EXPR => return false,
                // A member initializer of a field of `this` is own storage.
                K::CONSTRUCTOR => {
                    return match flow {
                        Flow::Place => false,
                        Flow::Pointer => !is_own_member_initializer(up, cur, self.owner),
                        Flow::Receiver => true,
                    };
                }
                K::RETURN_STMT => {
                    return (self.local_src_decl.is_some() && flow == Flow::Pointer)
                        || leaf_is_unverified_local_fn_mut;
                }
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

