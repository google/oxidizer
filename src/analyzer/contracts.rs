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


//! Declaration/type contract annotation resolution, lock/guard/weak/shared-owner
//! predicates, and lambda/sequence helpers.

use super::*;

pub fn type_decl(t: Type<'_>) -> Option<Cursor<'_>> {
    t.declaration()
        .filter(|d| d.kind() != K::NO_DECL_FOUND)
        .or_else(|| t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND))
}

pub(super) fn collect_decl_annotations(
    decl: Cursor<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    if depth > 8 {
        return;
    }
    let d = decl.definition().unwrap_or(decl);
    let usr = d.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return;
    }
    let tmpl = d.specialized_template().or_else(|| decl.specialized_template());
    let tmpl_def = tmpl.and_then(|t| t.definition()).or(tmpl);
    let mut cands = Vec::new();
    for c in [Some(decl), Some(decl.canonical()), Some(d), Some(d.canonical()), tmpl, tmpl.map(|t| t.canonical()), tmpl_def, tmpl_def.map(|t| t.canonical())]
        .into_iter()
        .flatten()
    {
        if !cands.iter().any(|existing: &Cursor<'_>| existing.key() == c.key()) {
            cands.push(c);
        }
    }
    for cand in cands {
        if is_func_kind(cand.kind()) {
            let method_lb = cand.ty().spelling().contains("lifetimebound")
                || (matches!(cand.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION)
                    && {
                        let owner_toks = owning_class(cand)
                            .map(|o| o.definition().unwrap_or(o).tokens())
                            .unwrap_or_default();
                        crate::attrs::method_tokens_have_lifetimebound(
                            &cand.tokens(),
                            &owner_toks,
                            &cand.spelling(),
                            cand.location().offset,
                        )
                    });
            if method_lb {
                out.push("clang::lifetimebound".to_string());
            }
        }
        for ch in cand.children() {
            if let Some(attr) = ch.attr_name() {
                out.push(attr);
            }
        }
        for attr in crate::abseil::builtin_decl_contracts(cand)
            .iter()
            .chain(crate::chrome::builtin_decl_contracts(cand))
        {
            if !out.iter().any(|existing| existing == attr) {
                out.push((*attr).to_string());
            }
        }
    }
    for cand in [Some(d), tmpl_def].into_iter().flatten() {
        for ch in cand.children() {
            if ch.kind() != K::CXX_BASE_SPECIFIER {
                continue;
            }
            if let Some(b_decl) = type_decl(ch.ty()) {
                collect_decl_annotations(b_decl, depth + 1, seen, out);
            } else {
                for sub in ch.children() {
                    if matches!(sub.kind(), K::TEMPLATE_REF | K::TYPE_REF) {
                        if let Some(r) = sub.referenced().filter(|r| r.kind() != K::NO_DECL_FOUND) {
                            collect_decl_annotations(r, depth + 1, seen, out);
                        }
                    }
                }
            }
        }
    }
}

pub fn decl_annotations(decl: Cursor<'_>) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    collect_decl_annotations(decl, 0, &mut seen, &mut out);
    out
}

pub(super) fn attr_matches(actual: &str, expected: &str) -> bool {
    if actual == expected {
        return true;
    }
    match (
        crate::attrs::ContractAttr::parse(actual),
        crate::attrs::ContractAttr::parse(expected),
    ) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

/// Whether `decl` carries `attr`. Raw attribute spellings are normalized via
/// `ContractAttr` so aliases such as `"lifetimebound"` and
/// `"clang::lifetimebound"` match identically.
pub fn decl_has_attr(decl: Option<Cursor<'_>>, attr: &str) -> bool {
    let Some(d) = decl else {
        return false;
    };
    let found = decl_annotations(d).iter().any(|a| attr_matches(a, attr));
    if found {
        if let Some(parsed) = crate::attrs::ContractAttr::parse(attr) {
            if parsed.should_record_note() {
                note_assumption(format!("contract:{}", parsed.canonical_name()));
            }
        } else if attr.starts_with("rust::") {
            note_assumption(format!("contract:{attr}"));
        }
    }
    found
}

pub fn decl_has(decl: Option<Cursor<'_>>, attr: crate::attrs::ContractAttr) -> bool {
    decl_has_attr(decl, &attr.canonical_name())
}

pub fn call_is_lifetimebound(call: Cursor<'_>) -> bool {
    let Some(callee) = call.referenced() else {
        return false;
    };
    decl_has(Some(callee), crate::attrs::ContractAttr::ClangLifetimeBound)
        || callee
            .arguments()
            .into_iter()
            .any(|p| decl_has(Some(p), crate::attrs::ContractAttr::ClangLifetimeBound))
}

pub fn type_has_attr(t: Type<'_>, attr: &str) -> bool {
    decl_has_attr(t.declaration().filter(|d| d.kind() != K::NO_DECL_FOUND), attr)
        || decl_has_attr(t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND), attr)
}

/// Whether the declaration of `t` itself (or its primary template) carries
/// `attr`; bases are not consulted. `rust::send` / `rust::sync` are read
/// this way because a derived class adds state the base's audit never saw.
pub fn type_has_own_attr(t: Type<'_>, attr: &str) -> bool {
    let Some(decl) = type_decl(t) else {
        return false;
    };
    let d = decl.definition().unwrap_or(decl);
    let tmpl = d.specialized_template().or_else(|| decl.specialized_template());
    let tmpl_def = tmpl.and_then(|t| t.definition()).or(tmpl);
    let found = [
        Some(decl),
        Some(decl.canonical()),
        Some(d),
        Some(d.canonical()),
        tmpl,
        tmpl.map(|t| t.canonical()),
        tmpl_def,
        tmpl_def.map(|t| t.canonical()),
    ]
        .into_iter()
        .flatten()
        .any(|c| {
            c.children()
                .into_iter()
                .any(|ch| ch.attr_name().is_some_and(|a| attr_matches(&a, attr)))
                || crate::abseil::builtin_decl_contracts(c)
                    .iter()
                    .chain(crate::chrome::builtin_decl_contracts(c))
                    .any(|a| attr_matches(a, attr))
        });
    if found {
        let canonical = crate::attrs::ContractAttr::parse(attr)
            .map(|a| a.canonical_name())
            .unwrap_or_else(|| attr.to_string());
        note_assumption(format!("contract:{canonical}"));
    }
    found
}

pub(super) fn is_non_owning_view_decl(decl: Cursor<'_>) -> bool {
    fn walk_type(
        ty: Type<'_>,
        depth: u32,
        seen: &mut HashSet<String>,
        has_dtor: &mut bool,
        has_ptr_field: &mut bool,
    ) {
        if depth > 8 || *has_dtor {
            return;
        }
        let ct = ty.canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            walk_type(ct.array_element_type(), depth + 1, seen, has_dtor, has_ptr_field);
            return;
        }
        if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            || (ct.kind() == TK::POINTER && !type_has_attr(ct.pointee(), "rust::runtime_owned"))
        {
            *has_ptr_field = true;
            return;
        }
        if type_has_attr(ty, "gsl::Pointer") || type_has_attr(ty, "rust::raw_ptr") {
            *has_ptr_field = true;
            return;
        }
        if ct.kind() != TK::RECORD {
            return;
        }
        let Some(d) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) else {
            return;
        };
        if type_has_attr(ct, "rust::owns_args") {
            let is_heap_container = matches!(
                d.spelling().as_str(),
                "vector"
                    | "deque"
                    | "list"
                    | "forward_list"
                    | "map"
                    | "multimap"
                    | "set"
                    | "multiset"
                    | "unordered_map"
                    | "unordered_multimap"
                    | "unordered_set"
                    | "unordered_multiset"
            );
            if is_heap_container {
                *has_dtor = true;
                return;
            }
            let n = ct.num_template_arguments();
            for i in 0..n.max(0) {
                if let Some(arg) = ct.template_argument_type(i as u32) {
                    walk_type(arg, depth + 1, seen, has_dtor, has_ptr_field);
                }
            }
            return;
        }
        if record_has_owning_contract(ct) || type_has_attr(ct, "rust::container") {
            *has_dtor = true;
            return;
        }
        let usr = d.usr();
        if !usr.is_empty() && !seen.insert(usr) {
            return;
        }
        let tmpl_def = d.specialized_template().and_then(|t| t.definition());
        for cand in [Some(d), tmpl_def].into_iter().flatten() {
            for ch in cand.children() {
                if ch.kind() == K::DESTRUCTOR
                    && !ch.is_defaulted_method()
                    && !ch.is_deleted_method()
                {
                    *has_dtor = true;
                    return;
                }
                if matches!(ch.kind(), K::FIELD_DECL | K::CXX_BASE_SPECIFIER) {
                    walk_type(ch.ty(), depth + 1, seen, has_dtor, has_ptr_field);
                }
            }
        }
        for f in ct.fields() {
            walk_type(f.ty(), depth + 1, seen, has_dtor, has_ptr_field);
        }
        for b in ct.base_classes() {
            walk_type(b.ty(), depth + 1, seen, has_dtor, has_ptr_field);
        }
    }
    let d = decl.definition().unwrap_or(decl);
    let ct = d.ty().canonical();
    if type_has_attr(ct, "rust::owns_args") {
        return false;
    }
    let mut has_dtor = false;
    let mut has_ptr_field = false;
    walk_type(ct, 0, &mut HashSet::new(), &mut has_dtor, &mut has_ptr_field);
    !has_dtor && has_ptr_field
}

pub fn is_std_or_abseil_header(d: Cursor<'_>) -> bool {
    d.is_in_system_header() || crate::abseil::is_trusted_library_decl(d)
}

pub fn is_non_owning_type(t: Type<'_>) -> bool {
    is_non_owning_type_depth(t, 0)
}

pub fn is_ref_or_guard_record(t: Type<'_>) -> bool {
    without_notes(|| is_ref_or_guard_record_depth(t, 0, &mut HashSet::new()))
}

fn is_ref_or_guard_record_depth(
    t: Type<'_>,
    depth: u32,
    seen: &mut HashSet<String>,
) -> bool {
    if depth > 16 {
        return true;
    }
    let ct = t.canonical();
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return is_ref_or_guard_record_depth(ct.array_element_type(), depth + 1, seen);
    }
    if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        return true;
    }
    if type_has_attr(t, "rust::guard")
        || type_has_attr(t, "rust::lock_guard")
        || type_has_attr(t, "rust::lock_release")
    {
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
        || decl.is_some_and(|d| is_std_or_abseil_header(d) && !value_is_stateless(ct))
    {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|arg| is_ref_or_guard_record_depth(arg, depth + 1, seen))
        }) {
            return true;
        }
        if decl.is_some_and(is_std_or_abseil_header) {
            return false;
        }
    }
    ct.fields()
        .into_iter()
        .any(|f| is_ref_or_guard_record_depth(f.ty(), depth + 1, seen))
        || ct
            .base_classes()
            .into_iter()
            .any(|b| is_ref_or_guard_record_depth(b.ty(), depth + 1, seen))
}

pub fn is_std_any(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    ct.kind() == TK::RECORD
        && type_decl(ct)
            .is_some_and(|d| qualified_namespaces(d) == ["std"] && d.spelling() == "any")
}

/// Whether `t` is or owns a `rust::fn_mut` callable or type-erased `std::any`
/// (directly, in an array, struct field/base, or standard/smart-pointer
/// template argument).
pub fn type_contains_fn_mut(t: Type<'_>) -> bool {
    fn rec(t: Type<'_>, depth: u32, seen: &mut HashSet<String>) -> bool {
        if depth > 16 {
            return true;
        }
        let ct = strip_ref(t).canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, seen);
        }
        if type_has_attr(ct, "rust::fn_mut") || is_std_any(ct) {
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
            || decl.is_some_and(is_std_or_abseil_header)
        {
            let n = ct.num_template_arguments();
            if (0..n.max(0)).any(|i| {
                ct.template_argument_type(i as u32)
                    .is_some_and(|arg| rec(arg, depth + 1, seen))
            }) {
                return true;
            }
            if decl.is_some_and(is_std_or_abseil_header) {
                return false;
            }
        }
        ct.fields().into_iter().any(|f| rec(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| rec(b.ty(), depth + 1, seen))
    }
    without_notes(|| rec(t, 0, &mut HashSet::new()))
}

pub fn has_non_trivial_dtor(t: Type<'_>) -> bool {
    without_notes(|| has_non_trivial_dtor_depth(t, 0, &mut HashSet::new()))
}

fn unwrap_callable_lambda(expr: Cursor<'_>) -> Option<Cursor<'_>> {
    let mut cur = strip_implicit(expr);
    for _ in 0..4 {
        if cur.kind() == K::LAMBDA_EXPR {
            return Some(cur);
        }
        if matches!(
            cur.kind(),
            K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR
        ) && cur.referenced().is_some_and(|r| r.kind() == K::CONSTRUCTOR)
        {
            let args = call_args(cur);
            if args.len() == 1 {
                cur = strip_implicit(args[0]);
                continue;
            }
        }
        break;
    }
    None
}

/// Whether destroying a local initialized by `init_node` may run non-trivial
/// destructor code that accesses borrowed state. Standard type-erased callable
/// wrappers initialized directly from a lambda only destroy the lambda closure
/// itself, so a closure capturing only references or trivially destructible
/// values does not touch borrowed state on drop.
pub fn local_init_dtor_may_access_borrows(init_node: Cursor<'_>) -> bool {
    let ty = init_node.ty();
    let is_erased_callable = type_decl(ty.canonical()).is_some_and(|d| {
        matches!(
            canonical_qualified_name(d).as_str(),
            "std::function" | "std::move_only_function" | "absl::AnyInvocable"
        )
    });
    if is_erased_callable {
        if let Some(lam) = unwrap_callable_lambda(init_node) {
            return has_non_trivial_dtor(lam.ty());
        }
    }
    has_non_trivial_dtor(ty)
}

fn has_non_trivial_dtor_depth(
    t: Type<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
) -> bool {
    if depth > 8 {
        return true;
    }
    let ct = t.canonical();
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return has_non_trivial_dtor_depth(ct.array_element_type(), depth + 1, seen);
    }
    if ct.kind() != TK::RECORD {
        return false;
    }
    if type_has_attr(ct, "rust::lock_guard")
        || type_has_attr(ct, "rust::lock_release")
        || type_has_attr(ct, "rust::guard")
    {
        return true;
    }
    let decl = type_decl(ct).map(|d| d.definition().unwrap_or(d));
    if let Some(d) = decl {
        let usr = d.usr();
        if !usr.is_empty() && !seen.insert(usr) {
            return false;
        }
        let check_dtor = |d: Cursor<'_>| {
            d.children().into_iter().any(|ch| {
                ch.kind() == K::DESTRUCTOR && !ch.is_defaulted_method() && !ch.is_deleted_method()
            })
        };
        if check_dtor(d)
            || d.specialized_template()
                .map(|t| t.definition().unwrap_or(t))
                .is_some_and(check_dtor)
        {
            return true;
        }
    }
    if type_has_attr(ct, "rust::owns_args")
        || type_has_attr(ct, "rust::box")
        || type_has_attr(ct, "rust::rc")
    {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|a| has_non_trivial_dtor_depth(a, depth + 1, seen))
        }) {
            return true;
        }
    }
    ct.fields()
        .into_iter()
        .any(|f| has_non_trivial_dtor_depth(f.ty(), depth + 1, seen))
        || ct
            .base_classes()
            .into_iter()
            .any(|b| has_non_trivial_dtor_depth(b.ty(), depth + 1, seen))
}

fn record_has_owning_contract(ct: Type<'_>) -> bool {
    type_has_attr(ct, "gsl::Owner")
        || type_has_attr(ct, "rust::box")
        || type_has_attr(ct, "rust::rc")
        || type_has_attr(ct, "rust::owns_args")
        || type_has_attr(ct, "rust::container")
        || type_has_attr(ct, "rust::once_box")
        || type_has_attr(ct, "rust::drop_cancels")
        || type_has_attr(ct, "rust::weak")
        || type_has_attr(ct, "rust::atomic")
        || type_has_attr(ct, "rust::lock")
        || type_has_attr(ct, "rust::lazy_lock")
        || type_has_attr(ct, "rust::runtime_owned")
        || type_has_own_attr(ct, "rust::send")
        || type_has_own_attr(ct, "rust::sync")
}

pub(super) fn is_non_owning_type_depth(t: Type<'_>, depth: u32) -> bool {
    fn rec(
        t: Type<'_>,
        depth: u32,
        allow_weak: bool,
        allow_raw_ptr: bool,
        seen: &mut HashSet<String>,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        let ct = t.canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, allow_weak, allow_raw_ptr, seen);
        }
        if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            || (allow_raw_ptr
                && ct.kind() == TK::POINTER
                && !type_has_attr(ct.pointee(), "rust::runtime_owned"))
        {
            return true;
        }
        if (!type_has_attr(t, "rust::raw_ptr") && type_has_attr(t, "gsl::Pointer"))
            || (allow_raw_ptr && type_has_attr(t, "rust::raw_ptr"))
            || (allow_weak && type_has_attr(t, "rust::weak"))
            || type_has_attr(t, "rust::guard")
            || type_has_attr(t, "rust::lock_guard")
            || type_has_attr(t, "rust::lock_release")
        {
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
        if is_std_reference_wrapper(ct)
            || decl.is_some_and(|d| {
                (allow_raw_ptr || is_std_or_abseil_header(d)) && is_non_owning_view_decl(d)
            })
        {
            return true;
        }
        let is_owns_args = type_has_attr(ct, "rust::owns_args");
        if is_owns_args
            || type_has_attr(ct, "rust::box")
            || type_has_attr(ct, "rust::rc")
            || decl.is_some_and(|d| is_std_or_abseil_header(d) && !value_is_stateless(ct))
        {
            let child_raw_ptr = is_owns_args && allow_raw_ptr;
            let n = ct.num_template_arguments();
            if (0..n.max(0)).any(|i| {
                ct.template_argument_type(i as u32)
                    .is_some_and(|arg| rec(arg, depth + 1, false, child_raw_ptr, seen))
            }) {
                return true;
            }
            if decl.is_some_and(is_std_or_abseil_header) {
                return false;
            }
        }
        if is_ref_or_guard_record_depth(ct, depth, &mut HashSet::new()) {
            return true;
        }
        if decl.is_some_and(is_std_or_abseil_header) || record_has_owning_contract(ct) {
            return false;
        }
        ct.fields()
            .into_iter()
            .any(|f| rec(f.ty(), depth + 1, false, false, seen))
            || ct
                .base_classes()
                .into_iter()
                .any(|b| rec(b.ty(), depth + 1, false, false, seen))
    }
    if depth == 0 {
        let ct = t.canonical();
        if matches!(ct.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
            return true;
        }
        if type_has_attr(t, "gsl::Pointer")
            || type_has_attr(t, "rust::raw_ptr")
            || type_has_attr(t, "rust::weak")
            || type_has_attr(t, "rust::guard")
            || type_has_attr(t, "rust::lock_guard")
            || type_has_attr(t, "rust::lock_release")
        {
            return true;
        }
    }
    without_notes(|| rec(t, depth, depth == 0, true, &mut HashSet::new()))
}

/// Whether `t` is, or contains (via array elements, owning container or
/// smart-pointer template arguments, or unmarked user record fields/bases), an
/// unmarked user record with a user-declared destructor and a raw pointer (or
/// `rust::raw_ptr`) field.
pub fn record_has_raw_ptr_and_custom_dtor(t: Type<'_>) -> bool {
    fn has_own_custom_dtor(d: Cursor<'_>) -> bool {
        let check = |cur: Cursor<'_>| {
            cur.children().into_iter().any(|ch| {
                ch.kind() == K::DESTRUCTOR && !ch.is_defaulted_method() && !ch.is_deleted_method()
            })
        };
        check(d)
            || d.specialized_template()
                .map(|t| t.definition().unwrap_or(t))
                .is_some_and(check)
    }
    fn has_raw_ptr(t: Type<'_>, depth: u32, seen: &mut HashSet<String>) -> bool {
        if depth > 8 {
            return false;
        }
        let ct = strip_ref(t).canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return has_raw_ptr(ct.array_element_type(), depth + 1, seen);
        }
        if ct.kind() == TK::POINTER {
            return !type_has_attr(ct.pointee(), "rust::runtime_owned");
        }
        if type_has_attr(ct, "rust::raw_ptr") || type_has_attr(ct, "gsl::Pointer") {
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
            || type_has_attr(ct, "rust::container")
            || decl.is_some_and(|d| is_std_or_abseil_header(d) && !value_is_stateless(ct))
        {
            let n = ct.num_template_arguments();
            if (0..n.max(0)).any(|i| {
                ct.template_argument_type(i as u32)
                    .is_some_and(|arg| has_raw_ptr(arg, depth + 1, seen))
            }) {
                return true;
            }
            if decl.is_some_and(is_std_or_abseil_header) {
                return false;
            }
        }
        if record_has_owning_contract(ct) || decl.is_some_and(is_std_or_abseil_header) {
            return false;
        }
        ct.fields().into_iter().any(|f| has_raw_ptr(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| has_raw_ptr(b.ty(), depth + 1, seen))
    }
    fn rec(t: Type<'_>, depth: u32, seen: &mut HashSet<String>) -> bool {
        if depth > 16 {
            return false;
        }
        let ct = strip_ref(t).canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, seen);
        }
        if ct.kind() != TK::RECORD {
            return false;
        }
        if type_has_attr(ct, "rust::raw_ptr")
            || type_has_attr(ct, "gsl::Pointer")
            || type_has_attr(ct, "rust::guard")
            || type_has_attr(ct, "rust::lock_guard")
            || type_has_attr(ct, "rust::lock_release")
        {
            return false;
        }
        let decl = type_decl(ct).map(|d| d.definition().unwrap_or(d));
        if let Some(d) = decl {
            let usr = d.usr();
            if !usr.is_empty() && !seen.insert(usr) {
                return false;
            }
        }
        if !record_has_owning_contract(ct)
            && decl.is_some_and(|d| !is_std_or_abseil_header(d) && has_own_custom_dtor(d))
            && has_raw_ptr(ct, 0, &mut HashSet::new())
        {
            return true;
        }
        if type_has_attr(ct, "rust::owns_args")
            || type_has_attr(ct, "rust::container")
            || type_has_attr(ct, "rust::box")
            || type_has_attr(ct, "rust::rc")
            || decl.is_some_and(|d| is_std_or_abseil_header(d) && !value_is_stateless(ct))
        {
            let n = ct.num_template_arguments();
            if (0..n.max(0)).any(|i| {
                ct.template_argument_type(i as u32)
                    .is_some_and(|arg| rec(arg, depth + 1, seen))
            }) {
                return true;
            }
            if decl.is_some_and(is_std_or_abseil_header) {
                return false;
            }
        }
        if decl.is_some_and(is_std_or_abseil_header) || record_has_owning_contract(ct) {
            return false;
        }
        ct.fields().into_iter().any(|f| rec(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| rec(b.ty(), depth + 1, seen))
    }
    without_notes(|| rec(t, 0, &mut HashSet::new()))
}

/// A `rust::guard` record: a view whose destructor ends the access it
/// grants, so a pointer or reference obtained from it borrows the guard
/// object rather than what the guard was taken from.
pub fn is_guard_type(t: Type<'_>) -> bool {
    type_has_attr(strip_ref(t), "rust::guard")
}

pub(super) fn collect_lock_fields_recursive(
    record: Cursor<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
    out: &mut HashSet<String>,
) {
    if depth > 8 {
        return;
    }
    let rec = record.definition().unwrap_or(record);
    let usr = rec.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return;
    }
    for ch in rec.children() {
        if ch.kind() == K::FIELD_DECL && type_has_attr(ch.ty(), "rust::lock") {
            out.insert(ch.spelling());
        } else if ch.kind() == K::CXX_BASE_SPECIFIER {
            if let Some(base_decl) = type_decl(ch.ty()) {
                collect_lock_fields_recursive(base_decl, depth + 1, seen, out);
            }
        }
    }
    for f in rec.ty().fields() {
        if type_has_attr(f.ty(), "rust::lock") {
            out.insert(f.spelling());
        }
    }
    for base in rec.ty().base_classes() {
        if let Some(base_decl) = type_decl(base.ty()) {
            collect_lock_fields_recursive(base_decl, depth + 1, seen, out);
        }
    }
}

pub(super) fn owner_lock_fields(owner: Cursor<'_>) -> HashSet<String> {
    let mut seen = HashSet::new();
    let mut locks = HashSet::new();
    collect_lock_fields_recursive(owner, 0, &mut seen, &mut locks);
    locks
}

pub fn find_owner_field<'tu>(owner: Cursor<'tu>, name: &str) -> Option<Cursor<'tu>> {
    fn rec<'tu>(
        record: Cursor<'tu>,
        name: &str,
        depth: usize,
        seen: &mut HashSet<String>,
    ) -> Option<Cursor<'tu>> {
        if depth > 8 {
            return None;
        }
        let rec_def = record.definition().unwrap_or(record);
        let usr = rec_def.usr();
        if !usr.is_empty() && !seen.insert(usr) {
            return None;
        }
        for ch in rec_def.children() {
            if ch.kind() == K::FIELD_DECL && ch.spelling() == name {
                return Some(ch);
            }
        }
        for f in rec_def.ty().fields() {
            if f.spelling() == name {
                return Some(f);
            }
        }
        for ch in rec_def.children() {
            if ch.kind() == K::CXX_BASE_SPECIFIER {
                if let Some(base_decl) = type_decl(ch.ty()) {
                    if let Some(found) = rec(base_decl, name, depth + 1, seen) {
                        return Some(found);
                    }
                }
            }
        }
        for base in rec_def.ty().base_classes() {
            if let Some(base_decl) = type_decl(base.ty()) {
                if let Some(found) = rec(base_decl, name, depth + 1, seen) {
                    return Some(found);
                }
            }
        }
        None
    }
    rec(owner, name, 0, &mut HashSet::new())
}

fn collect_checker_fields_recursive(
    record: Cursor<'_>,
    depth: usize,
    seen: &mut HashSet<String>,
    out: &mut HashSet<String>,
) {
    if depth > 8 {
        return;
    }
    let rec = record.definition().unwrap_or(record);
    let usr = rec.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return;
    }
    let is_checker = |t: Type<'_>| {
        type_decl(strip_ref(t).canonical()).is_some_and(|d| {
            let sp = d.spelling();
            sp.contains("SequenceChecker") || sp.contains("ThreadChecker")
        })
    };
    for ch in rec.children() {
        if ch.kind() == K::FIELD_DECL && is_checker(ch.ty()) {
            out.insert(ch.spelling());
        } else if ch.kind() == K::CXX_BASE_SPECIFIER {
            if let Some(base_decl) = type_decl(ch.ty()) {
                collect_checker_fields_recursive(base_decl, depth + 1, seen, out);
            }
        }
    }
    for f in rec.ty().fields() {
        if is_checker(f.ty()) {
            out.insert(f.spelling());
        }
    }
    for base in rec.ty().base_classes() {
        if let Some(base_decl) = type_decl(base.ty()) {
            collect_checker_fields_recursive(base_decl, depth + 1, seen, out);
        }
    }
}

fn owner_checker_fields(owner: Cursor<'_>) -> HashSet<String> {
    let mut seen = HashSet::new();
    let mut checkers = HashSet::new();
    collect_checker_fields_recursive(owner, 0, &mut seen, &mut checkers);
    checkers
}

pub fn class_has_lock_field(owner: Cursor<'_>, field_name: &str) -> bool {
    owner_lock_fields(owner).contains(field_name)
}

/// The lock member named by a `GUARDED_BY` / `ABSL_GUARDED_BY` /
/// `PT_GUARDED_BY` attribute on `field`, resolving lock fields declared on
/// `owner` or any of its base classes. Unrecognized non-checker lock names are
/// preserved so access fails closed when the mutex lacks a `rust::lock` contract.
pub fn guarded_by_lock(field: Cursor<'_>) -> Option<String> {
    if !field.children().into_iter().any(|ch| ch.kind() == K::UNEXPOSED_ATTR) {
        return None;
    }
    let name = field.spelling();
    let owner = field.semantic_parent()?;
    let owner = owner.definition().unwrap_or(owner);
    let owner_toks = owner.tokens();
    let mut candidates =
        crate::attrs::extract_field_guarded_by(&owner_toks, &name, field.location().offset);
    if candidates.is_empty() {
        let field_toks = field.tokens();
        candidates =
            crate::attrs::extract_field_guarded_by(&field_toks, &name, field.location().offset);
    }
    let lock_fields = owner_lock_fields(owner);
    if let Some(lock) = candidates.iter().find(|lock| lock_fields.contains(*lock)) {
        return Some(lock.clone());
    }
    if candidates.is_empty() {
        return None;
    }
    let checkers = owner_checker_fields(owner);
    candidates.into_iter().find(|lock| !checkers.contains(lock))
}

/// The lock members a method's `EXCLUSIVE_LOCKS_REQUIRED` /
/// `ABSL_EXCLUSIVE_LOCKS_REQUIRED` / `REQUIRES` names, including locks
/// inherited from base classes and overloaded methods.
pub fn locks_required(method: Cursor<'_>) -> Vec<String> {
    let mut out = Vec::new();
    if !matches!(method.kind(), K::CXX_METHOD | K::CONSTRUCTOR | K::DESTRUCTOR) {
        return out;
    }
    let Some(owner) = owning_class(method) else { return out };
    let owner = owner.definition().unwrap_or(owner);
    let lock_fields = owner_lock_fields(owner);
    let decl = method.canonical();
    let has_attr = method.children().into_iter().any(|ch| ch.kind() == K::UNEXPOSED_ATTR)
        || (decl != method
            && decl.children().into_iter().any(|ch| ch.kind() == K::UNEXPOSED_ATTR));
    if lock_fields.is_empty() && !has_attr {
        return out;
    }
    let name = method.spelling();
    let owner_toks = owner.tokens();
    let mut raw = crate::attrs::extract_method_locks_required(
        &decl.tokens(),
        &owner_toks,
        &name,
        decl.location().offset,
    );
    if method != decl {
        let def_locks = crate::attrs::extract_method_locks_required(
            &method.tokens(),
            &[],
            &name,
            method.location().offset,
        );
        for l in def_locks {
            if !raw.contains(&l) {
                raw.push(l);
            }
        }
    }
    let checkers = if raw.is_empty() {
        HashSet::new()
    } else {
        owner_checker_fields(owner)
    };
    for l in raw.into_iter().chain(
        crate::chrome::builtin_locks_required(method).iter().map(|s| (*s).to_string()),
    ) {
        if (lock_fields.contains(&l) || (!checkers.contains(&l) && has_attr)) && !out.contains(&l) {
            out.push(l);
        }
    }
    out
}

/// A member call on a `rust::weak` value that yields a pointer or reference
/// to the pointee (`get()`, `operator->`, `operator*`): resolved for this
/// use only, with nothing keeping the pointee alive afterwards.
pub fn is_weak_resolution(call: Cursor<'_>) -> bool {
    let Some(r) = call.referenced() else {
        return false;
    };
    r.kind() == K::CXX_METHOD
        && decl_has_attr(owning_class(r), "rust::weak")
        && matches!(
            r.result_type().canonical().kind(),
            TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
        )
}

/// The receiver expression and the arguments of `call`, for a rule that
/// looks at what is evaluated between two of them.
pub fn call_receiver_and_args<'tu>(call: Cursor<'tu>) -> (Option<Cursor<'tu>>, Vec<Cursor<'tu>>) {
    let parts = call_parts(call);
    (parts.receiver, parts.args)
}

/// The `rust::rc` handle (`scoped_refptr<T>`) a receiver or pointer value
/// is read through: `h->`, `*h`, `h.get()` on a handle, or a local pointer
/// or reference initialized from one of those. The handle is named by the
/// field, local or parameter it is, or by the call that returned it, with
/// the pointee's record.
pub fn shared_owner_handle<'tu>(expr: Cursor<'tu>) -> Option<(String, Cursor<'tu>)> {
    let e = strip_implicit(expr);
    match e.kind() {
        K::CALL_EXPR => {
            let callee = e.referenced()?;
            if !matches!(callee.spelling().as_str(), "operator->" | "operator*" | "get") {
                return None;
            }
            let handle = strip_implicit(call_parts(e).receiver?);
            let ht = strip_ref(handle.ty());
            if !type_has_attr(ht, "rust::rc") || ht.canonical().kind() == TK::POINTER {
                return None;
            }
            let pointee = pointee_decl(ht)?;
            handle_name(handle).map(|n| (n, pointee))
        }
        K::UNARY_OPERATOR | K::PAREN_EXPR => e.children().first().and_then(|c| shared_owner_handle(*c)),
        K::DECL_REF_EXPR => {
            let d = e.referenced()?;
            if d.kind() != K::VAR_DECL || !matches!(d.ty().canonical().kind(), TK::POINTER | TK::LVALUEREFERENCE) {
                return None;
            }
            let init = d.children().into_iter().filter(|c| c.kind() != K::TYPE_REF).last()?;
            shared_owner_handle(init)
        }
        _ => None,
    }
}

/// The name of a handle expression: the field, local or parameter it is,
/// or `<callee>()` for a temporary a call returned.
pub(super) fn handle_name(handle: Cursor<'_>) -> Option<String> {
    let h = strip_implicit(handle);
    match h.kind() {
        K::MEMBER_REF_EXPR | K::DECL_REF_EXPR => h
            .referenced()
            .filter(|d| matches!(d.kind(), K::FIELD_DECL | K::VAR_DECL | K::PARM_DECL))
            .map(|d| d.spelling()),
        K::CALL_EXPR => h.referenced().map(|c| format!("{}()", qualified_name(c))),
        _ => None,
    }
}

/// A non-const method call whose receiver is read through a shared owner:
/// the exclusive access the translation gives the receiver rests on no
/// other holder of the handle using the pointee at the same time. Returns
/// `<handle>(<pointee>):atomic` when the count is `rust::rc_atomic` (other
/// holders may be on other threads) or `:sequence` otherwise.
pub fn shared_owner_mutable_access(call: Cursor<'_>) -> Option<String> {
    let callee = call.referenced()?;

    if callee.kind() != K::CXX_METHOD || callee.is_const_method() || callee.is_static_method() {
        return None;
    }
    if matches!(callee.spelling().as_str(), "operator->" | "operator*" | "get") {
        return None;
    }
    let recv = call_parts(call).receiver?;
    let (handle, pointee) = shared_owner_handle(recv)?;
    let count = if type_has_attr(pointee.ty(), "rust::rc_atomic") { "atomic" } else { "sequence" };
    Some(format!("{handle}({}):{count}", qualified_name(pointee)))
}

/// A write to a field of a pointee reached through a shared owner
/// (`h->count_ = v`, `h->items_.push_back(..)`), named like
/// `shared_owner_mutable_access`.
pub fn shared_owner_field_write(member: Cursor<'_>, parents: &Parents<'_>) -> Option<String> {
    let base = *member.children().first()?;
    let (handle, pointee) = shared_owner_handle(base)?;
    if !member_or_deref_mutates(member, parents) {
        return None;
    }
    let count = if type_has_attr(pointee.ty(), "rust::rc_atomic") { "atomic" } else { "sequence" };
    Some(format!("{handle}({}):{count}", qualified_name(pointee)))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntroducerEntry {
    Default,
    This,
    Named { by_ref: bool, name: String, init_tokens: Vec<String> },
}

/// Parsed from the tokens of the introducer; an init-capture's initializer is
/// skipped by bracket depth, so an entry is never invented from inside one.
pub fn lambda_introducer(lambda: Cursor<'_>) -> Option<Vec<IntroducerEntry>> {
    let toks = lambda.tokens();
    if toks.first().map(|t| t.spelling.as_str()) != Some("[") {
        return None;
    }
    let mut entries = Vec::new();
    let mut depth = 0usize;
    let mut item: Vec<&str> = Vec::new();
    let close = |item: &mut Vec<&str>, entries: &mut Vec<IntroducerEntry>| {
        let entry = match item.as_slice() {
            [] => return,
            ["="] | ["&"] => IntroducerEntry::Default,
            ["this"] | ["*", "this"] => IntroducerEntry::This,
            ["&", name, rest @ ..] => IntroducerEntry::Named {
                by_ref: true,
                name: (*name).to_string(),
                init_tokens: rest.iter().map(|s| (*s).to_string()).collect(),
            },
            [name, rest @ ..] => IntroducerEntry::Named {
                by_ref: false,
                name: (*name).to_string(),
                init_tokens: rest.iter().map(|s| (*s).to_string()).collect(),
            },
        };
        entries.push(entry);
        item.clear();
    };
    for t in toks.iter().skip(1) {
        match t.spelling.as_str() {
            "]" if depth == 0 => {
                close(&mut item, &mut entries);
                return Some(entries);
            }
            "," if depth == 0 => {
                close(&mut item, &mut entries);
            }
            s => {
                if matches!(s, "(" | "[" | "{") {
                    depth += 1;
                } else if matches!(s, ")" | "]" | "}") {
                    depth = depth.checked_sub(1)?;
                }
                item.push(s);
            }
        }
    }
    None
}

pub fn lambda_captures_by_ref(lambda: Cursor<'_>, var_ty: Type<'_>) -> bool {
    let want = crate::symbols::nominal_type_name(strip_ref(var_ty));
    lambda.ty().fields().into_iter().any(|f| {
        let ft = f.ty();
        matches!(ft.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            && crate::symbols::nominal_type_name(strip_ref(ft)) == want
    })
}

pub fn lambda_captures_decl_by_ref(lambda: Cursor<'_>, decl: Cursor<'_>) -> bool {
    let name = decl.spelling();
    if let Some(entries) = lambda_introducer(lambda) {
        if entries.iter().any(|e| match e {
            IntroducerEntry::Named { by_ref: true, name: n, init_tokens } => {
                *n == name || init_tokens.iter().any(|tok| tok == &name)
            }
            _ => false,
        }) {
            return true;
        }
        if entries.iter().any(|e| {
            matches!(
                e,
                IntroducerEntry::Named { by_ref: false, name: n, init_tokens }
                    if *n == name && init_tokens.is_empty()
            )
        }) {
            return false;
        }
        if entries.iter().any(|e| matches!(e, IntroducerEntry::Default)) {
            let toks = lambda.tokens();
            if toks.get(1).map(|t| t.spelling.as_str()) == Some("&")
                && toks.get(2).is_some_and(|t| matches!(t.spelling.as_str(), "]" | ","))
            {
                return true;
            }
            if toks.get(1).map(|t| t.spelling.as_str()) == Some("=") {
                return false;
            }
        }
    }
    lambda_captures_by_ref(lambda, decl.ty())
}

fn lvalue_may_name_var(expr: Cursor<'_>, v_usr: &str, descend_members: bool) -> bool {
    let e = strip_implicit(expr);
    match e.kind() {
        K::DECL_REF_EXPR => e.referenced().is_some_and(|r| r.usr() == v_usr),
        K::CONDITIONAL_OPERATOR => {
            e.children().iter().skip(1).any(|&c| lvalue_may_name_var(c, v_usr, descend_members))
        }
        K::BINARY_OPERATOR => {
            let ch = e.children();
            let op = e.binary_operator_spelling();
            if op == "," {
                ch.last().is_some_and(|&rhs| lvalue_may_name_var(rhs, v_usr, descend_members))
            } else if ASSIGN_TOKENS.contains(&op.as_str()) {
                ch.first().is_some_and(|&lhs| lvalue_may_name_var(lhs, v_usr, descend_members))
            } else {
                false
            }
        }
        K::COMPOUND_ASSIGN_OPERATOR => {
            e.children().first().is_some_and(|&lhs| lvalue_may_name_var(lhs, v_usr, descend_members))
        }
        K::UNARY_OPERATOR if matches!(e.unary_operator_spelling().as_str(), "++" | "--") => {
            e.children().first().is_some_and(|&op| lvalue_may_name_var(op, v_usr, descend_members))
        }
        K::UNARY_OPERATOR if e.unary_operator_spelling() == "*" => {
            // `*p` names the pointee rather than pointer `p`, while `*(&p)`
            // or `*(flag ? &p : &q)` aliases `p` itself.
            let inner = e.children().first().copied().map(strip_implicit);
            inner.is_some_and(|op| {
                op.kind() != K::DECL_REF_EXPR
                    && op.walk().into_iter().any(|sub| {
                        sub.kind() == K::DECL_REF_EXPR
                            && sub.referenced().is_some_and(|r| r.usr() == v_usr)
                    })
            })
        }
        k if is_cast_kind(k) || k == K::CXX_DYNAMIC_CAST_EXPR => {
            e.children().last().is_some_and(|&inner| lvalue_may_name_var(inner, v_usr, descend_members))
        }
        K::MEMBER_REF_EXPR if descend_members => {
            e.children().first().is_some_and(|&base| lvalue_may_name_var(base, v_usr, descend_members))
        }
        K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
            e.children().iter().any(|&elem| lvalue_may_name_var(elem, v_usr, descend_members))
        }
        K::CALL_EXPR => {
            call_parts(e).args.iter().any(|&a| lvalue_may_name_var(a, v_usr, descend_members))
        }
        _ => false,
    }
}

fn type_has_non_const_ref_field(t: Type<'_>) -> bool {
    fn rec(t: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 32 {
            return true;
        }
        let ct = t.canonical();
        if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            && !is_const_type(ct.pointee())
        {
            return true;
        }
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, seen);
        }
        if ct.kind() != TK::RECORD {
            return false;
        }
        if let Some(decl) = type_decl(ct) {
            if decl.spelling() == "reference_wrapper"
                && ct.template_argument_type(0).is_some_and(|a| !is_const_type(a))
            {
                return true;
            }
            let d = decl.definition().unwrap_or(decl);
            let usr = d.usr();
            if !usr.is_empty() && !seen.insert(usr) {
                return false;
            }
        }
        let field_is_non_const_ref = |ft: Type<'_>, seen: &mut HashSet<String>| {
            let fc = ft.canonical();
            (matches!(fc.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                && !is_const_type(fc.pointee()))
                || (!is_pointer_like(fc) && rec(fc, depth + 1, seen))
        };
        let fields = ct.fields();
        if fields.iter().any(|f| field_is_non_const_ref(f.ty(), seen)) {
            return true;
        }
        let bases = ct.base_classes();
        if bases.iter().any(|b| rec(b.ty(), depth + 1, seen)) {
            return true;
        }
        if fields.is_empty() && bases.is_empty() {
            if let Some(decl) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) {
                return decl.children().into_iter().any(|ch| match ch.kind() {
                    K::FIELD_DECL => field_is_non_const_ref(ch.ty(), seen),
                    K::CXX_BASE_SPECIFIER => rec(ch.ty(), depth + 1, seen),
                    _ => false,
                });
            }
        }
        false
    }
    rec(t, 0, &mut HashSet::new())
}

fn strip_proto_noexcept(spelling: &str) -> &str {
    let s = spelling.trim_end();
    if let Some(prefix) = s.strip_suffix(" noexcept") {
        return prefix.trim_end();
    }
    if let Some(idx) = s.rfind(" noexcept(") {
        if s.ends_with(')') {
            return s[..idx].trim_end();
        }
    }
    s
}

/// Whether converting `src` to `dst` strips `const` at any nested pointer,
/// member-pointer, or array level (including array-to-pointer decay and
/// pointer-to-member-function cv-qualifier changes, while allowing `noexcept`
/// removal on member function pointers).
pub fn type_cast_strips_const(mut s: Type<'_>, mut d: Type<'_>) -> bool {
    loop {
        let sc = s.canonical();
        let dc = d.canonical();
        if matches!(sc.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY)
            && dc.kind() == TK::POINTER
        {
            let sp = sc.array_element_type();
            let dp = dc.pointee();
            if (sc.is_const_qualified() || sp.is_const_qualified()) && !dp.is_const_qualified() {
                return true;
            }
            s = sp;
            d = dp;
        } else if matches!(sc.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY)
            && matches!(dc.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY)
        {
            let sp = sc.array_element_type();
            let dp = dc.array_element_type();
            if (sc.is_const_qualified() || sp.is_const_qualified())
                && !(dc.is_const_qualified() || dp.is_const_qualified())
            {
                return true;
            }
            s = sp;
            d = dp;
        } else if (sc.kind() == TK::POINTER && dc.kind() == TK::POINTER)
            || (sc.kind() == TK::MEMBERPOINTER && dc.kind() == TK::MEMBERPOINTER)
        {
            let sp = sc.pointee();
            let dp = dc.pointee();
            if sp.is_const_qualified() && !dp.is_const_qualified() {
                return true;
            }
            if sc.kind() == TK::MEMBERPOINTER
                && sp.canonical().kind() == TK::FUNCTIONPROTO
                && dp.canonical().kind() == TK::FUNCTIONPROTO
                && strip_proto_noexcept(&sp.canonical().spelling())
                    != strip_proto_noexcept(&dp.canonical().spelling())
            {
                return true;
            }
            s = sp;
            d = dp;
        } else {
            break;
        }
    }
    false
}

/// Whether a C-style or functional cast expression strips `const` from a
/// reference target (`(T&)cr`, `(RefTypedef)cr`, `RefTypedef(cr)`,
/// `(decltype(x))cr`, `(RefAlias<T>)cr`, macro-expanded casts), pointer
/// pointee (`(T*)cp`), array decay (`(int*)a`, `(char*)"hello"`), or
/// pointer-to-member-function qualifier. Plain by-value casts like
/// `(int)const_x` and `(void)cr` return `false` because Clang lowers by-value
/// reads via an unqualified `LValueToRValue` or constructor sub-expression.
pub fn cstyle_cast_strips_const(node: Cursor<'_>) -> bool {
    let is_cstyle = node.kind() == K::CSTYLE_CAST_EXPR;
    let is_func_cast = node.kind() == K::CXX_FUNCTIONAL_CAST_EXPR && node.referenced().is_none();
    if !is_cstyle && !is_func_cast {
        return false;
    }
    if node.ty().canonical().kind() == TK::VOID {
        return false;
    }
    let raw_children = node.children();
    let Some(&sub) = raw_children.last() else {
        return false;
    };
    let s_raw = strip_ref(sub.ty());
    let d_raw = strip_ref(node.ty());
    if s_raw.is_const_qualified() && !d_raw.is_const_qualified() {
        return true;
    }
    // Look through Clang's `part_of_explicit_cast` `ImplicitCastExpr` nodes
    // (`<BitCast>` to `void*`, `<DerivedToBase>` on pointers/references).
    let orig = strip_implicit(sub);
    let s = strip_ref(orig.ty());
    let d = d_raw;
    if s.canonical().kind() == TK::RECORD
        && d.canonical().kind() == TK::RECORD
        && s.is_const_qualified()
        && !d.is_const_qualified()
        && type_decl(s.canonical()).map(|x| x.usr()) != type_decl(d.canonical()).map(|x| x.usr())
    {
        return true;
    }
    type_cast_strips_const(s, d)
}

pub fn reinterpret_cast_strips_const(node: Cursor<'_>) -> bool {
    if node.kind() != K::CXX_REINTERPRET_CAST_EXPR {
        return false;
    }
    let raw_children = node.children();
    let Some(&sub) = raw_children.last() else {
        return false;
    };
    let s = strip_ref(strip_implicit(sub).ty());
    let d = strip_ref(node.ty());
    type_cast_strips_const(s, d)
}

pub fn is_std_ranges_cpo(callee: Cursor<'_>, cls: Option<Cursor<'_>>) -> bool {
    callee.is_in_system_header()
        && callee.spelling() == "operator()"
        && cls.is_some_and(|c| {
            let ns = qualified_namespaces(c);
            ns.last().map(String::as_str) == Some("std") && ns.iter().any(|s| s == "ranges")
        })
}

pub fn is_readonly_std_ranges_cpo(callee: Cursor<'_>, cls: Option<Cursor<'_>>) -> bool {
    is_std_ranges_cpo(callee, cls)
        && cls.is_some_and(|c| {
            let qn = qualified_name(c);
            qn.contains("find")
                || qn.contains("bound")
                || qn.contains("element")
                || qn.contains("search")
                || qn.contains("mismatch")
                || qn.contains("partition_point")
                || qn.contains("sorted_until")
                || qn.contains("heap_until")
                || qn.contains("begin")
                || qn.contains("end")
                || qn.contains("data")
        })
}

/// Whether a C-style or functional cast performs a `reinterpret_cast`-style
/// pointer/integer or cross-kind pointer reinterpretation.
pub fn cstyle_cast_is_reinterpret(node: Cursor<'_>) -> bool {
    let is_cstyle = node.kind() == K::CSTYLE_CAST_EXPR;
    let is_func_cast = node.kind() == K::CXX_FUNCTIONAL_CAST_EXPR && node.referenced().is_none();
    if !is_cstyle && !is_func_cast {
        return false;
    }
    let dc = strip_ref(node.ty()).canonical();
    if dc.kind() == TK::VOID {
        return false;
    }
    let raw_children = node.children();
    let Some(&sub) = raw_children.last() else {
        return false;
    };
    let sc = strip_ref(sub.ty()).canonical();
    let is_int = |k: TK| {
        matches!(
            k,
            TK::CHAR_U
                | TK::UCHAR
                | TK::CHAR16
                | TK::CHAR32
                | TK::USHORT
                | TK::UINT
                | TK::ULONG
                | TK::ULONGLONG
                | TK::UINT128
                | TK::CHAR_S
                | TK::SCHAR
                | TK::WCHAR
                | TK::SHORT
                | TK::INT
                | TK::LONG
                | TK::LONGLONG
                | TK::INT128
        )
    };
    let is_null_lit = || {
        let s = strip_implicit(sub);
        s.kind() == K::INTEGER_LITERAL
            && matches!(s.evaluate(), Some(EvalVal::Int(0) | EvalVal::Uint(0)))
    };
    (sc.kind() == TK::POINTER && is_int(dc.kind()))
        || (is_int(sc.kind()) && dc.kind() == TK::POINTER && !is_null_lit())
        || (sc.kind() == TK::POINTER
            && dc.kind() == TK::POINTER
            && sc.pointee().canonical().kind() != TK::VOID
            && dc.pointee().canonical().kind() != TK::VOID
            && sc.pointee().canonical().kind() != dc.pointee().canonical().kind())
}

pub fn lambda_var_ref_names(lambda: Cursor<'_>) -> HashSet<String> {
    lambda
        .children()
        .into_iter()
        .filter(|c| matches!(c.kind(), K::VARIABLE_REF | K::VAR_DECL))
        .filter_map(|c| {
            c.referenced()
                .map(|r| r.spelling())
                .filter(|s| !s.is_empty())
                .or_else(|| {
                    let sp = c.spelling();
                    (!sp.is_empty()).then_some(sp)
                })
        })
        .collect()
}

pub fn lambda_has_capture_children(lam: Cursor<'_>) -> bool {
    lam.children().into_iter().any(|c| {
        !(matches!(
            c.kind(),
            K::COMPOUND_STMT
                | K::PARM_DECL
                | K::TYPE_REF
                | K::TEMPLATE_REF
                | K::NAMESPACE_REF
        ) || c.kind().is_attribute())
    })
}

/// Whether `lam` has an init-capture or macro-expanded capture entry whose
/// initializer libclang hides from `walk()` and that is not a trivial copy or
/// `std::move(id)` / `base::WrapRefCounted(this)`.
pub fn lambda_has_nontrivial_init_capture(lam: Cursor<'_>) -> bool {
    let Some(entries) = lambda_introducer(lam) else {
        // Cross-file macro expansions (such as Chromium's `CHECK`/`DCHECK`
        // `[&]() { ... }()`) yield no tokens from `clang_tokenize`. Libclang
        // still emits `VARIABLE_REF` or expression children for explicit,
        // init, or by-value captures; a lambda without them is `[]`, `[&]`,
        // or `[this]`, whose body is walked normally.
        return lambda_has_capture_children(lam);
    };
    let var_refs = lambda_var_ref_names(lam);
    entries.iter().any(|e| match e {
        IntroducerEntry::Named { name, init_tokens, .. } => {
            if !var_refs.contains(name) {
                return true;
            }
            if init_tokens.is_empty() {
                false
            } else {
                let toks: Vec<&str> = init_tokens.iter().map(String::as_str).collect();
                let is_ident = |s: &str| {
                    !s.is_empty()
                        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        && !s.chars().next().unwrap().is_ascii_digit()
                };
                !matches!(
                    toks.as_slice(),
                    ["=", id]
                        | ["(", id, ")"]
                        | ["{", id, "}"]
                        | ["=", "this", "->", id]
                        | ["(", "this", "->", id, ")"]
                        | ["{", "this", "->", id, "}"]
                        if is_ident(id)
                ) && !matches!(
                    toks.as_slice(),
                    ["=", "std", "::", "move", "(", id, ")"] if is_ident(id)
                ) && !matches!(
                    toks.as_slice(),
                    ["=", "base", "::", "WrapRefCounted", "(", "this", ")"]
                )
            }
        }
        _ => false,
    })
}

fn lazy_closure_has_ref_field(lambda: Cursor<'_>) -> bool {
    lambda
        .ty()
        .fields()
        .into_iter()
        .any(|f| type_has_non_const_ref_field(f.ty()))
}

pub fn var_is_reassigned(v: Cursor<'_>) -> bool {
    var_is_reassigned_inner(v, v.ty().canonical().kind() != TK::POINTER)
}

fn var_is_reassigned_inner(v: Cursor<'_>, descend_members: bool) -> bool {
    let Some(parent) = v.semantic_parent() else { return true };
    let v_usr = v.usr();
    let v_is_ptr = v.ty().canonical().kind() == TK::POINTER;
    parent.walk().into_iter().any(|n| match n.kind() {
        K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR => {
            if n.kind() == K::CXX_FUNCTIONAL_CAST_EXPR
                && (cstyle_cast_strips_const(n) || cstyle_cast_is_reinterpret(n))
            {
                return true;
            }
            if n.referenced().is_none()
                && n.walk().into_iter().any(|sub| {
                    sub.kind() == K::BINARY_OPERATOR
                        && matches!(sub.binary_operator_spelling().as_str(), ".*" | "->*")
                        && sub
                            .children()
                            .first()
                            .is_some_and(|&recv| lvalue_may_name_var(recv, &v_usr, descend_members))
                })
            {
                return true;
            }
            let parts = call_parts(n);
            let non_const_method_on_v = !v_is_ptr
                && n.referenced().is_some_and(|r| {
                    r.kind() == K::DESTRUCTOR || (r.kind() == K::CXX_METHOD && !r.is_const_method())
                })
                && (parts
                    .receiver
                    .is_some_and(|recv| lvalue_may_name_var(recv, &v_usr, descend_members))
                    || n.referenced().is_some_and(|r| r.kind() == K::DESTRUCTOR)
                        && n.children().first().is_some_and(|&c| {
                            strip_implicit(c)
                                .children()
                                .first()
                                .is_some_and(|&recv| lvalue_may_name_var(recv, &v_usr, descend_members))
                        }));
            if non_const_method_on_v {
                return true;
            }
            if n.referenced().is_some_and(|c| {
                c.spelling() == "addressof" && qualified_namespaces(c) == ["std"]
            }) && parts
                .args
                .iter()
                .any(|&arg| lvalue_may_name_var(arg, &v_usr, descend_members))
            {
                return true;
            }
            // Passing `v` (directly or through a compound lvalue like `flag ? v : q`)
            // to a non-const reference parameter can mutate `v`.
            let callee_params = n.referenced().map(|c| c.arguments()).unwrap_or_default();
            parts.args.iter().enumerate().any(|(idx, &arg)| {
                if !lvalue_may_name_var(arg, &v_usr, descend_members) {
                    return false;
                }
                match callee_params.get(idx) {
                    Some(param) => {
                        let pk = param.ty().canonical();
                        matches!(pk.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                            && !is_const_type(pk.pointee())
                    }
                    // Unmatched/variadic argument: fail closed.
                    None => true,
                }
            })
        }
        K::VAR_DECL if n.usr() != v_usr => {
            type_has_non_const_ref_field(n.ty())
                && n.children()
                    .into_iter()
                    .filter(|c| {
                        !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !c.kind().is_attribute()
                    })
                    .any(|init| {
                        lvalue_may_name_var(init, &v_usr, descend_members)
                            || (init.kind() == K::UNEXPOSED_EXPR
                                && init
                                    .children()
                                    .iter()
                                    .any(|&ch| lvalue_may_name_var(ch, &v_usr, descend_members)))
                    })
        }
        K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
            type_has_non_const_ref_field(n.ty())
                && n.children()
                    .iter()
                    .any(|&elem| lvalue_may_name_var(elem, &v_usr, descend_members))
        }
        // Fallback for any aggregate initializer libclang exposes as `UNEXPOSED_EXPR`.
        K::UNEXPOSED_EXPR => {
            type_has_non_const_ref_field(n.ty())
                && n.children()
                    .iter()
                    .any(|&elem| lvalue_may_name_var(elem, &v_usr, descend_members))
        }
        K::LAMBDA_EXPR => {
            let mentions_v = n.walk().into_iter().any(|sub| {
                matches!(sub.kind(), K::VARIABLE_REF | K::DECL_REF_EXPR)
                    && sub.referenced().is_some_and(|r| r.usr() == v_usr)
            });
            // libclang does not expose lambda init-capture initializers as
            // child cursors in `n.walk()`. Fail closed if introducer parsing
            // fails or if `v` appears in any introducer entry other than a
            // plain by-value capture (`[v]`) or trivial by-value init-capture
            // (`[alias = v]` / `[alias(v)]` / `[alias{v}]`) without ref fields.
            let Some(entries) = lambda_introducer(n) else {
                return lambda_has_capture_children(n)
                    || (mentions_v && lambda_captures_decl_by_ref(n, v));
            };
            let v_name = v.spelling();
            let closure_has_ref_field = lazy_closure_has_ref_field(n);
            let var_refs = if closure_has_ref_field {
                lambda_var_ref_names(n)
            } else {
                HashSet::new()
            };
            let introducer_may_alias = entries.iter().any(|e| match e {
                IntroducerEntry::Named { by_ref, name, init_tokens } => {
                    // When the closure has a reference field, any macro token
                    // or init-capture not matched by a plain `VARIABLE_REF`
                    // could alias `v` (e.g. `#define CAPTURE_REF &alias = p`).
                    if closure_has_ref_field
                        && (!init_tokens.is_empty() || !var_refs.contains(name))
                    {
                        return true;
                    }
                    let in_init = init_tokens.iter().any(|tok| tok == &v_name);
                    if !in_init && *name != v_name {
                        return false;
                    }
                    if *by_ref {
                        return true;
                    }
                    if init_tokens.is_empty() && *name == v_name {
                        return false;
                    }
                    if !in_init {
                        return false;
                    }
                    if closure_has_ref_field {
                        return true;
                    }
                    let toks: Vec<&str> = init_tokens.iter().map(String::as_str).collect();
                    !matches!(
                        toks.as_slice(),
                        ["=", t] | ["(", t, ")"] | ["{", t, "}"] if *t == v_name
                    )
                }
                _ => false,
            });
            introducer_may_alias || (mentions_v && lambda_captures_decl_by_ref(n, v))
        }
        K::CXX_CONST_CAST_EXPR | K::CXX_REINTERPRET_CAST_EXPR => true,
        K::CSTYLE_CAST_EXPR => cstyle_cast_strips_const(n) || cstyle_cast_is_reinterpret(n),
        K::CXX_DELETE_EXPR => {
            n.children().iter().any(|&c| lvalue_may_name_var(c, &v_usr, descend_members))
        }
        K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && lvalue_may_name_var(ch[0], &v_usr, descend_members)
                && ASSIGN_TOKENS.contains(&n.binary_operator_spelling().as_str())
        }
        K::UNARY_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && lvalue_may_name_var(ch[0], &v_usr, descend_members)
                && matches!(n.unary_operator_spelling().as_str(), "++" | "--" | "&")
        }
        _ => false,
    })
}

pub(super) fn is_current_sequence_expr(expr: Cursor<'_>) -> bool {
    let mut e = strip_implicit(expr);
    if e.kind() == K::CALL_EXPR
        && e.referenced().is_some_and(|r| r.kind() == K::CONSTRUCTOR)
        && e.children().len() == 1
    {
        e = strip_implicit(e.children()[0]);
    }
    if e.kind() == K::CALL_EXPR && decl_has_attr(e.referenced(), "rust::current_sequence") {
        return true;
    }
    if e.kind() == K::DECL_REF_EXPR {
        if let Some(v) = e.referenced().filter(|r| {
            r.kind() == K::VAR_DECL
                && r.storage_class() != StorageClass::STATIC
                && !r.is_thread_local()
                && !var_is_reassigned(*r)
        }) {
            let init = v
                .children()
                .into_iter()
                .filter(|c| {
                    !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                        && !c.kind().is_attribute()
                })
                .last();
            if let Some(i) = init {
                return is_current_sequence_expr(i);
            }
        }
    }
    false
}

/// Whether a receiver is read, through `->`, `*` or `get()`, from the
/// result of a `rust::current_sequence` getter: the task runner of the
/// sequence the enclosing function runs on.
pub fn receiver_is_current_sequence(recv: Cursor<'_>) -> bool {
    let e = strip_implicit(recv);
    if is_current_sequence_expr(e) {
        return true;
    }
    if e.kind() != K::CALL_EXPR {
        return false;
    }
    let Some(callee) = e.referenced() else { return false };
    if !matches!(callee.spelling().as_str(), "operator->" | "operator*" | "get") {
        return false;
    }
    let Some(handle) = call_parts(e).receiver else { return false };
    is_current_sequence_expr(handle)
}

pub enum ManualLockTransition {
    Field(String),
    Unresolved,
}

fn classify_lock_target(expr: Cursor<'_>, owner: Option<Cursor<'_>>) -> Option<ManualLockTransition> {
    let mut clean = strip_implicit(expr);
    if clean.kind() == K::UNARY_OPERATOR && clean.unary_operator_spelling() == "&" {
        let ch = clean.children();
        if ch.len() == 1 {
            clean = strip_implicit(ch[0]);
        }
    }
    if let Some(f) = own_field_ref(clean, owner).or_else(|| {
        clean
            .referenced()
            .filter(|r| r.kind() == K::FIELD_DECL && clean.kind() == K::MEMBER_REF_EXPR)
    }) {
        return Some(ManualLockTransition::Field(f.spelling()));
    }
    let is_local_value_lock = clean.kind() == K::DECL_REF_EXPR
        && clean.referenced().is_some_and(|r| {
            r.kind() == K::VAR_DECL
                && r.storage_class() != StorageClass::STATIC
                && !matches!(
                    r.ty().canonical().kind(),
                    TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                )
        });
    if is_local_value_lock {
        None
    } else {
        Some(ManualLockTransition::Unresolved)
    }
}

/// Whether `call` constructs a `rust::lock_guard` with a 2nd+ argument that
/// may adopt, defer, or try-lock rather than unconditionally acquiring the
/// lock (e.g. `AutoLock(lock, AlreadyAcquired)`, `AdoptTag`, `std::adopt_lock`).
/// Only known acquiring-mode 2nd+ arguments (`base::subtle::LockTracking`,
/// `absl::Condition`, `base::Location`) are allowed.
pub fn is_guard_over_acquired_lock(call: Cursor<'_>) -> bool {
    let Some(ctor) = call.referenced() else {
        return false;
    };
    let cls = owning_class(ctor);
    if ctor.kind() != K::CONSTRUCTOR || !decl_has_attr(cls, "rust::lock_guard") {
        return false;
    }
    call_args(call).into_iter().skip(1).any(|a| {
        let Some(d) = type_decl(strip_ref(a.ty()).canonical()) else {
            return true;
        };
        let qn = canonical_qualified_name(d);
        !matches!(
            qn.as_str(),
            "base::subtle::LockTracking" | "absl::Condition" | "base::Location"
        )
    })
}

/// Whether `var_decl` is referenced anywhere inside `fn_cursor`.
pub fn var_is_referenced_outside_init(fn_cursor: Cursor<'_>, var_decl: Cursor<'_>) -> bool {
    let u = var_decl.usr();
    if u.is_empty() {
        return true;
    }
    fn_cursor.walk().into_iter().any(|n| {
        matches!(n.kind(), K::DECL_REF_EXPR | K::VARIABLE_REF)
            && n.referenced().is_some_and(|r| r.usr() == u)
    })
}

/// Whether `t` is a reference or pointer chain (of any depth) to a non-`const`
/// pointee (e.g. `Mutex&`, `Mutex*`, `void*`, `void* const&`, `Mutex**`).
fn param_allows_non_const_mutation(t: Type<'_>) -> bool {
    let mut cur = t.canonical();
    let mut peeled = false;
    for _ in 0..8 {
        match cur.kind() {
            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER => {
                peeled = true;
                cur = cur.pointee().canonical();
            }
            _ => break,
        }
    }
    peeled && !is_const_type(cur)
}

/// Whether `t` is (or points/refers to) a `rust::lock` at any pointer depth.
fn is_lock_or_lock_ptr(t: Type<'_>) -> bool {
    let mut cur = strip_ref(t).canonical();
    if type_has_attr(cur, "rust::lock") {
        return true;
    }
    for _ in 0..8 {
        if is_pointer_like(cur) {
            cur = cur.pointee().canonical();
            if type_has_attr(cur, "rust::lock") {
                return true;
            }
        } else {
            break;
        }
    }
    false
}

fn body_is_side_effect_free(def: Cursor<'_>) -> bool {
    !def.walk().into_iter().any(|sub| {
        matches!(
            sub.kind(),
            K::CALL_EXPR
                | K::CXX_DELETE_EXPR
                | K::CXX_NEW_EXPR
                | K::CXX_TEMPORARY_OBJECT_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR
                | K::COMPOUND_ASSIGN_OPERATOR
        ) || (sub.kind() == K::BINARY_OPERATOR
            && ASSIGN_TOKENS.contains(&sub.binary_operator_spelling().as_str()))
            || (sub.kind() == K::UNARY_OPERATOR
                && matches!(sub.unary_operator_spelling().as_str(), "++" | "--"))
    })
}

fn bool_conversion_is_pure(callee: Cursor<'_>) -> bool {
    if callee.kind() != K::CONVERSION_FUNCTION
        || callee.result_type().canonical().kind() != TK::BOOL
    {
        return false;
    }
    if is_std_or_abseil_header(callee)
        || owning_class(callee).is_some_and(|c| !crate::chrome::builtin_decl_contracts(c).is_empty())
    {
        return true;
    }
    callee
        .definition()
        .filter(|d| d.is_definition())
        .is_some_and(body_is_side_effect_free)
}

fn smart_ptr_deref_is_pure(callee: Cursor<'_>) -> bool {
    if !matches!(callee.spelling().as_str(), "operator->" | "operator*") {
        return false;
    }
    if is_std_or_abseil_header(callee)
        || owning_class(callee).is_some_and(|c| !crate::chrome::builtin_decl_contracts(c).is_empty())
    {
        return true;
    }
    callee
        .definition()
        .filter(|d| d.is_definition())
        .is_some_and(body_is_side_effect_free)
}

fn ptr_expr_is_boolean_null_test(expr: Cursor<'_>, parents: &Parents<'_>) -> bool {
    let mut cur = expr;
    while let Some(p) = parent_of(parents, cur) {
        if matches!(p.kind(), K::UNEXPOSED_EXPR | K::PAREN_EXPR) {
            if p.ty().canonical().kind() == TK::BOOL {
                return true;
            }
            cur = p;
            continue;
        }
        break;
    }
    let Some(up) = strip_up(parents, expr) else {
        return false;
    };
    (up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "!")
        || (up.kind() == K::CXX_STATIC_CAST_EXPR && up.ty().canonical().kind() == TK::BOOL)
        || (up.kind() == K::BINARY_OPERATOR
            && matches!(up.binary_operator_spelling().as_str(), "==" | "!=" | "&&" | "||")
            && up.ty().canonical().kind() == TK::BOOL)
}

fn smart_ptr_get_is_pure_readonly(
    callee: Cursor<'_>,
    call: Cursor<'_>,
    parents: &Parents<'_>,
) -> bool {
    if callee.kind() != K::CXX_METHOD || callee.spelling() != "get" || !callee.is_const_method() {
        return false;
    }
    if !(is_std_or_abseil_header(callee)
        || owning_class(callee).is_some_and(|c| !crate::chrome::builtin_decl_contracts(c).is_empty()))
    {
        return false;
    }
    if ptr_expr_is_boolean_null_test(call, parents) {
        return true;
    }
    let Some(cp) = strip_up(parents, call) else {
        return false;
    };
    let is_const_ptr = |t: Type<'_>| {
        let ct = t.canonical();
        ct.kind() == TK::POINTER && pointee_chain_is_const(ct.pointee())
    };
    match cp.kind() {
        K::MEMBER_REF_EXPR => cp.referenced().is_none_or(|r| r.kind() != K::DESTRUCTOR),
        K::VAR_DECL => {
            cp.storage_class() != StorageClass::STATIC
                && !cp.is_thread_local()
                && is_const_ptr(cp.ty())
        }
        K::BINARY_OPERATOR if cp.binary_operator_spelling() == "=" => cp
            .children()
            .first()
            .is_some_and(|&lhs| !is_ancestor_of(parents, lhs, call) && is_const_ptr(lhs.ty())),
        K::CALL_EXPR => {
            let Some(outer) = cp.referenced() else {
                return false;
            };
            let outer_cls = owning_class(outer);
            if outer.kind() == K::CONSTRUCTOR
                && (decl_has_attr(outer_cls, "rust::box") || decl_has_attr(outer_cls, "rust::rc"))
            {
                return false;
            }
            call_arg_param_pairs(cp)
                .into_iter()
                .find(|(arg, _)| is_ancestor_of(parents, *arg, call))
                .is_some_and(|(_, param)| is_const_ptr(param.ty()))
        }
        _ => false,
    }
}

fn decl_ref_is_whitelisted_raw_ptr_param_use(n: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if n.kind() != K::DECL_REF_EXPR {
        return false;
    }
    if ptr_expr_is_boolean_null_test(n, parents) {
        return true;
    }
    let Some(up) = strip_up(parents, n) else {
        return false;
    };
    match up.kind() {
        K::MEMBER_REF_EXPR => {
            up.children()
                .first()
                .is_some_and(|&base| is_ancestor_of(parents, base, n))
                && up.referenced().is_some_and(|r| r.kind() == K::FIELD_DECL)
        }
        K::UNARY_OPERATOR if up.unary_operator_spelling() == "*" => {
            strip_up(parents, up).is_some_and(|m| {
                m.kind() == K::MEMBER_REF_EXPR
                    && m.referenced().is_some_and(|r| r.kind() == K::FIELD_DECL)
            })
        }
        _ => false,
    }
}

fn decl_ref_is_whitelisted_smart_ptr_use(n: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if n.kind() != K::DECL_REF_EXPR {
        return false;
    }
    let Some(up) = strip_up(parents, n) else {
        return false;
    };
    match up.kind() {
        K::CALL_EXPR => {
            let Some(callee) = up.referenced() else {
                return false;
            };
            if smart_ptr_deref_is_pure(callee) {
                return call_parts(up)
                    .receiver
                    .is_some_and(|r| is_ancestor_of(parents, r, n))
                    && strip_up(parents, up).is_some_and(|p| p.kind() == K::MEMBER_REF_EXPR);
            }
            if matches!(callee.spelling().as_str(), "operator==" | "operator!=") {
                return is_std_or_abseil_header(callee) && up.ty().canonical().kind() == TK::BOOL;
            }
            bool_conversion_is_pure(callee)
        }
        K::MEMBER_REF_EXPR => {
            let Some(callee) = up.referenced() else {
                return false;
            };
            let Some(call) = strip_up(parents, up).filter(|c| c.kind() == K::CALL_EXPR) else {
                return false;
            };
            if bool_conversion_is_pure(callee) {
                return true;
            }
            if smart_ptr_deref_is_pure(callee)
                && strip_up(parents, call).is_some_and(|p| p.kind() == K::MEMBER_REF_EXPR)
            {
                return true;
            }
            smart_ptr_get_is_pure_readonly(callee, call, parents)
        }
        _ => false,
    }
}

fn is_scoped_lock_guard_class(cls: Option<Cursor<'_>>) -> bool {
    decl_has_attr(cls, "rust::lock_guard")
        || decl_has_attr(cls, "rust::lock_release")
        || (decl_has_attr(cls, "rust::guard")
            && cls.is_some_and(|c| {
                crate::abseil::is_lock_guard(&qualified_namespaces(c), &c.spelling())
            }))
}

fn call_is_allowed_with_ref_smart_ptr_lock(
    call: Cursor<'_>,
    base_usr: &str,
    parents: &Parents<'_>,
) -> bool {
    let Some(callee) = call.referenced() else {
        return false;
    };
    if callee.kind() == K::CONSTRUCTOR && is_scoped_lock_guard_class(owning_class(callee)) {
        return true;
    }
    let parts = call_parts(call);
    let recv_is_base = parts.receiver.is_some_and(|r| {
        strip_implicit(r)
            .referenced()
            .is_some_and(|d| d.usr() == base_usr)
    });
    if recv_is_base {
        if bool_conversion_is_pure(callee) {
            return true;
        }
        if smart_ptr_deref_is_pure(callee)
            && strip_up(parents, call).is_some_and(|p| p.kind() == K::MEMBER_REF_EXPR)
        {
            return true;
        }
        if smart_ptr_get_is_pure_readonly(callee, call, parents) {
            return true;
        }
    }
    if is_std_or_abseil_header(callee)
        && matches!(callee.spelling().as_str(), "operator==" | "operator!=")
        && call.ty().canonical().kind() == TK::BOOL
        && (recv_is_base
            || parts.args.iter().any(|&a| {
                strip_implicit(a)
                    .referenced()
                    .is_some_and(|d| d.usr() == base_usr)
            }))
    {
        return true;
    }
    false
}

/// Whether the object owning the member referenced by `member_ref` (which is
/// not an own `this` field) is guaranteed to stay alive and unreset for the
/// lifetime of a scoped local lock guard without holding a borrow of it.
/// Rejects raw-pointer bases, chained dereferences, reassigned bases, and any
/// smart-pointer base used outside whitelisted member-dereference or null
/// checks (or any reference-parameter smart pointer in a function with other
/// calls or non-trivial local destructors that could reset an alias).
pub fn member_base_is_stable(fn_cursor: Cursor<'_>, member_ref: Cursor<'_>) -> bool {
    let Some(mut cur) = member_ref.children().first().copied() else {
        return false;
    };
    let mut saw_deref = false;
    let mut saw_smart_ptr_deref = false;
    for _ in 0..8 {
        cur = strip_implicit(cur);
        match cur.kind() {
            K::DECL_REF_EXPR => {
                let Some(base) = cur.referenced() else {
                    return false;
                };
                if base.is_thread_local() {
                    return false;
                }
                let base_ct = base.ty().canonical();
                if base_ct.kind() == TK::POINTER {
                    if saw_smart_ptr_deref
                        || base.kind() != K::PARM_DECL
                        || base_ct.pointee().canonical().kind() != TK::RECORD
                        || var_is_reassigned(base)
                    {
                        return false;
                    }
                    let base_usr = base.usr();
                    if base_usr.is_empty() {
                        return false;
                    }
                    let parents = build_parents(fn_cursor);
                    let unsafe_use = fn_cursor.walk().into_iter().any(|n| {
                        is_manual_dealloc_expr(n)
                            || (matches!(n.kind(), K::DECL_REF_EXPR | K::VARIABLE_REF)
                                && n.referenced().is_some_and(|r| r.usr() == base_usr)
                                && !decl_ref_is_whitelisted_raw_ptr_param_use(n, &parents))
                    });
                    return !unsafe_use;
                }
                let reassigned = if saw_smart_ptr_deref {
                    var_is_reassigned(base)
                } else {
                    var_is_reassigned_inner(base, false)
                };
                if reassigned {
                    return false;
                }
                let kind_ok = base.kind() == K::PARM_DECL
                    || (base.kind() == K::VAR_DECL
                        && base.storage_class() != StorageClass::STATIC
                        && !is_non_owning_type(base.ty()));
                if !kind_ok {
                    return false;
                }
                if !saw_smart_ptr_deref {
                    return !fn_cursor.walk().into_iter().any(is_manual_dealloc_expr);
                }
                let base_usr = base.usr();
                if base_usr.is_empty() {
                    return false;
                }
                let base_is_ref = matches!(
                    base.ty().canonical().kind(),
                    TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                );
                let parents = build_parents(fn_cursor);
                let unsafe_use = fn_cursor.walk().into_iter().any(|n| {
                    if is_manual_dealloc_expr(n) {
                        return true;
                    }
                    if matches!(n.kind(), K::DECL_REF_EXPR | K::VARIABLE_REF)
                        && n.referenced().is_some_and(|r| r.usr() == base_usr)
                        && !decl_ref_is_whitelisted_smart_ptr_use(n, &parents)
                    {
                        return true;
                    }
                    if base_is_ref {
                        if n.kind() == K::CALL_EXPR
                            && !call_is_allowed_with_ref_smart_ptr_lock(n, &base_usr, &parents)
                        {
                            return true;
                        }
                        if ((n.kind() == K::VAR_DECL
                            && n.storage_class() != StorageClass::STATIC)
                            || matches!(
                                n.kind(),
                                K::INIT_LIST_EXPR
                                    | K::CXX_PAREN_LIST_INIT_EXPR
                                    | K::CXX_TEMPORARY_OBJECT_EXPR
                                    | K::CXX_FUNCTIONAL_CAST_EXPR
                            ))
                            && !is_scoped_lock_guard_class(type_decl(n.ty().canonical()))
                            && has_non_trivial_dtor(n.ty())
                        {
                            return true;
                        }
                    }
                    false
                });
                return !unsafe_use;
            }
            K::UNARY_OPERATOR if cur.unary_operator_spelling() == "*" => {
                if saw_deref {
                    return false;
                }
                saw_deref = true;
                let Some(&ch) = cur.children().first() else {
                    return false;
                };
                cur = ch;
            }
            K::CALL_EXPR => {
                if saw_deref {
                    return false;
                }
                let Some(callee) = cur.referenced() else {
                    return false;
                };
                if !matches!(callee.spelling().as_str(), "operator->" | "operator*") {
                    return false;
                }
                let Some(recv) = call_parts(cur).receiver else {
                    return false;
                };
                let rt = strip_ref(recv.ty());
                if !type_has_attr(rt, "rust::box") && !type_has_attr(rt, "rust::rc") {
                    return false;
                }
                saw_deref = true;
                saw_smart_ptr_deref = true;
                cur = recv;
            }
            _ => return false,
        }
    }
    false
}

/// Whether `t` (peeling refs/pointers/smart pointers) contains any `rust::lock`
/// field directly or in its nested member/base types.
pub fn type_contains_lock_field(t: Type<'_>) -> bool {
    fn rec(t: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 8 {
            return true;
        }
        let mut ct = strip_ref(t).canonical();
        if ct.kind() == TK::POINTER {
            ct = ct.pointee().canonical();
        } else if type_has_attr(ct, "rust::box")
            || type_has_attr(ct, "rust::rc")
            || type_has_attr(ct, "rust::weak")
        {
            if let Some(a0) = ct.template_argument_type(0) {
                ct = a0.canonical();
            }
        }
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, seen);
        }
        if type_has_attr(ct, "rust::lock") {
            return true;
        }
        if ct.kind() != TK::RECORD {
            return false;
        }
        if let Some(d) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) {
            let u = d.usr();
            if !u.is_empty() && !seen.insert(u) {
                return false;
            }
            if !owner_lock_fields(d).is_empty() {
                return true;
            }
        }
        ct.fields().into_iter().any(|f| rec(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| rec(b.ty(), depth + 1, seen))
    }
    rec(t, 0, &mut HashSet::new())
}

/// A non-const call on a `rust::lock` (`Acquire`, `Release`, `Try`), an
/// indirect member-pointer call (`.*` / `->*`) or indirect call over a
/// `rust::lock`, or passing a non-const `rust::lock` reference/pointer to a
/// callee other than a direct local `VAR_DECL` `rust::lock_guard` /
/// `rust::lock_release` constructor: the holding state of that lock is then
/// not derivable from the guards in scope.
pub fn manual_lock_transitions<'tu>(
    call: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    parents: &Parents<'tu>,
) -> Vec<ManualLockTransition> {
    let mut out = Vec::new();
    let Some(callee) = call.referenced() else {
        let is_mem_fn_ptr_or_lock_indirect = call.walk().into_iter().any(|sub| {
            (sub.kind() == K::BINARY_OPERATOR
                && matches!(sub.binary_operator_spelling().as_str(), ".*" | "->*"))
                || is_lock_or_lock_ptr(sub.ty())
        });
        if is_mem_fn_ptr_or_lock_indirect {
            out.push(ManualLockTransition::Unresolved);
        }
        return out;
    };
    let cls = owning_class(callee);
    if callee.kind() == K::CXX_METHOD
        && !callee.is_const_method()
        && decl_has_attr(cls, "rust::lock")
    {
        match call_parts(call).receiver {
            Some(recv) => {
                if let Some(tr) = classify_lock_target(recv, owner) {
                    out.push(tr);
                }
            }
            None => out.push(ManualLockTransition::Unresolved),
        }
        return out;
    }
    let is_direct_scoped_guard_var_ctor = callee.kind() == K::CONSTRUCTOR
        && (decl_has_attr(cls, "rust::lock_guard") || decl_has_attr(cls, "rust::lock_release"))
        && strip_up(parents, call).is_some_and(|p| {
            p.kind() == K::VAR_DECL
                && p.storage_class() != StorageClass::STATIC
                && !p.is_thread_local()
                && (type_has_attr(p.ty(), "rust::lock_guard")
                    || type_has_attr(p.ty(), "rust::lock_release"))
        });
    let parts = call_parts(call);
    let params = callee.arguments();
    for (idx, &arg) in parts.args.iter().enumerate() {
        if is_direct_scoped_guard_var_ctor && idx == 0 {
            continue;
        }
        if !is_lock_or_lock_ptr(arg.ty()) && !is_lock_or_lock_ptr(strip_implicit(arg).ty()) {
            continue;
        }
        let param_takes_non_const = match params.get(idx) {
            Some(param) => param_allows_non_const_mutation(param.ty()),
            None => true,
        };
        if !param_takes_non_const {
            continue;
        }
        if let Some(tr) = classify_lock_target(arg, owner) {
            out.push(tr);
        }
    }
    out
}

/// Whether an aggregate initializer (`{&mu_}` / `(&mu_)`) captures a non-const
/// `rust::lock` pointer or reference (including implicit conversion to `void*`),
/// which an implicit destructor or external callee could unlock without a
/// constructor call cursor.
pub fn init_list_passes_non_const_lock<'tu>(
    node: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
) -> Vec<ManualLockTransition> {
    let mut out = Vec::new();
    if !matches!(node.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR) {
        return out;
    }
    for elem in node.children() {
        let orig = strip_implicit(elem);
        if !is_lock_or_lock_ptr(elem.ty()) && !is_lock_or_lock_ptr(orig.ty()) {
            continue;
        }
        let elem_ty = strip_ref(elem.ty());
        if param_allows_non_const_mutation(elem.ty())
            || (type_has_attr(elem_ty, "rust::lock") && !is_const_type(elem_ty))
        {
            if let Some(tr) = classify_lock_target(elem, owner) {
                out.push(tr);
            }
        }
    }
    out
}

/// Whether `c`, referenced by a `DECL_REF_EXPR` or call, is a non-const method
/// on a `rust::lock` or a function whose body performs a manual lock
/// transition (catching indirect calls via `std::invoke`, `std::apply`,
/// `std::mem_fn`, `std::function`, and function pointers).
pub fn decl_ref_is_manual_lock_fn(
    c: Cursor<'_>,
    manual_lock_fns: &HashSet<String>,
    local_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
) -> bool {
    if !is_func_kind(c.kind()) {
        return false;
    }
    if c.kind() == K::CXX_METHOD
        && !c.is_const_method()
        && decl_has_attr(owning_class(c), "rust::lock")
    {
        return true;
    }
    manual_lock_fns.contains(&c.usr())
        || (!local_fns.contains(&c.usr())
            && callee_body_has_manual_lock_transition(c, manual_lock_fns, clean, visited, 0))
}

/// Whether constructing, converting, destroying, or invoking a value of type
/// `t` (excluding `rust::lock`, `rust::guard`, `rust::lock_guard`, and
/// `rust::lock_release` themselves) can perform a manual lock transition.
pub fn record_dtor_or_call_op_has_manual_lock_transition(
    t: Type<'_>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return true;
    }
    let ct = strip_ref(t).canonical();
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return record_dtor_or_call_op_has_manual_lock_transition(
            ct.array_element_type(),
            manual_lock_fns,
            clean,
            visited,
            depth + 1,
        );
    }
    if ct.kind() != TK::RECORD
        || type_has_attr(ct, "rust::lock")
        || type_has_attr(ct, "rust::lock_guard")
        || type_has_attr(ct, "rust::lock_release")
    {
        return false;
    }
    if is_std_any(ct) {
        return true;
    }
    let decl = type_decl(ct).map(|d| d.definition().unwrap_or(d));
    let is_trusted_std_or_chrome = decl.is_some_and(|d| {
        is_std_or_abseil_header(d) || !crate::chrome::builtin_decl_contracts(d).is_empty()
    });
    let is_trusted_wrapper = is_trusted_std_or_chrome
        || type_has_attr(ct, "rust::guard")
        || type_has_attr(ct, "rust::container")
        || type_has_attr(ct, "rust::owns_args")
        || type_has_attr(ct, "rust::box")
        || type_has_attr(ct, "rust::rc")
        || type_has_attr(ct, "rust::raw_ptr")
        || type_has_attr(ct, "gsl::Pointer");
    if let Some(d) = decl {
        if !is_trusted_std_or_chrome {
            if !d.usr().is_empty() && manual_lock_fns.contains(&format!("adl_rec:{}", d.usr())) {
                return true;
            }
            if d.specialized_template()
                .map(|t| t.definition().unwrap_or(t).usr())
                .filter(|u| !u.is_empty())
                .is_some_and(|u| manual_lock_fns.contains(&format!("adl_rec:{u}")))
            {
                return true;
            }
        }
        let key = format!("rec_lock:{}", d.usr());
        if !d.usr().is_empty() && (clean.contains(&key) || !visited.insert(key)) {
            return false;
        }
        if !is_trusted_wrapper {
            let adl_ns_keys = adl_associated_namespace_keys(d);
            if adl_ns_keys
                .iter()
                .any(|ns| manual_lock_fns.contains(&format!("adl_ns:{ns}")))
            {
                return true;
            }
            let member_unlocks = |ch: Cursor<'_>, visited: &mut HashSet<String>| {
                if ch.kind() == K::FRIEND_DECL {
                    return ch.children().into_iter().any(|fc| {
                        is_func_kind(fc.kind())
                            && (manual_lock_fns.contains(&fc.usr())
                                || callee_body_has_manual_lock_transition(
                                    fc,
                                    manual_lock_fns,
                                    clean,
                                    visited,
                                    depth + 1,
                                ))
                    });
                }
                if ch.kind() == K::FIELD_DECL {
                    return ch.children().into_iter().any(|init| {
                        !matches!(init.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !init.kind().is_attribute()
                            && expr_subtree_has_manual_lock_transition(
                                init,
                                Some(d),
                                manual_lock_fns,
                                clean,
                                visited,
                                depth + 1,
                            )
                    });
                }
                let is_special = matches!(ch.kind(), K::DESTRUCTOR | K::CONSTRUCTOR)
                    && !ch.is_defaulted_method()
                    && !ch.is_deleted_method();
                let is_conv = ch.kind() == K::CONVERSION_FUNCTION && !ch.is_deleted_method();
                let is_op = matches!(ch.kind(), K::CXX_METHOD | K::FUNCTION_TEMPLATE)
                    && (ch.spelling().starts_with("operator")
                        || matches!(
                            ch.spelling().as_str(),
                            "begin"
                                | "end"
                                | "cbegin"
                                | "cend"
                                | "rbegin"
                                | "rend"
                                | "size"
                                | "ssize"
                                | "data"
                                | "empty"
                        ))
                    && !ch.is_defaulted_method()
                    && !ch.is_deleted_method();
                (is_special || is_conv || is_op)
                    && (manual_lock_fns.contains(&ch.usr())
                        || callee_body_has_manual_lock_transition(
                            ch,
                            manual_lock_fns,
                            clean,
                            visited,
                            depth + 1,
                        ))
            };
            // `ct.methods()` sees members of implicit template instantiations
            // (which `Cursor::children()` does not visit in libclang), while
            // `d.specialized_template()` exposes template `FRIEND_DECL`s and
            // `FUNCTION_TEMPLATE` operators.
            let methods = ct.methods();
            if methods.iter().any(|&m| member_unlocks(m, visited))
                || ct.fields().iter().any(|&f| member_unlocks(f, visited))
                || d.children().into_iter().any(|ch| member_unlocks(ch, visited))
                || d.specialized_template()
                    .map(|t| t.definition().unwrap_or(t))
                    .is_some_and(|td| {
                        td.children().into_iter().any(|ch| member_unlocks(ch, visited))
                    })
            {
                return true;
            }
        }
    }
    let n = ct.num_template_arguments();
    if (0..n.max(0)).any(|i| {
        ct.template_argument_type(i as u32).is_some_and(|a| {
            record_dtor_or_call_op_has_manual_lock_transition(
                a,
                manual_lock_fns,
                clean,
                visited,
                depth + 1,
            )
        })
    }) {
        return true;
    }
    if is_trusted_wrapper {
        return false;
    }
    ct.fields().into_iter().any(|f| {
        record_dtor_or_call_op_has_manual_lock_transition(
            f.ty(),
            manual_lock_fns,
            clean,
            visited,
            depth + 1,
        )
    }) || ct.base_classes().into_iter().any(|b| {
        record_dtor_or_call_op_has_manual_lock_transition(
            b.ty(),
            manual_lock_fns,
            clean,
            visited,
            depth + 1,
        )
    })
}

/// Whether AST node `n` names or constructs a record type (directly, as a
/// `CALL_EXPR` template argument, or as a `TYPE_REF` inside a call) whose
/// special members, operators, friend functions, or default field initializers
/// perform a manual lock transition.
pub fn node_type_has_manual_lock_transition(
    n: Cursor<'_>,
    parents: &Parents<'_>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
) -> bool {
    let check_ty = matches!(
        n.kind(),
        K::VAR_DECL
            | K::INIT_LIST_EXPR
            | K::CXX_PAREN_LIST_INIT_EXPR
            | K::CXX_TEMPORARY_OBJECT_EXPR
            | K::CXX_FUNCTIONAL_CAST_EXPR
            | K::CALL_EXPR
            | K::DECL_REF_EXPR
            | K::MEMBER_REF_EXPR
            | K::LAMBDA_EXPR
    ) || (n.kind() == K::TYPE_REF
        && parent_of(parents, n).is_some_and(|p| {
            matches!(p.kind(), K::CALL_EXPR | K::MEMBER_REF_EXPR | K::DECL_REF_EXPR)
        }));
    if check_ty
        && record_dtor_or_call_op_has_manual_lock_transition(
            n.ty(),
            manual_lock_fns,
            clean,
            visited,
            depth,
        )
    {
        return true;
    }
    if n.kind() == K::CALL_EXPR {
        if let Some(callee) = n.referenced() {
            if callee.template_argument_types().into_iter().any(|ta| {
                let c = strip_ref(ta).canonical();
                let target = if c.kind() == TK::POINTER { c.pointee() } else { ta };
                record_dtor_or_call_op_has_manual_lock_transition(
                    target,
                    manual_lock_fns,
                    clean,
                    visited,
                    depth,
                )
            }) {
                return true;
            }
        }
    }
    false
}

pub(super) fn is_adl_lock_candidate_name(name: &str) -> bool {
    name.starts_with("operator")
        || matches!(
            name,
            "swap" | "iter_swap" | "begin" | "end" | "cbegin" | "cend" | "rbegin" | "rend"
        )
}

fn ns_chain_key(mut ns_opt: Option<Cursor<'_>>) -> String {
    let mut parts = Vec::new();
    while let Some(ns) = ns_opt {
        if ns.kind() == K::NAMESPACE && !ns.is_inline_namespace() {
            let sp = ns.spelling();
            if sp.is_empty() {
                parts.push(format!("<anon:{}>", ns.usr()));
            } else {
                parts.push(sp);
            }
        }
        ns_opt = ns.semantic_parent();
    }
    parts.reverse();
    parts.join("::")
}

pub(super) fn adl_namespace_key_of_decl(decl: Cursor<'_>) -> String {
    ns_chain_key(decl.semantic_parent())
}

fn adl_associated_namespace_keys(d: Cursor<'_>) -> Vec<String> {
    vec![ns_chain_key(d.semantic_parent())]
}

fn expr_subtree_has_manual_lock_transition(
    root: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
) -> bool {
    expr_subtree_has_manual_lock_transition_mode(
        root,
        owner,
        manual_lock_fns,
        clean,
        visited,
        depth,
        true,
    )
}

fn expr_subtree_has_manual_lock_transition_mode(
    root: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
    flag_dependent_calls: bool,
) -> bool {
    if depth > 64 {
        return true;
    }
    let parents = build_parents(root);
    let is_dependent_op = flag_dependent_calls
        && in_dependent_context(root)
        && ((root.kind() == K::FUNCTION_TEMPLATE && root.spelling().starts_with("operator"))
            || is_adl_lock_candidate_name(&root.spelling()));
    for n in root.walk() {
        if is_dependent_op && n.kind() == K::CALL_EXPR && n.referenced().is_none() {
            let benign_free_dep_call = owner.is_none() && {
                let sp = n.spelling();
                let callee_sp = if !sp.is_empty() {
                    sp
                } else {
                    n.children()
                        .first()
                        .map(|c| c.spelling())
                        .unwrap_or_default()
                };
                matches!(
                    callee_sp.as_str(),
                    "get"
                        | "data"
                        | "size"
                        | "length"
                        | "empty"
                        | "begin"
                        | "end"
                        | "cbegin"
                        | "cend"
                        | "rbegin"
                        | "rend"
                        | "move"
                        | "forward"
                        | "operator=="
                        | "operator!="
                        | "operator<"
                        | "operator<="
                        | "operator>"
                        | "operator>="
                        | "operator<=>"
                        | "operator<<"
                )
            };
            if !benign_free_dep_call {
                return true;
            }
        }
        if n.kind() == K::LAMBDA_EXPR && lambda_has_nontrivial_init_capture(n) {
            return true;
        }
        if matches!(n.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR)
            && !init_list_passes_non_const_lock(n, owner).is_empty()
        {
            return true;
        }
        if node_type_has_manual_lock_transition(
            n,
            &parents,
            manual_lock_fns,
            clean,
            visited,
            depth + 1,
        ) {
            return true;
        }
        if n.kind() == K::DECL_REF_EXPR
            && n.referenced().is_some_and(|c| {
                is_func_kind(c.kind())
                    && ((c.kind() == K::CXX_METHOD
                        && !c.is_const_method()
                        && decl_has_attr(owning_class(c), "rust::lock"))
                        || manual_lock_fns.contains(&c.usr())
                        || callee_body_has_manual_lock_transition(
                            c,
                            manual_lock_fns,
                            clean,
                            visited,
                            depth + 1,
                        ))
            })
        {
            return true;
        }
        if !matches!(
            n.kind(),
            K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR
        ) {
            continue;
        }
        if !manual_lock_transitions(n, owner, &parents).is_empty()
            || is_guard_over_acquired_lock(n)
        {
            return true;
        }
        if let Some(next_callee) = n.referenced() {
            if is_func_kind(next_callee.kind())
                && (manual_lock_fns.contains(&next_callee.usr())
                    || callee_body_has_manual_lock_transition(
                        next_callee,
                        manual_lock_fns,
                        clean,
                        visited,
                        depth + 1,
                    ))
            {
                return true;
            }
        }
    }
    false
}

/// Whether `callee`'s visible definition body (including header-defined inline
/// functions outside `TuEffects::local_fns`) transitively performs a manual
/// lock transition or constructs an `AlreadyAcquired` guard.
pub fn callee_body_has_manual_lock_transition(
    callee: Cursor<'_>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
) -> bool {
    callee_body_has_manual_lock_transition_mode(
        callee,
        manual_lock_fns,
        clean,
        visited,
        depth,
        true,
    )
}

fn callee_body_has_manual_lock_transition_mode(
    callee: Cursor<'_>,
    manual_lock_fns: &HashSet<String>,
    clean: &HashSet<String>,
    visited: &mut HashSet<String>,
    depth: usize,
    flag_dependent_calls: bool,
) -> bool {
    if depth > 64 {
        return true;
    }
    if is_std_or_abseil_header(callee) {
        return false;
    }
    if owning_class(callee).is_some_and(|cls| {
        crate::chrome::builtin_decl_contracts(cls).iter().any(|&a| {
            matches!(
                a,
                "rust::owns_args"
                    | "rust::container"
                    | "rust::box"
                    | "rust::rc"
                    | "rust::raw_ptr"
                    | "gsl::Pointer"
            )
        })
    }) {
        return false;
    }
    let def = callee.definition().unwrap_or(callee);
    if !def.is_definition() {
        return false;
    }
    if matches!(def.kind(), K::CONSTRUCTOR | K::DESTRUCTOR) {
        let cls = owning_class(def);
        if decl_has_attr(cls, "rust::guard")
            || decl_has_attr(cls, "rust::lock_guard")
            || decl_has_attr(cls, "rust::lock_release")
        {
            return false;
        }
    }
    let usr = def.usr();
    if !usr.is_empty() && (clean.contains(&usr) || !visited.insert(usr)) {
        return false;
    }
    let owner = if def.kind() != K::FUNCTION_DECL { owning_class(def) } else { None };
    expr_subtree_has_manual_lock_transition_mode(
        def,
        owner,
        manual_lock_fns,
        clean,
        visited,
        depth,
        flag_dependent_calls,
    )
}

/// A `rust::once_box` field: a write-once cell whose `Set` CHECKs that no
/// guard is alive, so no call made while a guard is held can replace or
/// destroy the value behind it. The field is therefore not one an external
/// call may reassign.
pub fn is_once_box_type(t: Type<'_>) -> bool {
    type_has_attr(strip_ref(t), "rust::once_box")
}

pub fn type_tree_has_attr(t: Type<'_>, attr: &str, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    if type_has_attr(t, attr) {
        return true;
    }
    if is_non_owning_type(t) {
        return false;
    }
    let ct = t.canonical();
    let n = ct.num_template_arguments();
    for i in 0..n.max(0) {
        if let Some(arg) = ct.template_argument_type(i as u32) {
            if type_tree_has_attr(arg, attr, depth + 1) {
                return true;
            }
        }
    }
    false
}

pub fn is_unique_ptr_type(t: Type<'_>) -> bool {
    type_has_attr(t, "rust::box")
}

