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
    let d = decl.definition().unwrap_or(decl);
    let tmpl_def = d.specialized_template().and_then(|t| t.definition());
    let mut has_dtor = false;
    let mut has_ptr_field = false;
    for cand in [Some(d), tmpl_def].into_iter().flatten() {
        for ch in cand.children() {
            if ch.kind() == K::DESTRUCTOR {
                has_dtor = true;
            } else if ch.kind() == K::FIELD_DECL && ch.ty().canonical().kind() == TK::POINTER {
                has_ptr_field = true;
            }
        }
    }
    !has_dtor && has_ptr_field
}

pub fn is_non_owning_type(t: Type<'_>) -> bool {
    is_non_owning_type_depth(t, 0)
}

fn is_ref_or_guard_record(t: Type<'_>, depth: u32) -> bool {
    if depth > 4 {
        return false;
    }
    let ct = t.canonical();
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
    if type_has_attr(ct, "rust::owns_args") {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|arg| is_ref_or_guard_record(arg, depth + 1))
        }) {
            return true;
        }
    }
    ct.fields().into_iter().any(|f| is_ref_or_guard_record(f.ty(), depth + 1))
        || ct.base_classes().into_iter().any(|b| is_ref_or_guard_record(b.ty(), depth + 1))
}

pub fn has_non_trivial_dtor(t: Type<'_>) -> bool {
    has_non_trivial_dtor_depth(t, 0)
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

fn has_non_trivial_dtor_depth(t: Type<'_>, depth: usize) -> bool {
    if depth > 4 {
        return true;
    }
    let ct = t.canonical();
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return has_non_trivial_dtor_depth(ct.array_element_type(), depth + 1);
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
    if let Some(decl) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) {
        let check_dtor = |d: Cursor<'_>| {
            d.children().into_iter().any(|ch| {
                ch.kind() == K::DESTRUCTOR && !ch.is_defaulted_method() && !ch.is_deleted_method()
            })
        };
        if check_dtor(decl)
            || decl
                .specialized_template()
                .map(|t| t.definition().unwrap_or(t))
                .is_some_and(check_dtor)
        {
            return true;
        }
    }
    if type_has_attr(ct, "rust::owns_args") {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|a| has_non_trivial_dtor_depth(a, depth + 1))
        }) {
            return true;
        }
    }
    ct.fields().into_iter().any(|f| has_non_trivial_dtor_depth(f.ty(), depth + 1))
        || ct.base_classes().into_iter().any(|b| has_non_trivial_dtor_depth(b.ty(), depth + 1))
}

pub(super) fn is_non_owning_type_depth(t: Type<'_>, depth: u32) -> bool {
    if depth > 4 {
        return false;
    }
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
    if type_has_attr(ct, "rust::owns_args") {
        let n = ct.num_template_arguments();
        if (0..n.max(0)).any(|i| {
            ct.template_argument_type(i as u32)
                .is_some_and(|arg| is_non_owning_type_depth(arg, depth + 1))
        }) {
            return true;
        }
    }
    if ct.kind() == TK::RECORD && is_ref_or_guard_record(ct, depth) {
        return true;
    }
    type_decl(ct).is_some_and(is_non_owning_view_decl)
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

pub fn class_has_lock_field(owner: Cursor<'_>, field_name: &str) -> bool {
    owner_lock_fields(owner).contains(field_name)
}

fn find_guarded_field_lock_recursive(
    cls: Cursor<'_>,
    field_name: &str,
    depth: usize,
    seen: &mut HashSet<String>,
) -> Option<String> {
    if depth > 6 {
        return None;
    }
    let def = cls.definition().unwrap_or(cls);
    let usr = def.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return None;
    }
    for ch in def.children() {
        match ch.kind() {
            K::FIELD_DECL if ch.spelling() == field_name => {
                if let Some(lock) = guarded_by_lock(ch) {
                    return Some(lock);
                }
            }
            K::CXX_BASE_SPECIFIER => {
                if let Some(base) = type_decl(ch.ty()) {
                    if let Some(lock) =
                        find_guarded_field_lock_recursive(base, field_name, depth + 1, seen)
                    {
                        return Some(lock);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

pub fn class_guarded_field_lock(owner: Cursor<'_>, field_name: &str) -> Option<String> {
    find_guarded_field_lock_recursive(owner, field_name, 0, &mut HashSet::new())
}

/// The `rust::lock` member named by a `GUARDED_BY` / `ABSL_GUARDED_BY` /
/// `PT_GUARDED_BY` attribute on `field`, resolving lock fields declared on
/// `owner` or any of its base classes.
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
    candidates.into_iter().find(|lock| lock_fields.contains(lock))
}

/// The `rust::lock` members a method's `EXCLUSIVE_LOCKS_REQUIRED` /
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
    if lock_fields.is_empty() {
        return out;
    }
    let name = method.spelling();
    let decl = method.canonical();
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
    for l in raw.into_iter().chain(
        crate::chrome::builtin_locks_required(method).iter().map(|s| (*s).to_string()),
    ) {
        if lock_fields.contains(&l) && !out.contains(&l) {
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

fn lvalue_may_name_var(expr: Cursor<'_>, v_usr: &str, v_is_ptr: bool) -> bool {
    let e = strip_implicit(expr);
    match e.kind() {
        K::DECL_REF_EXPR => e.referenced().is_some_and(|r| r.usr() == v_usr),
        K::CONDITIONAL_OPERATOR => {
            e.children().iter().skip(1).any(|&c| lvalue_may_name_var(c, v_usr, v_is_ptr))
        }
        K::BINARY_OPERATOR => {
            let ch = e.children();
            let op = e.binary_operator_spelling();
            if op == "," {
                ch.last().is_some_and(|&rhs| lvalue_may_name_var(rhs, v_usr, v_is_ptr))
            } else if ASSIGN_TOKENS.contains(&op.as_str()) {
                ch.first().is_some_and(|&lhs| lvalue_may_name_var(lhs, v_usr, v_is_ptr))
            } else {
                false
            }
        }
        K::COMPOUND_ASSIGN_OPERATOR => {
            e.children().first().is_some_and(|&lhs| lvalue_may_name_var(lhs, v_usr, v_is_ptr))
        }
        K::UNARY_OPERATOR if matches!(e.unary_operator_spelling().as_str(), "++" | "--") => {
            e.children().first().is_some_and(|&op| lvalue_may_name_var(op, v_usr, v_is_ptr))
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
            e.children().last().is_some_and(|&inner| lvalue_may_name_var(inner, v_usr, v_is_ptr))
        }
        K::MEMBER_REF_EXPR if !v_is_ptr => {
            e.children().first().is_some_and(|&base| lvalue_may_name_var(base, v_usr, v_is_ptr))
        }
        K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
            e.children().iter().any(|&elem| lvalue_may_name_var(elem, v_usr, v_is_ptr))
        }
        K::CALL_EXPR => {
            call_parts(e).args.iter().any(|&a| lvalue_may_name_var(a, v_usr, v_is_ptr))
        }
        _ => false,
    }
}

fn type_has_non_const_ref_field(t: Type<'_>, depth: usize) -> bool {
    if depth > 4 {
        return true;
    }
    let ct = t.canonical();
    if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
        && !is_const_type(ct.pointee())
    {
        return true;
    }
    if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return type_has_non_const_ref_field(ct.array_element_type(), depth + 1);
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
    }
    let field_is_non_const_ref = |ft: Type<'_>| {
        let fc = ft.canonical();
        (matches!(fc.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            && !is_const_type(fc.pointee()))
            || (!is_pointer_like(fc) && type_has_non_const_ref_field(fc, depth + 1))
    };
    let fields = ct.fields();
    if fields.iter().any(|f| field_is_non_const_ref(f.ty())) {
        return true;
    }
    let bases = ct.base_classes();
    if bases.iter().any(|b| type_has_non_const_ref_field(b.ty(), depth + 1)) {
        return true;
    }
    if fields.is_empty() && bases.is_empty() {
        if let Some(decl) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) {
            return decl.children().into_iter().any(|ch| match ch.kind() {
                K::FIELD_DECL => field_is_non_const_ref(ch.ty()),
                K::CXX_BASE_SPECIFIER => type_has_non_const_ref_field(ch.ty(), depth + 1),
                _ => false,
            });
        }
    }
    false
}

/// Whether a C-style or functional cast expression strips `const` from a
/// reference target (`(T&)cr`, `(RefTypedef)cr`, `RefTypedef(cr)`,
/// `(RefAlias<T>)cr`) or pointer pointee (`(T*)cp`). Plain by-value casts
/// like `(int)const_x` return `false`.
pub fn cstyle_cast_strips_const(node: Cursor<'_>) -> bool {
    let is_cstyle = node.kind() == K::CSTYLE_CAST_EXPR;
    let is_func_cast = node.kind() == K::CXX_FUNCTIONAL_CAST_EXPR && node.referenced().is_none();
    if !is_cstyle && !is_func_cast {
        return false;
    }
    let raw_children = node.children();
    let expr_ch: Vec<Cursor<'_>> = raw_children
        .iter()
        .copied()
        .filter(|c| {
            !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF)
                && !c.kind().is_attribute()
        })
        .collect();
    if expr_ch.len() != 1 {
        return false;
    }
    let sub = expr_ch[0];
    let mut s = strip_ref(sub.ty());
    let mut d = strip_ref(node.ty());
    let mut casts_to_ref = false;
    if is_cstyle {
        let toks = node.tokens();
        if toks.first().map(|t| t.spelling.as_str()) == Some("(") {
            let mut depth = 0usize;
            for t in &toks {
                match t.spelling.as_str() {
                    "(" => depth += 1,
                    ")" => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            break;
                        }
                    }
                    "&" | "&&" if depth == 1 => {
                        casts_to_ref = true;
                    }
                    _ => {}
                }
            }
        }
    }
    if !casts_to_ref {
        casts_to_ref = raw_children.iter().any(|c| match c.kind() {
            K::TYPE_REF => matches!(
                c.ty().canonical().kind(),
                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
            ),
            K::TEMPLATE_REF => c.referenced().is_some_and(|r| {
                r.children().into_iter().any(|ch| {
                    matches!(
                        ch.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    )
                })
            }),
            _ => false,
        });
    }
    if casts_to_ref && s.is_const_qualified() && !d.is_const_qualified() {
        return true;
    }
    loop {
        let sc = s.canonical();
        let dc = d.canonical();
        if sc.kind() == TK::POINTER && dc.kind() == TK::POINTER {
            let sp = sc.pointee();
            let dp = dc.pointee();
            if sp.is_const_qualified() && !dp.is_const_qualified() {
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

fn lambda_var_ref_names(lambda: Cursor<'_>) -> HashSet<String> {
    lambda
        .children()
        .into_iter()
        .filter(|c| c.kind() == K::VARIABLE_REF)
        .filter_map(|c| c.referenced().map(|r| r.spelling()).or_else(|| {
            let sp = c.spelling();
            (!sp.is_empty()).then_some(sp)
        }))
        .collect()
}

fn lambda_has_capture_children(lam: Cursor<'_>) -> bool {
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
            if init_tokens.is_empty() {
                !var_refs.contains(name)
            } else {
                let toks: Vec<&str> = init_tokens.iter().map(String::as_str).collect();
                let is_ident = |s: &str| {
                    !s.is_empty()
                        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        && !s.chars().next().unwrap().is_ascii_digit()
                };
                !matches!(
                    toks.as_slice(),
                    ["=", id] | ["(", id, ")"] | ["{", id, "}"] if is_ident(id)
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
        .any(|f| type_has_non_const_ref_field(f.ty(), 0))
}

pub fn var_is_reassigned(v: Cursor<'_>) -> bool {
    let Some(parent) = v.semantic_parent() else { return true };
    let v_usr = v.usr();
    let v_is_ptr = v.ty().canonical().kind() == TK::POINTER;
    parent.walk().into_iter().any(|n| match n.kind() {
        K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR => {
            if n.kind() == K::CXX_FUNCTIONAL_CAST_EXPR && cstyle_cast_strips_const(n) {
                return true;
            }
            let parts = call_parts(n);
            let non_const_method_on_v = !v_is_ptr
                && n.referenced().is_some_and(|r| r.kind() == K::CXX_METHOD && !r.is_const_method())
                && parts
                    .receiver
                    .is_some_and(|recv| lvalue_may_name_var(recv, &v_usr, v_is_ptr));
            if non_const_method_on_v {
                return true;
            }
            // Passing `v` (directly or through a compound lvalue like `flag ? v : q`)
            // to a non-const reference parameter can mutate `v`.
            let callee_params = n.referenced().map(|c| c.arguments()).unwrap_or_default();
            parts.args.iter().enumerate().any(|(idx, &arg)| {
                if !lvalue_may_name_var(arg, &v_usr, v_is_ptr) {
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
            type_has_non_const_ref_field(n.ty(), 0)
                && n.children()
                    .into_iter()
                    .filter(|c| {
                        !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !c.kind().is_attribute()
                    })
                    .any(|init| {
                        lvalue_may_name_var(init, &v_usr, v_is_ptr)
                            || (init.kind() == K::UNEXPOSED_EXPR
                                && init
                                    .children()
                                    .iter()
                                    .any(|&ch| lvalue_may_name_var(ch, &v_usr, v_is_ptr)))
                    })
        }
        K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
            type_has_non_const_ref_field(n.ty(), 0)
                && n.children().iter().any(|&elem| lvalue_may_name_var(elem, &v_usr, v_is_ptr))
        }
        // Fallback for any aggregate initializer libclang exposes as `UNEXPOSED_EXPR`.
        K::UNEXPOSED_EXPR => {
            type_has_non_const_ref_field(n.ty(), 0)
                && n.children().iter().any(|&elem| lvalue_may_name_var(elem, &v_usr, v_is_ptr))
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
        K::CSTYLE_CAST_EXPR => cstyle_cast_strips_const(n),
        K::CXX_DELETE_EXPR => {
            n.children().iter().any(|&c| lvalue_may_name_var(c, &v_usr, v_is_ptr))
        }
        K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && lvalue_may_name_var(ch[0], &v_usr, v_is_ptr)
                && ASSIGN_TOKENS.contains(&n.binary_operator_spelling().as_str())
        }
        K::UNARY_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && lvalue_may_name_var(ch[0], &v_usr, v_is_ptr)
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
                || {
                    let st = strip_ref(sub.ty()).canonical();
                    type_has_attr(st, "rust::lock")
                        || (is_pointer_like(st) && type_has_attr(st.pointee(), "rust::lock"))
                }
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
        let arg_ty = strip_ref(arg.ty()).canonical();
        let is_lock_arg = type_has_attr(arg_ty, "rust::lock")
            || (is_pointer_like(arg_ty) && type_has_attr(arg_ty.pointee(), "rust::lock"));
        if !is_lock_arg {
            continue;
        }
        let param_takes_non_const = match params.get(idx) {
            Some(param) => {
                let pt = param.ty().canonical();
                matches!(pt.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                    && !is_const_type(pt.pointee())
            }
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

/// Whether `callee`'s visible definition body (including header-defined inline
/// functions outside `TuEffects::local_fns`) transitively performs a manual
/// lock transition or constructs an `AlreadyAcquired` guard.
pub fn callee_body_has_manual_lock_transition(
    callee: Cursor<'_>,
    visited: &mut HashSet<String>,
    depth: usize,
) -> bool {
    if depth > 8 || callee.is_in_system_header() {
        return false;
    }
    let def = callee.definition().unwrap_or(callee);
    if !def.is_definition() {
        return false;
    }
    if matches!(def.kind(), K::CONSTRUCTOR | K::DESTRUCTOR) {
        let cls = owning_class(def);
        if decl_has_attr(cls, "rust::lock_guard") || decl_has_attr(cls, "rust::lock_release") {
            return false;
        }
    }
    let usr = def.usr();
    if !usr.is_empty() && !visited.insert(usr) {
        return false;
    }
    let parents = build_parents(def);
    let owner = if def.kind() != K::FUNCTION_DECL { owning_class(def) } else { None };
    for n in def.walk() {
        if n.kind() == K::LAMBDA_EXPR && lambda_has_nontrivial_init_capture(n) {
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
                && callee_body_has_manual_lock_transition(next_callee, visited, depth + 1)
            {
                return true;
            }
        }
    }
    false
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

