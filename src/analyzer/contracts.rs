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
    if ct.kind() == TK::RECORD
        && ct.fields().iter().any(|f| {
            matches!(
                f.ty().canonical().kind(),
                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
            )
        })
    {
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
    Named { by_ref: bool, name: String },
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
            ["&", name, ..] => IntroducerEntry::Named { by_ref: true, name: name.to_string() },
            [name, ..] => IntroducerEntry::Named { by_ref: false, name: name.to_string() },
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
        if let Some(IntroducerEntry::Named { by_ref, .. }) = entries
            .iter()
            .find(|e| matches!(e, IntroducerEntry::Named { name: n, .. } if *n == name))
        {
            return *by_ref;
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

pub(super) fn var_is_reassigned(v: Cursor<'_>) -> bool {
    let Some(parent) = v.semantic_parent() else { return true };
    let v_usr = v.usr();
    parent.walk().into_iter().any(|n| match n.kind() {
        K::CALL_EXPR => {
            let parts = call_parts(n);
            let non_const_method_on_v = v.ty().canonical().kind() != TK::POINTER
                && n.referenced().is_some_and(|r| r.kind() == K::CXX_METHOD && !r.is_const_method())
                && parts
                    .receiver
                    .is_some_and(|recv| strip_implicit(recv).referenced().is_some_and(|r| r.usr() == v_usr));
            if non_const_method_on_v {
                return true;
            }
            // Passing `v` directly to a non-const reference parameter (such as
            // `std::swap(runner, bg)` or `out_param(runner)`) can mutate `v`.
            let callee_params = n.referenced().map(|c| c.arguments()).unwrap_or_default();
            parts.args.iter().enumerate().any(|(idx, &arg)| {
                let clean = strip_implicit(arg);
                if clean.kind() != K::DECL_REF_EXPR
                    || !clean.referenced().is_some_and(|r| r.usr() == v_usr)
                {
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
            let kt = n.ty().canonical();
            matches!(kt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                && !is_const_type(kt.pointee())
                && n.children()
                    .into_iter()
                    .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF) && !c.kind().is_attribute())
                    .last()
                    .is_some_and(|init| {
                        let clean = strip_implicit(init);
                        clean.kind() == K::DECL_REF_EXPR
                            && clean.referenced().is_some_and(|r| r.usr() == v_usr)
                    })
        }
        K::LAMBDA_EXPR => {
            let mentions_v = n.walk().into_iter().any(|sub| {
                matches!(sub.kind(), K::VARIABLE_REF | K::DECL_REF_EXPR)
                    && sub.referenced().is_some_and(|r| r.usr() == v_usr)
            });
            mentions_v && lambda_captures_decl_by_ref(n, v)
        }
        K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && strip_implicit(ch[0]).referenced().is_some_and(|r| r.usr() == v_usr)
                && ASSIGN_TOKENS.contains(&n.binary_operator_spelling().as_str())
        }
        K::UNARY_OPERATOR => {
            let ch = n.children();
            !ch.is_empty()
                && strip_implicit(ch[0]).referenced().is_some_and(|r| r.usr() == v_usr)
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

/// A non-const call on a `rust::lock` own field (`Acquire`, `Release`,
/// `Try`): the holding state of that lock is then not derivable from the
/// `rust::lock_guard` / `rust::lock_release` locals in scope.
pub fn manual_lock_transition<'tu>(call: Cursor<'tu>, owner: Option<Cursor<'tu>>) -> Option<String> {
    let callee = call.referenced()?;
    if callee.kind() != K::CXX_METHOD || callee.is_const_method() {
        return None;
    }
    if !decl_has_attr(owning_class(callee), "rust::lock") {
        return None;
    }
    let recv = call_parts(call).receiver?;
    let f = own_field_ref(recv, owner).or_else(|| {
        recv.referenced()
            .filter(|r| r.kind() == K::FIELD_DECL && recv.kind() == K::MEMBER_REF_EXPR)
    })?;
    Some(f.spelling())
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

