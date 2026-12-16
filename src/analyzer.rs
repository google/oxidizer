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

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

use clang_sys::{
    AccessSpecifier, Cursor, CursorKey, CursorKind as K, EvalVal, StorageClass, TranslationUnit,
    Type, TypeKind as TK,
};

pub use crate::symbols::{
    begin_function_notes, merge_notes, note_assumption, take_assumptions, without_notes,
};
use crate::symbols::{note_assumptions, with_deferred_notes};

#[derive(Clone)]
pub struct AnalyzedFunc<'tu> {
    pub cursor: Cursor<'tu>,
    pub qname: String,
    pub mutated_fields: HashSet<String>,
    pub reassigned_fields: HashSet<String>,
    pub unverified_rawptr_fields: HashSet<String>,
    /// Non-owning pointer fields whose pointee liveness is accepted on a
    /// basis other than a static borrow, keyed by field name. The value is
    /// the assumption tag recorded when the function dereferences the field.
    pub rawptr_field_basis: HashMap<String, &'static str>,
}

thread_local! {
    /// Bind calls whose retention of their arguments is bounded by the
    /// hand-off of the bound value (`HandOff::Call`, `HandOff::Scoped`):
    /// the capture type carries the borrow's lifetime, so passing a
    /// pointer to them is not an escape. Set by the translator around the
    /// bind's thunk.
    static BOUNDED_BIND_CALLS: RefCell<HashSet<CursorKey>> = RefCell::new(HashSet::new());
}

pub fn set_bounded_bind_calls(keys: &[CursorKey]) {
    BOUNDED_BIND_CALLS.with(|b| b.borrow_mut().extend(keys.iter().copied()));
}

pub fn clear_bounded_bind_calls(keys: &[CursorKey]) {
    BOUNDED_BIND_CALLS.with(|b| {
        let mut b = b.borrow_mut();
        for k in keys {
            b.remove(k);
        }
    });
}

fn bind_retention_is_bounded(call: Cursor<'_>) -> bool {
    BOUNDED_BIND_CALLS.with(|b| b.borrow().contains(&call.key()))
}

/// Attributes a structured requirement record (a JSON object) to the
/// current function; `FunctionReport::requirements` lists them.
pub fn note_record(json: String) {
    note_assumption(format!("record:{json}"));
}

/// A JSON object describing one requirement: `subject` is `parameter`
/// (a callback parameter of this function), `hand_off` (a bind this body
/// handed to `callee`) or `producer`; `basis` is `declaration`, `body` or
/// `default`; `status` is `holds` (the body meets its declaration),
/// `mismatch`, `checked` (the hand-off check is in this verdict) or
/// `obligation` (left to the caller or producer).
pub fn requirement_record(
    subject: &str,
    name: &str,
    usr: &str,
    param_index: Option<usize>,
    req: &Requirement,
    basis: &str,
    status: &str,
) -> String {
    requirement_record_admitting(subject, name, usr, param_index, req, basis, status, &[])
}

/// `requirement_record` for a parameter that admits a weaker check under
/// a context: `admits` lists the contexts (`origin_post` for a
/// `rust::runs_on_target_sequence` parameter, `origin_reply` for a
/// `rust::reply_on_origin` one). A hand-off record states the `context`
/// it was checked under and the bounds that context `waived`; the linker
/// compares the two.
pub fn requirement_record_admitting(
    subject: &str,
    name: &str,
    usr: &str,
    param_index: Option<usize>,
    req: &Requirement,
    basis: &str,
    status: &str,
    admits: &[&str],
) -> String {
    let idx = param_index.map_or("null".to_string(), |i| i.to_string());
    let recv: Vec<String> = req.receivers.iter().map(|r| format!("\"{}\"", json_escape(r))).collect();
    let admits: Vec<String> = admits.iter().map(|a| format!("\"{a}\"")).collect();
    format!(
        "{{\"subject\": \"{subject}\", \"name\": \"{}\", \"usr\": \"{}\", \"param_index\": {idx}, \"bounds\": \"{}\", \"call_bounded\": {}, \"receivers\": [{}], \"origin_reply\": {}, \"basis\": \"{basis}\", \"status\": \"{status}\", \"context\": {}, \"waived\": \"{}\", \"admits\": [{}]}}",
        json_escape(name),
        json_escape(usr),
        req.bounds.normalized(),
        req.call_bounded,
        recv.join(", "),
        req.origin_reply,
        req.context.map_or("null".to_string(), |c| format!("\"{c}\"")),
        req.waived.normalized(),
        admits.join(", "),
    )
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

const ASSIGN_TOKENS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<=", ">>="];

pub fn is_func_kind(k: K) -> bool {
    matches!(
        k,
        K::CXX_METHOD
            | K::CONSTRUCTOR
            | K::DESTRUCTOR
            | K::FUNCTION_DECL
            | K::CONVERSION_FUNCTION
            | K::FUNCTION_TEMPLATE
    )
}

pub fn is_cast_kind(k: K) -> bool {
    matches!(
        k,
        K::UNEXPOSED_EXPR
            | K::PAREN_EXPR
            | K::CSTYLE_CAST_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CXX_CONST_CAST_EXPR
            | K::CXX_FUNCTIONAL_CAST_EXPR
    )
}

fn is_scope_kind(k: K) -> bool {
    matches!(k, K::NAMESPACE | K::LINKAGE_SPEC | K::UNEXPOSED_DECL)
}

pub fn type_decl(t: Type<'_>) -> Option<Cursor<'_>> {
    t.declaration()
        .filter(|d| d.kind() != K::NO_DECL_FOUND)
        .or_else(|| t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND))
}

fn collect_decl_annotations(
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
        for attr in crate::chrome::builtin_decl_contracts(cand) {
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

fn attr_matches(actual: &str, expected: &str) -> bool {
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
                || crate::chrome::builtin_decl_contracts(c)
                    .iter()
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

fn is_non_owning_view_decl(decl: Cursor<'_>) -> bool {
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

fn is_non_owning_type_depth(t: Type<'_>, depth: u32) -> bool {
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

fn collect_lock_fields_recursive(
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

fn owner_lock_fields(owner: Cursor<'_>) -> HashSet<String> {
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
fn handle_name(handle: Cursor<'_>) -> Option<String> {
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

fn var_is_reassigned(v: Cursor<'_>) -> bool {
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

fn is_current_sequence_expr(expr: Cursor<'_>) -> bool {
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

pub fn lex_normpath(path: &str) -> String {
    if path.is_empty() {
        return ".".to_string();
    }
    let is_abs = path.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            if is_abs {
                parts.pop();
            } else if let Some(&last) = parts.last() {
                if last != ".." {
                    parts.pop();
                } else {
                    parts.push("..");
                }
            } else {
                parts.push("..");
            }
        } else {
            parts.push(seg);
        }
    }
    if is_abs {
        if parts.is_empty() {
            "/".to_string()
        } else {
            format!("/{}", parts.join("/"))
        }
    } else if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join("/")
    }
}

pub fn abs_normpath(path: &str) -> String {
    let p = Path::new(path);
    let full = if p.is_absolute() {
        PathBuf::from(p)
    } else {
        std::env::current_dir().unwrap_or_default().join(p)
    };
    let mut parts: Vec<String> = Vec::new();
    for comp in full.components() {
        match comp {
            Component::RootDir => parts.clear(),
            Component::CurDir => {}
            Component::ParentDir => {
                parts.pop();
            }
            Component::Normal(c) => parts.push(c.to_string_lossy().into_owned()),
            Component::Prefix(pr) => parts.push(pr.as_os_str().to_string_lossy().into_owned()),
        }
    }
    if parts.is_empty() {
        "/".to_string()
    } else {
        format!("/{}", parts.join("/"))
    }
}

/// Enclosing namespaces, innermost first. Inline namespaces (libc++'s ABI
/// namespace `std::__Cr`) are transparent to lookup and are skipped.
pub fn qualified_namespaces(cursor: Cursor<'_>) -> Vec<String> {
    let mut names = Vec::new();
    let mut c = cursor.semantic_parent();
    while let Some(cur) = c {
        if cur.kind() == K::TRANSLATION_UNIT {
            break;
        }
        if cur.kind() == K::NAMESPACE && !cur.is_inline_namespace() {
            names.push(cur.spelling());
        }
        c = cur.semantic_parent();
    }
    names
}

pub fn owning_class(cursor: Cursor<'_>) -> Option<Cursor<'_>> {
    let mut c = cursor.semantic_parent();
    while let Some(cur) = c {
        if cur.kind() == K::TRANSLATION_UNIT {
            break;
        }
        if matches!(cur.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE) {
            return Some(cur);
        }
        c = cur.semantic_parent();
    }
    None
}

/// Whether `cursor` is a function template or is declared inside a class
/// template, so its parameter and member types are template-dependent.
pub fn in_dependent_context(cursor: Cursor<'_>) -> bool {
    let mut c = Some(cursor);
    while let Some(cur) = c {
        if cur.kind() == K::TRANSLATION_UNIT {
            break;
        }
        if matches!(
            cur.kind(),
            K::FUNCTION_TEMPLATE | K::CLASS_TEMPLATE | K::CLASS_TEMPLATE_PARTIAL_SPECIALIZATION
        ) {
            return true;
        }
        c = cur.semantic_parent();
    }
    false
}

pub fn qualified_name(cursor: Cursor<'_>) -> String {
    let sp = cursor.spelling();
    let mut parts = vec![if sp.is_empty() { "?".to_string() } else { sp }];
    let mut c = cursor.semantic_parent();
    while let Some(cur) = c {
        if cur.kind() == K::TRANSLATION_UNIT {
            break;
        }
        let s = cur.spelling();
        if !s.is_empty() {
            parts.push(s);
        }
        c = cur.semantic_parent();
    }
    parts.reverse();
    parts.join("::")
}

pub fn strip_implicit(mut c: Cursor<'_>) -> Cursor<'_> {
    while matches!(c.kind(), K::UNEXPOSED_EXPR | K::PAREN_EXPR) {
        let ch = c.children();
        if ch.len() != 1 {
            break;
        }
        c = ch[0];
    }
    c
}

/// Whether a value a method returns may have been reached through `this`:
/// a return expression, or a local it names (followed through the locals'
/// initializers), that mentions `this`, a member of the owner, or a call
/// to a non-static member. A method whose returns derive only from
/// parameters, statics and non-member calls returns nothing the owner's
/// constness covers.
pub fn returns_reach_this(fn_cursor: Cursor<'_>, body: Option<Cursor<'_>>) -> bool {
    let Some(body) = body else { return false };
    let mentions_this = |e: Cursor<'_>, locals_through_this: &HashSet<String>| {
        e.walk().into_iter().any(|n| match n.kind() {
            K::CXX_THIS_EXPR => true,
            K::MEMBER_REF_EXPR => n.referenced().is_some_and(|r| {
                r.kind() == K::FIELD_DECL
                    || (matches!(r.kind(), K::CXX_METHOD) && !r.is_static_method())
            }),
            // A member call with no written receiver is a call on `this`.
            K::CALL_EXPR => n
                .referenced()
                .is_some_and(|r| matches!(r.kind(), K::CXX_METHOD) && !r.is_static_method())
                && call_parts(n).receiver.is_none(),
            K::DECL_REF_EXPR => n.referenced().is_some_and(|r| locals_through_this.contains(&r.usr())),
            _ => false,
        })
    };
    // Locals whose initializer or subsequent assignment reaches `this`, to a
    // fixpoint over the body.
    let mut through: HashSet<String> = HashSet::new();
    let walked: Vec<Cursor<'_>> = body.walk();
    let decls: Vec<Cursor<'_>> =
        walked.iter().copied().filter(|n| n.kind() == K::VAR_DECL).collect();
    let assigns: Vec<(String, Cursor<'_>)> = walked
        .iter()
        .filter_map(|&n| match n.kind() {
            K::BINARY_OPERATOR if n.binary_operator_spelling() == "=" => {
                let ch = n.children();
                if ch.len() < 2 {
                    return None;
                }
                let lhs = strip_implicit(ch[0]);
                if lhs.kind() != K::DECL_REF_EXPR {
                    return None;
                }
                let r = lhs.referenced()?;
                matches!(r.kind(), K::VAR_DECL | K::PARM_DECL).then(|| (r.usr(), ch[1]))
            }
            K::CALL_EXPR if n.referenced().is_some_and(|c| c.spelling() == "operator=") => {
                let parts = call_parts(n);
                let recv = strip_implicit(parts.receiver?);
                if recv.kind() != K::DECL_REF_EXPR {
                    return None;
                }
                let r = recv.referenced()?;
                let rhs = *parts.args.first()?;
                matches!(r.kind(), K::VAR_DECL | K::PARM_DECL).then(|| (r.usr(), rhs))
            }
            _ => None,
        })
        .collect();
    loop {
        let before = through.len();
        for d in &decls {
            if through.contains(&d.usr()) {
                continue;
            }
            let init = d
                .children()
                .into_iter()
                .filter(|c| {
                    !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                        && !c.kind().is_attribute()
                })
                .last();
            if init.is_some_and(|i| mentions_this(i, &through)) {
                through.insert(d.usr());
            }
        }
        for (lhs_usr, rhs) in &assigns {
            if !through.contains(lhs_usr) && mentions_this(*rhs, &through) {
                through.insert(lhs_usr.clone());
            }
        }
        if through.len() == before {
            break;
        }
    }
    let _ = fn_cursor;
    body.walk().into_iter().filter(|n| n.kind() == K::RETURN_STMT).any(|r| {
        r.children().first().is_some_and(|e| mentions_this(*e, &through))
    })
}

/// `[[noreturn]]` (or `__attribute__((noreturn))`) on a function or
/// destructor, on any of its declarations.
pub fn is_noreturn(decl: Cursor<'_>) -> bool {
    let canon = decl.canonical();
    let attr_on = |d: Cursor<'_>| {
        d.children().into_iter().any(|ch| {
            ch.kind() == K::UNEXPOSED_ATTR && ch.tokens().iter().any(|t| t.spelling == "noreturn")
        })
    };
    attr_on(decl) || attr_on(canon) || decl.ty().spelling().contains("noreturn")
}

/// The expression never completes: it calls a `[[noreturn]]` function, or
/// constructs a temporary whose destructor is `[[noreturn]]` (the shape of
/// `NOTREACHED()` in a build that logs). Clang rejects a path that falls
/// off the end of a non-void function, so a body that ends in such a
/// statement is complete, and the thunk for it may be declared `-> !`.
pub fn expr_diverges(expr: Cursor<'_>) -> bool {
    let e = strip_implicit(expr);
    if e.kind() == K::CXX_THROW_EXPR {
        return true;
    }
    if e.kind() != K::CALL_EXPR {
        return false;
    }
    let Some(callee) = e.referenced() else { return false };
    if callee.kind() == K::CONSTRUCTOR {
        let Some(class) = callee.semantic_parent() else { return false };
        let class = class.definition().unwrap_or(class);
        return class.children().into_iter().any(|ch| ch.kind() == K::DESTRUCTOR && is_noreturn(ch));
    }
    is_noreturn(callee)
}

pub fn own_field_ref<'tu>(expr: Cursor<'tu>, owner: Option<Cursor<'tu>>) -> Option<Cursor<'tu>> {
    let owner = owner?;
    let e = strip_implicit(expr);
    if e.kind() != K::MEMBER_REF_EXPR {
        return None;
    }
    let r = e.referenced()?;
    if r.kind() != K::FIELD_DECL {
        return None;
    }
    let rc = owning_class(r)?;
    if rc.usr() != owner.usr() {
        return None;
    }
    let base = e.children();
    if base.is_empty() {
        return Some(r);
    }
    let b = strip_implicit(base[0]);
    if b.kind() == K::CXX_THIS_EXPR {
        return Some(r);
    }
    None
}

pub fn is_owning_field(field: Cursor<'_>) -> bool {
    !is_non_owning_type(field.ty())
}

pub fn root_field<'tu>(expr: Cursor<'tu>, owner: Option<Cursor<'tu>>) -> Option<Cursor<'tu>> {
    let e = strip_implicit(expr);
    if let Some(f) = own_field_ref(e, owner) {
        return if is_owning_field(f) { Some(f) } else { None };
    }
    let ch = e.children();
    if e.kind() == K::MEMBER_REF_EXPR && !ch.is_empty() {
        return root_field(ch[0], owner);
    }
    if matches!(e.kind(), K::UNARY_OPERATOR | K::ARRAY_SUBSCRIPT_EXPR) && !ch.is_empty() {
        return root_field(ch[0], owner);
    }
    if e.kind() == K::CALL_EXPR && !ch.is_empty() {
        let callee = e.referenced();
        let ret_ty = callee
            .map(|r| r.result_type())
            .filter(|t| t.kind() != TK::INVALID)
            .unwrap_or_else(|| e.ty());
        let callee_lb_params: Vec<bool> = callee
            .map(|c| {
                c.arguments()
                    .into_iter()
                    .map(|p| decl_has(Some(p), crate::attrs::ContractAttr::ClangLifetimeBound))
                    .collect()
            })
            .unwrap_or_default();
        let any_lb_param = callee_lb_params.iter().any(|&b| b);
        let method_borrows_self =
            decl_has(callee, crate::attrs::ContractAttr::ClangLifetimeBound)
                || decl_has(callee, crate::attrs::ContractAttr::RustBorrowsSelf);
        let returns_place =
            is_non_owning_type(ret_ty) || is_non_owning_type(e.ty()) || method_borrows_self || any_lb_param;
        if !returns_place {
            return None;
        }
        if any_lb_param
            && !is_non_owning_type(ret_ty)
            && !is_non_owning_type(e.ty())
            && !method_borrows_self
        {
            let parts = call_parts(e);
            for (idx, arg) in parts.args.into_iter().enumerate() {
                if callee_lb_params.get(idx).copied().unwrap_or(false) {
                    if let Some(r) = root_field(arg, owner) {
                        return Some(r);
                    }
                }
            }
            return None;
        }
        let m = strip_implicit(ch[0]);
        if m.kind() == K::MEMBER_REF_EXPR {
            let mc = m.children();
            return if mc.is_empty() { None } else { root_field(mc[0], owner) };
        }
        for c in ch.iter().skip(1) {
            if let Some(r) = root_field(*c, owner) {
                return Some(r);
            }
        }
    }
    None
}

pub fn mentions_rooted_field<'tu>(
    expr: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
) -> Option<Cursor<'tu>> {
    for n in expr.walk() {
        if let Some(f) = root_field(n, owner) {
            return Some(f);
        }
    }
    None
}

/// Facts about this translation unit's own function definitions that the
/// call-effect and escape rules consult when the callee is defined here.
#[derive(Default, Clone)]
pub struct TuEffects {
    /// USRs of every function defined in this TU.
    pub local_fns: HashSet<String>,
    /// TU-local functions whose bodies, transitively, contain no external
    /// call. Calling them has no effect beyond their declared receiver and
    /// parameter mutability.
    pub inert_fns: HashSet<String>,
    /// Per-parameter escape flags of TU-local functions: `true` when the
    /// pointer or reference parameter can be retained past the call.
    pub param_escapes: HashMap<String, Vec<bool>>,
    /// What the consumers a `rust::fn_mut` parameter or field of `this`
    /// reaches, in some function of this TU, require of its captures: the
    /// join of every hand-off found (`callback_value_is_handed`), grown
    /// monotonically by the fixpoint. Absent when no use leaves the TU.
    pub callback_param_reqs: HashMap<String, Requirement>,
    pub callback_field_reqs: HashMap<String, Requirement>,
    /// The contracts those requirements rest on, by the same keys: every
    /// callee declaration or TU-local body the value was handed to
    /// (`HandOffReport::deps`).
    pub callback_param_deps: HashMap<String, Vec<ContractDep>>,
    pub callback_field_deps: HashMap<String, Vec<ContractDep>>,
}

/// Annotations of wrapper types that hold their template argument by
fn decl_has_attr_matching(
    decl: Option<Cursor<'_>>,
    pred: impl Fn(&crate::attrs::ContractAttr) -> bool,
) -> bool {
    let Some(d) = decl else {
        return false;
    };
    for raw in decl_annotations(d) {
        if let Some(parsed) = crate::attrs::ContractAttr::parse(&raw) {
            if pred(&parsed) {
                if parsed.should_record_note() {
                    note_assumption(format!("contract:{}", parsed.canonical_name()));
                }
                return true;
            }
        }
    }
    false
}

fn type_has_attr_matching(
    t: Type<'_>,
    pred: impl Fn(&crate::attrs::ContractAttr) -> bool,
) -> bool {
    decl_has_attr_matching(t.declaration().filter(|d| d.kind() != K::NO_DECL_FOUND), &pred)
        || decl_has_attr_matching(
            t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND),
            &pred,
        )
}

/// How a standard library call reaches the objects named by a type. Decides
/// whether something behind a pointer counts as code the call can run.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CodeReach {
    /// A `const` method: pointees of raw pointers and pointer wrappers are
    /// neither destroyed nor invoked.
    Observe,
    /// A mutating method, constructor or destructor: pointees of owning
    /// wrappers can be destroyed; pointees of raw pointers still cannot.
    Mutate,
    /// A free function instantiated for the type: pointees of references
    /// and raw pointers are operated on directly.
    Value,
}

fn is_scalar_kind(k: TK) -> bool {
    (2..=23).contains(&k.0) || matches!(k, TK::ENUM | TK::NULLPTR)
}

pub fn is_user_record(d: Cursor<'_>) -> bool {
    matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE | K::UNION_DECL)
        && !d.is_in_system_header()
        && !decl_has_attr(Some(d), "rust::container")
}

/// Whether the record `def` may have its `Send` / `Sync` composed from its
/// members and bases. A record that carries any other `rust::` or
/// `gsl::Pointer` contract on its declaration or a base has a shadow of its
/// own (a handle, a callback, a guard, a cancelling owner) and is not
/// composed; a union is not composed because its members alias.
pub fn record_may_compose(def: Cursor<'_>) -> bool {
    if def.kind() == K::UNION_DECL
        || !def.is_definition()
        || type_has_own_attr(def.ty(), "rust::rc")
    {
        return false;
    }
    decl_annotations(def).iter().all(|a| {
        !crate::attrs::ContractAttr::parse(a)
            .is_some_and(|attr| attr.blocks_structural_composition())
    })
}

/// Whether the copy and move constructors and the destructor of the record
/// type `ct` are the defaulted ones (or deleted), read from the type so
/// that implicit template instantiations are seen. Constructors other
/// than copy and move do not matter: they run before the value exists.
pub fn special_members_are_defaulted(ct: Type<'_>) -> bool {
    let Some(d) = type_decl(ct) else {
        return false;
    };
    let def = d.definition().unwrap_or(d);
    let from_type = ct.methods();
    let members = if from_type.is_empty() { def.children() } else { from_type };
    members.into_iter().all(|ch| match ch.kind() {
        K::CONSTRUCTOR if ch.is_copy_constructor() || ch.is_move_constructor() => {
            let ctor = ch.definition().unwrap_or(ch);
            ctor.is_defaulted_method() || ctor.is_deleted_method()
        }
        K::DESTRUCTOR => {
            let dtor = ch.definition().unwrap_or(ch);
            dtor.is_defaulted_method()
                || dtor.is_deleted_method()
                || dtor.children().into_iter().any(|b| {
                    b.kind() == K::COMPOUND_STMT && b.children().is_empty()
                })
        }
        _ => true,
    })
}

/// Whether a standard library call instantiated for `t` can run code that
/// is not part of the standard library itself. True when `t`, a template
/// argument of `t`, or the object layout of `t` names a function type, a
/// member pointer, a polymorphic class or a class declared outside a system
/// header. Unknown shapes (incomplete types, unexpected kinds, deep nesting)
/// count as code. Standard library code that reaches user code through
/// global hooks rather than through its types (allocation failure handlers,
/// `std::terminate`) is assumed not to return into the caller.
fn trace_layout() -> bool {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACE.get_or_init(|| std::env::var_os("OXID_TRACE_LAYOUT").is_some())
}

/// Bound on nesting while following members and pointers. The `seen` set
/// already stops cycles; this only guards against pathological depth, and
/// node-based containers legitimately chain a dozen hops.
const LAYOUT_WALK_DEPTH_LIMIT: usize = 32;

pub fn type_may_carry_code(t: Type<'_>, reach: CodeReach) -> bool {
    let mut seen = HashSet::new();
    type_carries_code(t, reach, 0, &mut seen)
}

fn type_carries_code(
    t: Type<'_>,
    reach: CodeReach,
    depth: usize,
    seen: &mut HashSet<String>,
) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return false;
    }
    if matches!(k, TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        let p = ct.pointee().canonical();
        if matches!(p.kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO) {
            return true;
        }
        return match reach {
            CodeReach::Value => p.kind() != TK::VOID && type_carries_code(p, reach, depth + 1, seen),
            CodeReach::Observe | CodeReach::Mutate => false,
        };
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return type_carries_code(ct.array_element_type(), reach, depth + 1, seen);
    }
    if k == TK::ATOMIC {
        return type_carries_code(ct.atomic_value_type(), reach, depth + 1, seen);
    }
    if k != TK::RECORD {
        return true;
    }
    let Some(d) = type_decl(ct) else {
        return true;
    };
    if is_user_record(d) {
        return true;
    }
    let is_wrapper = type_has_attr_matching(ct, crate::attrs::ContractAttr::is_pointer_wrapper);
    let owns = type_has_attr_matching(ct, crate::attrs::ContractAttr::is_owning_wrapper);
    if is_wrapper && (reach == CodeReach::Observe || (reach == CodeReach::Mutate && !owns)) {
        return false;
    }
    let n = ct.num_template_arguments();
    if (0..n.max(0)).any(|i| {
        ct.template_argument_type(i as u32)
            .is_some_and(|a| type_carries_code(a, reach, depth + 1, seen))
    }) {
        return true;
    }
    if is_wrapper {
        return false;
    }
    record_layout_carries_code(d, depth + 1, seen)
}

/// Whether the object representation of the system class `d`, followed
/// through members, bases and pointers to other system classes, contains a
/// function pointer, member pointer, opaque `void*`, polymorphic class or
/// user class. This is what lets a type-erased callable or a reference
/// counted control block run code the template arguments do not mention.
/// Members are read from the record type, not the declaration cursor:
/// libclang does not visit the children of implicit template
/// instantiations.
pub fn record_layout_carries_code(d: Cursor<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let def = d.definition().unwrap_or(d);
    let usr = def.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return false;
    }
    if is_user_record(def) {
        return true;
    }
    let ty = def.ty().canonical();
    if ty.size_of() < 0 {
        if trace_layout() {
            eprintln!("[oxid-layout] {} incomplete ({})", ty.spelling(), ty.size_of());
        }
        return true;
    }
    let fields = ty.fields();
    let bases = ty.base_classes();
    let methods = ty.methods();
    if trace_layout() {
        eprintln!(
            "[oxid-layout] {} fields={:?} bases={:?} virtual={:?}",
            ty.spelling(),
            fields.iter().map(|c| (c.spelling(), c.ty().spelling())).collect::<Vec<_>>(),
            bases.iter().map(|c| c.ty().spelling()).collect::<Vec<_>>(),
            methods.iter().filter(|m| m.is_virtual_method()).map(|m| m.spelling()).collect::<Vec<_>>()
        );
    }
    if methods.iter().any(|m| m.is_virtual_method()) {
        return true;
    }
    if bases.iter().any(|b| type_decl(b.ty()).is_none_or(|bd| record_layout_carries_code(bd, depth + 1, seen))) {
        return true;
    }
    fields.iter().any(|f| field_type_carries_code(f.ty(), depth + 1, seen))
}

fn field_type_carries_code(t: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return false;
    }
    if matches!(k, TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        let p = ct.pointee().canonical();
        return match p.kind() {
            TK::VOID | TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO => true,
            TK::RECORD => match type_decl(p) {
                Some(pd) if is_user_record(pd) => false,
                Some(pd) => record_layout_carries_code(pd, depth + 1, seen),
                None => true,
            },
            _ => field_type_carries_code(p, depth + 1, seen),
        };
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return field_type_carries_code(ct.array_element_type(), depth + 1, seen);
    }
    if k == TK::ATOMIC {
        return field_type_carries_code(ct.atomic_value_type(), depth + 1, seen);
    }
    if k != TK::RECORD {
        if trace_layout() {
            eprintln!("[oxid-layout] field type {} kind {:?} unknown", ct.spelling(), k);
        }
        return true;
    }
    type_decl(ct).is_none_or(|d| record_layout_carries_code(d, depth + 1, seen))
}

fn is_move_ctor(callee: Cursor<'_>) -> bool {
    if callee.kind() != K::CONSTRUCTOR {
        return false;
    }
    let args = callee.arguments();
    args.len() == 1
        && args[0].ty().canonical().kind() == TK::RVALUEREFERENCE
        && type_decl(args[0].ty().canonical().pointee()).map(|d| d.usr())
            == owning_class(callee).map(|c| c.usr())
}

/// Annotations placed on reviewed vocabulary types. Their `const` methods are
/// observers that do not call back into arbitrary code.
pub fn call_receiver_is_self(call: Cursor<'_>, callee: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
    let ch = call.children();
    if let Some(&first) = ch.first() {
        let m = strip_implicit(first);
        if m.kind() == K::MEMBER_REF_EXPR && m.referenced().is_some_and(|r| r.usr() == callee.usr()) {
            let mc = m.children();
            let obj = mc.first().copied().map(strip_implicit);
            return obj.is_none_or(|o| o.kind() == K::CXX_THIS_EXPR);
        }
        if m.kind() == K::MEMBER_REF_EXPR {
            return false;
        }
    }
    match (owner, owning_class(callee)) {
        (Some(ow), Some(cl)) => cl.usr() == ow.usr(),
        _ => false,
    }
}

/// `std::move` / `std::forward` / `std::as_const` run no code and return
/// their argument under another type.
pub fn is_std_forwarding_fn(callee: Cursor<'_>) -> bool {
    matches!(callee.spelling().as_str(), "move" | "forward" | "as_const")
        && qualified_namespaces(callee) == ["std"]
}

/// Whether `t` is a sequence container (`std::vector`, `deque`, `list`,
/// `queue`, `stack`, `base::circular_deque`) whose element type is a
/// `rust::fn_mut` callback: a callback stored in it is followed like one
/// stored in a plain callback variable.
pub fn is_callback_container(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    let Some(d) = type_decl(ct) else { return false };
    let name = d.spelling();
    let name = name.split('<').next().unwrap_or(&name);
    let ns = qualified_namespaces(d);
    let first_ns = ns.first().map(String::as_str);
    let container = (first_ns == Some("std")
        && matches!(name, "vector" | "deque" | "list" | "queue" | "stack"))
        || crate::chrome::is_callback_container(first_ns, name);
    container && ct.num_template_arguments() > 0 && ct.template_argument_type(0).is_some_and(|e| type_has_attr(e, "rust::fn_mut"))
}

/// A method that puts its argument into the container it is called on.
fn is_container_insertion(callee: Cursor<'_>) -> bool {
    matches!(
        callee.spelling().as_str(),
        "push_back" | "emplace_back" | "push_front" | "emplace_front" | "push" | "emplace" | "insert"
    )
}

/// Whether a call to `callee`, a member or free function of a system-header
/// or `rust::container` type, can run code outside the library: a callback,
/// erased deleter, user constructor, destructor or comparison reachable
/// through the receiver's layout or the call's template and parameter types
/// (`type_may_carry_code`). Such code can reenter the caller and can store
/// any pointer argument it receives, so both the call-effect and the
/// retention rule use this one test.
fn system_callee_runs_foreign_code(callee: Cursor<'_>, cls: Option<Cursor<'_>>) -> bool {
    let is_instance_method = matches!(
        callee.kind(),
        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::CONSTRUCTOR | K::DESTRUCTOR
    ) && !callee.is_static_method();
    if is_instance_method {
        let Some(cls_ty) = cls.map(|c| c.ty()) else {
            return true;
        };
        if callee.kind() == K::CONSTRUCTOR && is_move_ctor(callee) {
            // Moving relocates what the object holds by value and leaves
            // pointees untouched.
            return type_decl(cls_ty)
                .is_none_or(|d| record_layout_carries_code(d, 0, &mut HashSet::new()));
        }
        let reach = if callee.is_const_method() { CodeReach::Observe } else { CodeReach::Mutate };
        // libclang exposes no template arguments on method cursors, so a
        // method template's callable argument (`std::thread`'s constructor)
        // is read from the instantiated parameter types. The reference is
        // stripped so a callable bound by reference still counts; a `T*`
        // parameter keeps raw-pointee semantics.
        return type_may_carry_code(cls_ty, reach)
            || callee.arguments().into_iter().any(|a| type_may_carry_code(strip_ref(a.ty()), reach));
    }
    callee
        .template_argument_types()
        .into_iter()
        .any(|t| type_may_carry_code(t, CodeReach::Value))
        || callee.arguments().into_iter().any(|a| type_may_carry_code(a.ty(), CodeReach::Value))
}

/// Classifies the effect of a call beyond what its receiver and parameter
/// types already express. `None` means the call is inert: it cannot reenter
/// the caller, run user code, or free memory it does not own. Anything else
/// is external and invalidates borrows that are live across the call.
///
/// A call is inert only under one of these rules:
/// - it targets a TU-local function whose body is inert (`TuEffects`);
/// - it is `std::move` / `std::forward` / `std::as_const`, which run no code;
/// - it is a method or constructor of a standard library type, or of a type
///   annotated `rust::container` (a library container that behaves like
///   one), and neither the receiver type nor the method's own template
///   arguments can carry code into it (`type_may_carry_code`): no function
///   type, member pointer, polymorphic class or user class is reachable
///   through the template arguments or the object layout, so no callback,
///   erased deleter, user constructor, destructor or comparison can run
///   inside it. A `const` method does not reach what the object merely
///   points at; a mutating one reaches what owning wrappers point at. A
///   free standard function is inert under the same condition on its own
///   template and parameter types;
/// - it is a method of a non-owning wrapper (`gsl::Pointer`, `rust::raw_ptr`,
///   `rust::weak`), which never run user code;
/// - it is a `const` method of another contract vocabulary type;
/// - it only moves or binds what it is given and every argument is a
///   type whose move runs no user code (`posted_arg_is_inert`): a
///   contract wrapper's constructor, `a.Then(b)` on a callback
///   (`composes_callback`), or a function carrying `rust::posts_only`
///   (it binds or moves its arguments and posts them; it runs nothing of
///   the caller's before returning).
///
/// `const` on an unknown callee is not evidence of anything: a const method
/// may still invoke callbacks or mutate through another alias.
pub fn classify_call(
    call: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    fx: &TuEffects,
) -> Option<(&'static str, String)> {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let verdict = classify_call_inner(call, owner, fx);
    if *TRACE.get_or_init(|| std::env::var_os("OXID_TRACE_CALLS").is_some()) {
        let callee = call.referenced().map(qualified_name).unwrap_or_default();
        eprintln!(
            "[oxid-call] line {} {} -> {}",
            call.location().line,
            callee,
            verdict.as_ref().map(|(k, _)| *k).unwrap_or("inert")
        );
    }
    verdict
}

fn classify_call_inner(
    call: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    fx: &TuEffects,
) -> Option<(&'static str, String)> {
    let Some(callee) = call.referenced() else {
        return Some(("indirect", call.spelling()));
    };
    let name = callee.spelling();
    let cls = owning_class(callee);
    let cls_name = cls.map(|c| c.spelling()).unwrap_or_default();
    let qualified = if cls_name.is_empty() { name.clone() } else { format!("{cls_name}::{name}") };
    let is_instance_method = matches!(
        callee.kind(),
        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::CONSTRUCTOR | K::DESTRUCTOR
    ) && !callee.is_static_method();

    if name == "Run" && decl_has_attr(cls, "rust::fn_mut") {
        return Some(("callback", qualified));
    }
    if name == "Notify" && decl_has_attr(cls, "rust::snapshot_iter") {
        return Some(("observer", qualified));
    }
    if decl_has_attr(cls, "rust::reentrant") || decl_has_attr(Some(callee), "rust::reentrant") {
        return Some(("reentrant", qualified));
    }

    let is_self_call = is_instance_method && call_receiver_is_self(call, callee, owner);
    let usr = callee.usr();
    if fx.local_fns.contains(&usr) {
        if is_self_call && callee.kind() == K::CXX_METHOD && !callee.is_const_method() {
            return Some(("self_mut", qualified));
        }
        return if fx.inert_fns.contains(&usr) { None } else { Some(("local_ext", qualified)) };
    }
    if is_self_call {
        return Some((
            if callee.is_const_method() { "self_const_ext" } else { "self_mut" },
            qualified,
        ));
    }

    if is_std_forwarding_fn(callee) {
        return None;
    }
    if callee.is_in_system_header() || decl_has_attr(cls, "rust::container") {
        if system_callee_runs_foreign_code(callee, cls) {
            return Some((if is_instance_method { "std_code" } else { "std_fn_code" }, qualified));
        }
        note_assumption("std_inert:layout");
        return None;
    }

    if decl_has_attr(cls, "gsl::Pointer")
        || decl_has_attr(cls, "rust::raw_ptr")
        || decl_has_attr(cls, "rust::weak")
    {
        return None;
    }
    let (contract_class, class_notes) = with_deferred_notes(|| {
        decl_has_attr_matching(cls, crate::attrs::ContractAttr::is_contract_class)
    });
    if is_instance_method && callee.is_const_method() && contract_class {
        note_assumptions(class_notes);
        return None;
    }
    // Library code that only moves or binds what it is given: a contract
    // wrapper's constructor (the move of a by-value callback parameter),
    // `a.Then(b)` on a callback, a `rust::posts_only` function.
    let (inert, rule_notes) = with_deferred_notes(|| {
        let posts_only = decl_has_attr(Some(callee), "rust::posts_only");
        let composes = composes_callback(callee, call.ty());
        let contract_ctor = callee.kind() == K::CONSTRUCTOR && contract_class;
        let defaulted_ctor = callee.kind() == K::CONSTRUCTOR
            && (callee.is_copy_constructor() || callee.is_move_constructor())
            && callee.is_defaulted_method()
            && special_members_are_inert(call.ty(), 0);
        (contract_ctor || defaulted_ctor || composes || posts_only)
            && call_args(call).into_iter().all(posted_arg_is_inert)
    });
    if inert {
        note_assumptions(class_notes);
        note_assumptions(rule_notes);
        return None;
    }
    if callee.is_virtual_method() {
        return Some(("virtual", qualified));
    }
    Some(("other", qualified))
}

/// Whether handing `arg` to a posting runs no user code: its type is plain
/// data or a pointer (bitwise copies; what a pointer may outlive is the
/// capture tuple's concern), a callback or a contract wrapper (whose moves
/// are library code), or a record whose copy, move and destruction reach
/// no user-provided special member (`special_members_are_inert`). A
/// `rust::send` marker says the value may cross to another thread, not
/// that copying it runs no caller code, so it plays no part here.
pub fn posted_arg_is_inert(arg: Cursor<'_>) -> bool {
    let t = strip_ref(arg.ty());
    if is_plain_data_type(t)
        || matches!(t.canonical().kind(), TK::POINTER | TK::MEMBERPOINTER)
        || type_has_attr_matching(t, crate::attrs::ContractAttr::is_contract_class)
    {
        return true;
    }
    special_members_are_inert(t, 0)
}

/// Whether copying, moving or destroying a `t` runs only code the standard
/// library or the compiler wrote: every user record in its layout has
/// implicit or defaulted copy and move constructors and destructor, and
/// every library record in its layout carries no code
/// (`type_may_carry_code`, `CodeReach::Mutate`). A record whose definition
/// is not visible counts as code.
pub fn special_members_are_inert(t: Type<'_>, depth: usize) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return false;
    }
    let t = strip_ref(t);
    if is_plain_data_type(t) || matches!(t.canonical().kind(), TK::POINTER | TK::MEMBERPOINTER) {
        return true;
    }
    let Some(d) = type_decl(t.canonical()) else {
        return false;
    };
    let d = d.definition().unwrap_or(d);
    if !is_user_record(d) {
        if value_is_stateless(t) {
            note_assumption("std_inert:stateless");
            return true;
        }
        // A `rust::owns_args` container's copy, move and destruction run the
        // library and the special members of the values it holds, so they
        // are inert when those are, whatever element type the layout names.
        if type_has_attr(t, "rust::owns_args") || decl_has_attr(Some(d), "rust::container") {
            let ct = t.canonical();
            let n = ct.num_template_arguments().max(0) as u32;
            let args_inert =
                (0..n).all(|i| ct.template_argument_type(i).is_none_or(|a| special_members_are_inert(a, depth + 1)));
            if args_inert {
                note_assumption("std_inert:owns_args");
                return true;
            }
            return false;
        }
        if type_may_carry_code(t, CodeReach::Mutate) {
            return false;
        }
        note_assumption("std_inert:layout");
        return true;
    }
    if !d.is_definition() {
        return false;
    }
    // An audited value type (`base::FilePath`): its special members are
    // user-provided but run only its own library.
    if type_has_own_attr(t, "rust::inert_copy") {
        return true;
    }
    let inert = d.children().into_iter().all(|ch| match ch.kind() {
        K::CONSTRUCTOR if ch.is_copy_constructor() || ch.is_move_constructor() => {
            ch.is_defaulted_method() || ch.is_deleted_method()
        }
        K::DESTRUCTOR => ch.is_defaulted_method() || ch.is_deleted_method(),
        K::FIELD_DECL | K::CXX_BASE_SPECIFIER => special_members_are_inert(ch.ty(), depth + 1),
        _ => true,
    });
    if inert {
        note_assumption("special_members:defaulted");
    }
    inert
}

/// `a.Then(b)` on a `rust::fn_mut` type: a named instance method of a
/// callback whose result is again a callback. It binds its operands without
/// running either of them. `operator=` also returns the callback type but
/// stores its operand (`callback_sink` records that as `Stored`).
fn composes_callback(callee: Cursor<'_>, result: Type<'_>) -> bool {
    callee.kind() == K::CXX_METHOD
        && !callee.is_static_method()
        && !callee.spelling().starts_with("operator")
        && decl_has_attr(owning_class(callee), "rust::fn_mut")
        && type_has_attr(strip_ref(result), "rust::fn_mut")
}

/// Computes `TuEffects` for the TU-local functions by fixpoint: a function
/// is inert while no call in its body is external, a parameter escapes
/// once any flow of it reaches a retaining callee, and a callback parameter
/// or field is handed once any use of it reaches code outside the TU.
pub fn compute_tu_effects<'tu>(funcs: &[AnalyzedFunc<'tu>]) -> TuEffects {
    let mut fx = TuEffects::default();
    let header_inlines = crate::kernel::collect_reachable_header_inlines(funcs);
    let bodies: Vec<(String, Cursor<'tu>, Option<Cursor<'tu>>, Vec<String>)> = funcs
        .iter()
        .chain(header_inlines.iter())
        .map(|f| {
            let owner = if f.cursor.kind() != K::FUNCTION_DECL { owning_class(f.cursor) } else { None };
            let params: Vec<String> = f.cursor.arguments().iter().map(|a| a.usr()).collect();
            (f.cursor.usr(), f.cursor, owner, params)
        })
        .collect();
    for (usr, _, _, params) in &bodies {
        fx.local_fns.insert(usr.clone());
        fx.inert_fns.insert(usr.clone());
        fx.param_escapes.insert(usr.clone(), vec![false; params.len()]);
    }
    loop {
        let mut changed = false;
        for (usr, cursor, owner, params) in &bodies {
            begin_function_notes(usr);
            let parents = build_parents(*cursor);
            let is_inert = cursor
                .walk()
                .into_iter()
                .filter(|n| n.kind() == K::CALL_EXPR)
                .all(|n| classify_call(n, *owner, &fx).is_none());
            if !is_inert && fx.inert_fns.remove(usr) {
                changed = true;
            }
            let escaping = escaping_sources(*cursor, *cursor, *owner, &parents, &fx, &|u| params.iter().any(|p| p == u));
            if let Some(flags) = fx.param_escapes.get_mut(usr) {
                for (i, p) in params.iter().enumerate() {
                    if escaping.contains(p) && !flags[i] {
                        flags[i] = true;
                        changed = true;
                    }
                }
            }
            for n in cursor.walk() {
                if !matches!(n.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR) {
                    continue;
                }
                let Some(d) = own_storage_decl(n, *owner) else { continue };
                let d_usr = d.usr();
                let is_param = match d.kind() {
                    K::PARM_DECL if params.contains(&d_usr) => true,
                    K::FIELD_DECL => false,
                    _ => continue,
                };
                if !type_has_attr(strip_ref(d.ty()), "rust::fn_mut") && !is_callback_container(d.ty()) {
                    continue;
                }
                let report = callback_value_is_handed(*cursor, &parents, n, *owner, &fx);
                let Some(found) = report.requirement else { continue };
                let (reqs, deps) = if is_param {
                    (&mut fx.callback_param_reqs, &mut fx.callback_param_deps)
                } else {
                    (&mut fx.callback_field_reqs, &mut fx.callback_field_deps)
                };
                let joined = match reqs.get(&d_usr) {
                    Some(prev) => prev.join(&found),
                    None => found,
                };
                if reqs.get(&d_usr) != Some(&joined) {
                    reqs.insert(d_usr.clone(), joined);
                    changed = true;
                }
                let known = deps.entry(d_usr).or_default();
                for dep in report.deps {
                    if !known.contains(&dep) {
                        known.push(dep);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    fx
}

pub type Parents<'tu> = HashMap<CursorKey, Cursor<'tu>>;

pub fn build_parents(root: Cursor<'_>) -> Parents<'_> {
    let mut parents = HashMap::new();
    let mut stack = vec![root];
    while let Some(c) = stack.pop() {
        for ch in c.children() {
            parents.insert(ch.key(), c);
            stack.push(ch);
        }
    }
    parents
}

pub fn parent_of<'tu>(parents: &Parents<'tu>, c: Cursor<'tu>) -> Option<Cursor<'tu>> {
    parents.get(&c.key()).copied()
}

pub fn strip_up<'tu>(parents: &Parents<'tu>, mut c: Cursor<'tu>) -> Option<Cursor<'tu>> {
    let mut p = parent_of(parents, c);
    while let Some(cur_p) = p {
        if !is_cast_kind(cur_p.kind()) {
            break;
        }
        c = cur_p;
        p = parent_of(parents, c);
    }
    p
}

/// If `lhs` (after implicit casts) is the left operand of an assignment or
/// compound assignment, returns the right operand. Overloaded
/// `operator=` / `operator@=` calls are included because [over.match.oper]/2
/// gives them the built-in operator's sequencing.
pub fn assignment_rhs_of_lhs<'tu>(parents: &Parents<'tu>, lhs: Cursor<'tu>) -> Option<Cursor<'tu>> {
    let mut c = lhs;
    let mut p = parent_of(parents, c)?;
    while is_cast_kind(p.kind()) {
        c = p;
        p = parent_of(parents, c)?;
    }
    let is_assign = match p.kind() {
        K::BINARY_OPERATOR => p.binary_operator_spelling() == "=",
        K::COMPOUND_ASSIGN_OPERATOR => true,
        K::CALL_EXPR => p.referenced().is_some_and(|r| {
            let s = r.spelling();
            s.strip_prefix("operator")
                .is_some_and(|op| op.ends_with('=') && !matches!(op, "==" | "!=" | "<=" | ">=" | "<=>"))
        }),
        _ => false,
    };
    if !is_assign {
        return None;
    }
    let callee_usr = p.referenced().map(|r| r.usr());
    let operands: Vec<Cursor<'tu>> = p
        .children()
        .into_iter()
        .filter(|ch| {
            !(p.kind() == K::CALL_EXPR
                && ch.kind() == K::DECL_REF_EXPR
                && ch.referenced().map(|r| r.usr()) == callee_usr)
        })
        .collect();
    if operands.len() != 2 || operands[0].key() != c.key() {
        return None;
    }
    Some(operands[1])
}

pub fn pointee_decl(t: Type<'_>) -> Option<Cursor<'_>> {
    let t = t.canonical();
    if matches!(t.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        return t.pointee().declaration();
    }
    if t.num_template_arguments() > 0 {
        if let Some(a) = t.template_argument_type(0) {
            return a.declaration();
        }
    }
    None
}

pub fn non_owning_ptr(field: Cursor<'_>) -> bool {
    let t = field.ty();
    if matches!(t.canonical().kind(), TK::POINTER | TK::LVALUEREFERENCE) {
        return true;
    }
    type_has_attr(t, "rust::raw_ptr")
}

/// Bits of enumerators carrying `rust::unverified_trait` in the enum `t`.
fn unverified_trait_mask(t: Type<'_>) -> i64 {
    let ct = t.canonical();
    if ct.kind() != TK::ENUM {
        return 0;
    }
    let Some(decl) = ct.declaration().and_then(|d| d.definition().or(Some(d))) else {
        return 0;
    };
    decl.children()
        .into_iter()
        .filter(|c| c.kind() == K::ENUM_CONSTANT_DECL)
        .filter(|c| {
            c.children().iter().any(|a| a.attr_name().as_deref() == Some("rust::unverified_trait"))
                || crate::chrome::builtin_decl_contracts(*c).contains(&"rust::unverified_trait")
        })
        .fold(0, |m, c| m | c.enum_value())
}

/// Whether every non-type template argument of the wrapper instantiation `t`
/// stays clear of the `rust::unverified_trait` enumerators of its parameter
/// type. libclang does not visit members of implicit instantiations, so the
/// arguments are read from the specialization cursor itself; an argument that
/// cannot be read fails closed.
fn wrapper_traits_verified(t: Type<'_>) -> bool {
    let Some(spec) = t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND) else {
        return false;
    };
    let Some(tmpl) = spec.specialized_template() else {
        return true;
    };
    let params: Vec<Cursor<'_>> = tmpl
        .children()
        .into_iter()
        .filter(|c| {
            matches!(
                c.kind(),
                K::TEMPLATE_TYPE_PARAMETER | K::TEMPLATE_NON_TYPE_PARAMETER | K::TEMPLATE_TEMPLATE_PARAMETER
            )
        })
        .collect();
    params.iter().enumerate().all(|(idx, param)| {
        if param.kind() != K::TEMPLATE_NON_TYPE_PARAMETER {
            return true;
        }
        let mask = unverified_trait_mask(param.ty());
        if mask == 0 {
            return true;
        }
        spec.integral_template_argument(idx as u32).is_some_and(|v| v & mask == 0)
    })
}

/// Whether `field` is a `raw_ptr` / `raw_ref` whose traits leave the
/// runtime protections (BackupRefPtr quarantine, dangling pointer
/// detection) in force. This is not a static proof of liveness: a
/// dereference through such a field is accepted on the assumption that the
/// build enables those protections, which the report records as
/// `pointee_liveness:raw_ptr_runtime_protection`.
pub fn raw_ptr_traits_allow_runtime_protection(field: Cursor<'_>) -> bool {
    let t = field.ty();
    type_has_attr(t, "rust::raw_ptr") && wrapper_traits_verified(t)
}

pub fn is_singleton_class(decl: Option<Cursor<'_>>) -> bool {
    let Some(decl) = decl else {
        return false;
    };
    let d = decl.definition().unwrap_or(decl);
    decl_has_attr(Some(d), "rust::scoped_to(process)")
}

fn is_context_region(decl: Option<Cursor<'_>>) -> bool {
    decl_has_attr(decl, "rust::region(context)")
}

fn inherited_fields(owner: Cursor<'_>) -> HashMap<String, Cursor<'_>> {
    let mut out = HashMap::new();
    let d = owner.definition().unwrap_or(owner);
    let mut stack = vec![d];
    let mut seen = HashSet::new();
    while let Some(c) = stack.pop() {
        let base_tys: Vec<Type<'_>> = c
            .children()
            .into_iter()
            .filter(|ch| ch.kind() == K::CXX_BASE_SPECIFIER)
            .map(|ch| ch.ty())
            .chain(c.ty().canonical().base_classes().into_iter().map(|b| b.ty()))
            .collect();
        for bt in base_tys {
            let Some(b_decl) = type_decl(bt) else {
                continue;
            };
            let b = b_decl.definition().unwrap_or(b_decl);
            let usr = b.usr();
            if !usr.is_empty() && !seen.insert(usr) {
                continue;
            }
            stack.push(b);
            for f in b.children().into_iter().chain(bt.canonical().fields()) {
                if f.kind() == K::FIELD_DECL && f.access_specifier() != AccessSpecifier::PRIVATE {
                    out.entry(f.spelling()).or_insert(f);
                }
            }
        }
    }
    out
}

fn method_has_delete_this(c: Cursor<'_>) -> bool {
    if c.kind() == K::DESTRUCTOR {
        return false;
    }
    for n in c.walk() {
        if n.kind() == K::CXX_DELETE_EXPR
            && n.children().into_iter().map(strip_implicit).any(|x| x.kind() == K::CXX_THIS_EXPR)
        {
            return true;
        }
    }
    false
}

pub fn is_ancestor_of<'tu>(parents: &Parents<'tu>, anc: Cursor<'tu>, mut cur: Cursor<'tu>) -> bool {
    let anc_key = anc.key();
    while cur.key() != anc_key {
        let Some(p) = parent_of(parents, cur) else {
            return false;
        };
        cur = p;
    }
    true
}

fn call_filtered_children<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    call.children()
        .into_iter()
        .filter(|c| {
            !matches!(
                c.kind(),
                K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF | K::PARM_DECL
            )
        })
        .collect()
}

fn operator_call_first_operand<'tu>(raw_ch: &[Cursor<'tu>]) -> Option<Cursor<'tu>> {
    let first = strip_implicit(*raw_ch.first()?);
    if matches!(first.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR)
        && first.spelling().starts_with("operator")
    {
        raw_ch.get(1).copied()
    } else {
        raw_ch.first().copied()
    }
}

fn pointee_chain_is_const(mut ty: Type<'_>) -> bool {
    for _ in 0..8 {
        let ct = strip_ref(ty).canonical();
        if !is_const_type(ct) {
            return false;
        }
        if ct.kind() == TK::POINTER {
            ty = ct.pointee();
        } else if (type_has_attr(ct, "rust::raw_ptr") || type_has_attr(ct, "rust::raw_ref"))
            && ct.num_template_arguments() > 0
        {
            let Some(inner) = ct.template_argument_type(0) else {
                return false;
            };
            ty = inner;
        } else {
            return true;
        }
    }
    false
}

fn subobject_lvalue_mutates(sub: Cursor<'_>, parents: &Parents<'_>, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    if direct_node_mutation_depth(sub, parents, depth + 1).0
        || passed_to_nonconst_param(sub, parents)
    {
        return true;
    }
    let Some(up) = strip_up(parents, sub) else {
        return false;
    };
    let is_star_deref = (up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "*")
        || (up.kind() == K::CALL_EXPR
            && up.spelling() == "operator*"
            && operator_call_first_operand(&call_filtered_children(up))
                .is_some_and(|op0| is_ancestor_of(parents, op0, sub)));
    if is_star_deref && subobject_lvalue_mutates(up, parents, depth + 1) {
        return true;
    }
    let mem_target = if up.kind() == K::MEMBER_REF_EXPR {
        Some(up)
    } else if up.kind() == K::CALL_EXPR
        && up.spelling() == "operator->"
        && operator_call_first_operand(&call_filtered_children(up))
            .is_some_and(|op0| is_ancestor_of(parents, op0, sub))
    {
        strip_up(parents, up).filter(|c| c.kind() == K::MEMBER_REF_EXPR)
    } else {
        None
    };
    if let Some(mem_c) = mem_target {
        if let Some(m) = mem_c.referenced() {
            if matches!(
                m.kind(),
                K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
            ) {
                return !m.is_const_method();
            }
            if m.kind() == K::FIELD_DECL && subobject_lvalue_mutates(mem_c, parents, depth + 1) {
                return true;
            }
        }
    }
    false
}

fn direct_node_mutation(node: Cursor<'_>, parents: &Parents<'_>) -> (bool, bool) {
    direct_node_mutation_depth(node, parents, 0)
}

fn direct_node_mutation_depth(
    node: Cursor<'_>,
    parents: &Parents<'_>,
    depth: usize,
) -> (bool, bool) {
    if depth > 8 {
        return (true, false);
    }
    let Some(up) = strip_up(parents, node) else {
        return (false, false);
    };
    match up.kind() {
        K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
            let op = up.binary_operator_spelling();
            if ASSIGN_TOKENS.contains(&op.as_str())
                && up
                    .children()
                    .first()
                    .is_some_and(|&lhs| is_ancestor_of(parents, lhs, node))
            {
                return (true, op == "=");
            }
        }
        K::UNARY_OPERATOR => {
            let op = up.unary_operator_spelling();
            if matches!(op.as_str(), "++" | "--") {
                return (true, false);
            }
            if op == "&" {
                let up_ct = up.ty().canonical();
                if up_ct.kind() == TK::POINTER && pointee_chain_is_const(up_ct.pointee()) {
                    return (false, false);
                }
                return (true, true);
            }
        }
        K::ARRAY_SUBSCRIPT_EXPR => {
            if up
                .children()
                .first()
                .is_some_and(|&base| is_ancestor_of(parents, base, node))
            {
                if pointee_chain_is_const(up.ty())
                    && !subobject_lvalue_mutates(up, parents, depth + 1)
                {
                    return (false, false);
                }
                return (true, false);
            }
        }
        K::CALL_EXPR => {
            let sp = up.spelling();
            if let Some(op_suffix) = sp.strip_prefix("operator") {
                let raw_ch = call_filtered_children(up);
                if operator_call_first_operand(&raw_ch)
                    .is_some_and(|op0| is_ancestor_of(parents, op0, node))
                {
                    if ASSIGN_TOKENS.contains(&op_suffix) {
                        return (true, op_suffix == "=");
                    }
                    if matches!(op_suffix, "++" | "--") {
                        return (true, false);
                    }
                    if op_suffix == "[]" {
                        if up.referenced().is_some_and(|m| m.is_const_method())
                            && pointee_chain_is_const(up.ty())
                            && !subobject_lvalue_mutates(up, parents, depth + 1)
                        {
                            return (false, false);
                        }
                        return (true, false);
                    }
                }
            }
        }
        _ => {}
    }
    (false, false)
}

/// Children of a call split into the callee reference, the receiver of a
/// non-static member call, and the arguments in parameter order. libclang
/// places the callee reference first for ordinary and member calls, but
/// between the operands for operator calls (`a = b` is `[a, operator=, b]`);
/// constructor calls have no callee child.
pub struct CallParts<'tu> {
    pub callee_ref: Option<Cursor<'tu>>,
    pub receiver: Option<Cursor<'tu>>,
    pub args: Vec<Cursor<'tu>>,
}

pub fn call_parts<'tu>(call: Cursor<'tu>) -> CallParts<'tu> {
    let raw = call_filtered_children(call);
    let callee = call.referenced();
    let is_member = callee.is_some_and(|c| {
        matches!(c.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION) && !c.is_static_method()
    });
    let callee_idx = raw.iter().enumerate().position(|(i, c)| {
        let s = strip_implicit(*c);
        matches!(s.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR)
            && s.referenced().is_some_and(|r| {
                is_func_kind(r.kind()) && (i == 0 || callee.is_some_and(|k| k.usr() == r.usr()))
            })
    });
    match callee_idx {
        Some(0) => {
            let s = strip_implicit(raw[0]);
            let receiver = (is_member && s.kind() == K::MEMBER_REF_EXPR)
                .then(|| s.children().first().copied())
                .flatten();
            CallParts { callee_ref: Some(raw[0]), receiver, args: raw[1..].to_vec() }
        }
        Some(1) => {
            let mut args = raw[2..].to_vec();
            let receiver = if is_member {
                Some(raw[0])
            } else {
                args.insert(0, raw[0]);
                None
            };
            CallParts { callee_ref: Some(raw[1]), receiver, args }
        }
        _ => CallParts { callee_ref: None, receiver: None, args: raw },
    }
}

/// The argument expressions of `call`, without the callee and receiver.
pub fn call_args<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    call_parts(call).args
}

pub fn call_arg_param_pairs<'tu>(call: Cursor<'tu>) -> Vec<(Cursor<'tu>, Cursor<'tu>)> {
    let Some(callee) = call.referenced() else {
        return Vec::new();
    };
    call_parts(call).args.into_iter().zip(callee.arguments()).collect()
}

fn passed_to_nonconst_param(node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    let Some(up_c) = strip_up(parents, node) else {
        return false;
    };
    if up_c.kind() != K::CALL_EXPR {
        return false;
    }
    for (arg_c, parm_c) in call_arg_param_pairs(up_c) {
        if is_ancestor_of(parents, arg_c, node) {
            let pt = parm_c.ty().canonical();
            if matches!(pt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
                && !pt.pointee().is_const_qualified()
            {
                return true;
            }
        }
    }
    false
}

pub fn scalar_decl_ref_is_borrowed(ref_node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    let Some(up) = strip_up(parents, ref_node) else {
        return false;
    };
    if up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "&" {
        return true;
    }
    if up.kind() == K::CALL_EXPR {
        for (arg_c, parm_c) in call_arg_param_pairs(up) {
            if is_ancestor_of(parents, arg_c, ref_node)
                && parm_c.ty().canonical().kind() == TK::LVALUEREFERENCE
            {
                return true;
            }
        }
    }
    false
}

pub fn member_or_deref_mutates(ref_node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if let Some(up) = strip_up(parents, ref_node) {
        let is_star_deref = (up.kind() == K::UNARY_OPERATOR
            && up.unary_operator_spelling() == "*")
            || (up.kind() == K::CALL_EXPR
                && up.spelling() == "operator*"
                && operator_call_first_operand(&call_filtered_children(up))
                    .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node)));
        if is_star_deref {
            if direct_node_mutation(up, parents).0 || passed_to_nonconst_param(up, parents) {
                return true;
            }
            if let Some(up_d) = strip_up(parents, up) {
                if up_d.kind() == K::MEMBER_REF_EXPR && member_ref_mutates(up_d, parents) {
                    return true;
                }
            }
        }

        let mem_target = if up.kind() == K::MEMBER_REF_EXPR {
            Some(up)
        } else if up.kind() == K::CALL_EXPR
            && up.spelling() == "operator->"
            && operator_call_first_operand(&call_filtered_children(up))
                .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node))
        {
            strip_up(parents, up).filter(|c| c.kind() == K::MEMBER_REF_EXPR)
        } else {
            None
        };
        if let Some(mem_c) = mem_target {
            if member_ref_mutates(mem_c, parents) {
                return true;
            }
        }
    }

    let is_ref_or_ptr = ref_node.referenced().is_some_and(|r| {
        let ct = r.ty().canonical();
        matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
    });
    let is_nonconst_ref_or_ptr = ref_node.referenced().is_some_and(|r| {
        let ct = r.ty().canonical();
        matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
            && !ct.pointee().is_const_qualified()
    });
    if is_nonconst_ref_or_ptr {
        if ref_node
            .referenced()
            .is_some_and(|r| r.ty().canonical().kind() == TK::LVALUEREFERENCE)
            && direct_node_mutation(ref_node, parents).0
        {
            return true;
        }
        if passed_to_nonconst_param(ref_node, parents) {
            return true;
        }
    } else if !is_ref_or_ptr
        && ref_node
            .referenced()
            .is_some_and(|r| !is_const_type(r.ty()))
    {
        if passed_to_nonconst_param(ref_node, parents) {
            return true;
        }
        if let Some(up) = strip_up(parents, ref_node) {
            if up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "&" {
                if passed_to_nonconst_param(up, parents) || direct_node_mutation(up, parents).0 {
                    return true;
                }
            } else if direct_node_mutation(ref_node, parents).0 {
                return true;
            }
        }
    }
    false
}

fn member_ref_mutates(mem_c: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if let Some(m) = mem_c.referenced() {
        if matches!(
            m.kind(),
            K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
        ) {
            return !m.is_const_method();
        }
        if m.kind() == K::FIELD_DECL {
            if direct_node_mutation(mem_c, parents).0 || passed_to_nonconst_param(mem_c, parents) {
                return true;
            }
            if m.ty().canonical().kind() != TK::POINTER {
                if let Some(up) = strip_up(parents, mem_c) {
                    if up.kind() == K::MEMBER_REF_EXPR {
                        return member_ref_mutates(up, parents);
                    }
                }
            }
        }
    }
    false
}

pub fn field_use(
    ref_node: Cursor<'_>,
    field: Cursor<'_>,
    parents: &Parents<'_>,
) -> (bool, bool, bool) {
    let (mut mutate, mut reassign) = direct_node_mutation(ref_node, parents);
    let mut deref = false;
    let field_ck = field.ty().canonical().kind();

    if let Some(up_c) = strip_up(parents, ref_node) {
        if up_c.kind() == K::MEMBER_REF_EXPR {
            if field_ck == TK::POINTER {
                if non_owning_ptr(field) {
                    deref = true;
                }
            } else {
                if non_owning_ptr(field) && field.ty().kind() == TK::LVALUEREFERENCE {
                    deref = true;
                }
                if let Some(m) = up_c.referenced() {
                    if matches!(
                        m.kind(),
                        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
                    ) && !m.is_const_method()
                    {
                        mutate = true;
                        if non_owning_ptr(field) || is_unique_ptr_type(field.ty()) {
                            reassign = true;
                        }
                    }
                }
            }
        } else if up_c.kind() == K::UNARY_OPERATOR
            && up_c.unary_operator_spelling() == "*"
            && non_owning_ptr(field)
        {
            deref = true;
        } else if up_c.kind() == K::ARRAY_SUBSCRIPT_EXPR
            && up_c
                .children()
                .first()
                .is_some_and(|&base| is_ancestor_of(parents, base, ref_node))
            && non_owning_ptr(field)
        {
            deref = true;
        } else if up_c.kind() == K::CALL_EXPR
            && matches!(up_c.spelling().as_str(), "operator->" | "operator*" | "operator[]")
            && operator_call_first_operand(&call_filtered_children(up_c))
                .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node))
            && non_owning_ptr(field)
        {
            deref = true;
        }
    }

    if member_or_deref_mutates(ref_node, parents) {
        mutate = true;
    }
    (mutate, reassign, deref)
}

pub fn local_defs<'tu>(
    tu: &'tu TranslationUnit<'_>,
    allowed: &HashSet<String>,
) -> Vec<Cursor<'tu>> {
    let mut out = Vec::new();
    let mut stack = vec![tu.cursor()];
    while let Some(c) = stack.pop() {
        for ch in c.children() {
            let Some(f) = ch.location().file else {
                continue;
            };
            if !allowed.contains(&lex_normpath(&f)) {
                continue;
            }
            out.push(ch);
            if is_scope_kind(ch.kind())
                || matches!(ch.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE)
            {
                stack.push(ch);
            }
        }
    }
    out
}

pub fn is_const_type(mut t: Type<'_>) -> bool {
    t = strip_ref(t);
    while matches!(t.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        if t.is_const_qualified() {
            return true;
        }
        t = t.array_element_type().canonical();
    }
    t.is_const_qualified()
}

fn record_has_sync_primitive_field(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 16 {
            return false;
        }
        let ct = ty.canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return walk(ct.array_element_type(), depth + 1, seen);
        }
        if is_sync_primitive_type(ty) {
            return true;
        }
        if ct.kind() != TK::RECORD || is_atomic_type(ty) {
            return false;
        }
        let Some(d) = type_decl(ct) else {
            return false;
        };
        let def = d.definition().unwrap_or(d);
        let u = def.usr();
        if !u.is_empty() && !seen.insert(u) {
            return false;
        }
        ct.fields().into_iter().any(|f| walk(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| walk(b.ty(), depth + 1, seen))
    }
    let mut seen = HashSet::new();
    walk(strip_ref(t), 0, &mut seen)
}

fn record_has_unsync_mutable_field(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 16 {
            return false;
        }
        let ct = ty.canonical();
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return walk(ct.array_element_type(), depth + 1, seen);
        }
        if ct.kind() != TK::RECORD || is_sync_primitive_type(ty) {
            return false;
        }
        if is_atomic_type(ty) {
            return !is_safe_static_type(ty);
        }
        let Some(d) = type_decl(ct) else {
            return false;
        };
        let def = d.definition().unwrap_or(d);
        let u = def.usr();
        if !u.is_empty() && !seen.insert(u) {
            return false;
        }
        let has_local_lock = ct.fields().iter().any(|f| is_sync_primitive_type(f.ty()));
        for f in ct.fields() {
            if is_sync_primitive_type(f.ty()) {
                continue;
            }
            if is_atomic_type(f.ty()) {
                if !is_safe_static_type(f.ty()) {
                    return true;
                }
                continue;
            }
            if (f.is_mutable_field() && !has_local_lock)
                || (guarded_by_lock(f).is_none()
                    && (has_shallow_mutable_wrapper(f.ty()) || walk(f.ty(), depth + 1, seen)))
            {
                return true;
            }
        }
        ct.base_classes().into_iter().any(|b| walk(b.ty(), depth + 1, seen))
    }
    let mut seen = HashSet::new();
    walk(strip_ref(t), 0, &mut seen)
}

fn is_scalar_composable_type(t: Type<'_>, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    let ct = strip_ref(t).canonical();
    if is_scalar_kind(ct.kind()) {
        return true;
    }
    if ct.kind() == TK::CONSTANTARRAY {
        return is_scalar_composable_type(ct.array_element_type(), depth + 1);
    }
    if ct.kind() != TK::RECORD || ct.size_of() < 0 {
        return false;
    }
    let Some(d) = type_decl(ct) else {
        return false;
    };
    let def = d.definition().unwrap_or(d);
    if def.kind() == K::UNION_DECL {
        let allowed_attrs = decl_annotations(def).iter().all(|a| {
            !crate::attrs::ContractAttr::parse(a)
                .is_some_and(|attr| attr.blocks_structural_composition())
        });
        return def.is_definition()
            && allowed_attrs
            && special_members_are_defaulted(ct)
            && ct
                .fields()
                .into_iter()
                .all(|f| !f.is_mutable_field() && is_scalar_composable_type(f.ty(), depth + 1));
    }
    record_may_compose(def)
        && !ct.methods().iter().any(|m| m.is_virtual_method())
        && special_members_are_defaulted(ct)
        && ct
            .fields()
            .into_iter()
            .all(|f| !f.is_mutable_field() && is_scalar_composable_type(f.ty(), depth + 1))
        && ct.base_classes().into_iter().all(|b| is_scalar_composable_type(b.ty(), depth + 1))
}

fn has_shallow_mutable_wrapper(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    if ct.kind() == TK::CONSTANTARRAY {
        return has_shallow_mutable_wrapper(ct.array_element_type());
    }
    if ct.kind() != TK::RECORD {
        return false;
    }
    if (type_has_attr(ct, "rust::box") || type_has_attr(ct, "rust::raw_ptr"))
        && ct.num_template_arguments() > 0
        && ct.template_argument_type(0).is_some_and(|a| {
            !a.is_const_qualified() && !(is_atomic_type(a) && is_safe_static_type(a))
        })
    {
        return true;
    }
    if type_has_attr(ct, "rust::rc")
        && !is_pointer_like(ct)
        && ct.num_template_arguments() > 0
        && ct.template_argument_type(0).is_some_and(|m| !type_has_attr(m, "rust::rc_atomic"))
    {
        return true;
    }
    type_has_attr(ct, "rust::weak")
        || type_has_attr(ct, "rust::sequence_bound")
        || type_has_attr(ct, "rust::fn_mut")
}

pub fn is_sync_primitive_type(t: Type<'_>) -> bool {
    let sr = strip_ref(t);
    if type_has_attr(sr, "rust::lock") || crate::kernel::is_sync_primitive_type(sr) {
        return true;
    }
    for sp in [sr.spelling(), sr.canonical().spelling()] {
        if sp.contains("pthread_mutex")
            || sp.contains("pthread_once")
            || sp.contains("pthread_rwlock")
            || sp.contains("pthread_cond")
        {
            return true;
        }
    }
    if let Some(d) = type_decl(sr.canonical()) {
        let ns_vec = qualified_namespaces(d);
        let last_ns = ns_vec.last().map(String::as_str);
        let sp = d.spelling();
        if (last_ns == Some("std")
            && matches!(
                sp.as_str(),
                "once_flag"
                    | "mutex"
                    | "recursive_mutex"
                    | "shared_mutex"
                    | "timed_mutex"
                    | "recursive_timed_mutex"
                    | "shared_timed_mutex"
                    | "condition_variable"
                    | "condition_variable_any"
            ))
            || crate::chrome::is_sync_primitive(last_ns, sp.as_str())
        {
            return true;
        }
    }
    false
}

fn is_sync_lock_guard_type(t: Type<'_>) -> bool {
    let sr = strip_ref(t);
    if type_has_attr(sr, "rust::lock_guard") {
        return true;
    }
    if let Some(d) = type_decl(sr.canonical()) {
        let ns_vec = qualified_namespaces(d);
        let last_ns = ns_vec.last().map(String::as_str);
        let sp = d.spelling();
        return (last_ns == Some("std")
            && matches!(
                sp.as_str(),
                "lock_guard" | "unique_lock" | "shared_lock" | "scoped_lock"
            ))
            || crate::chrome::is_lock_guard(last_ns, sp.as_str());
    }
    false
}

pub fn is_safe_static_type(t: Type<'_>) -> bool {
    let ct = strip_ref(t);
    if is_sync_primitive_type(ct) || type_has_attr(ct, "rust::lazy_lock") {
        return false;
    }
    if is_atomic_type(ct) {
        let canon = ct.canonical();
        if canon.kind() == TK::ATOMIC {
            let vt = canon.atomic_value_type();
            return is_plain_data_type(vt) || is_scalar_composable_type(vt, 0);
        }
        if canon.kind() == TK::RECORD {
            let n = canon.num_template_arguments();
            return (0..n.max(0)).all(|i| {
                canon.template_argument_type(i as u32).map_or_else(
                    || special_members_are_defaulted(canon),
                    |vt| is_plain_data_type(vt) || is_scalar_composable_type(vt, 0),
                )
            });
        }
        return false;
    }
    if is_const_type(t) {
        if has_shallow_mutable_wrapper(ct)
            || record_has_sync_primitive_field(ct)
            || record_has_unsync_mutable_field(ct)
        {
            return false;
        }
        return decide_lazy_lock_sync(ct, false, false) == StaticSyncCheck::Sync;
    }
    false
}

pub fn is_safe_static_var(v: Cursor<'_>) -> bool {
    if crate::kernel::is_safe_static_var(v) {
        return true;
    }
    let def = v.definition().unwrap_or(v);
    let mut file_cache = HashMap::new();
    if var_has_guarded_by(v, &mut file_cache) || var_has_guarded_by(def, &mut file_cache) {
        return false;
    }
    if def.semantic_parent().is_some_and(|p| is_func_kind(p.kind())) {
        let mentions_local = def.walk().into_iter().skip(1).any(|n| {
            n.kind() == K::CXX_THIS_EXPR
                || (n.kind() == K::DECL_REF_EXPR
                    && n.referenced().is_some_and(|r| {
                        r.kind() == K::PARM_DECL
                            || (r.kind() == K::VAR_DECL && !is_nonlocal_var_decl(r))
                    }))
        });
        if mentions_local && !is_atomic_type(strip_ref(def.ty())) {
            return false;
        }
    }
    if is_safe_static_type(def.ty()) {
        return true;
    }
    let ct = strip_ref(def.ty()).canonical();
    if is_const_type(def.ty()) && ct.kind() == TK::POINTER {
        if matches!(def.evaluate(), Some(EvalVal::Int(0) | EvalVal::Uint(0))) {
            return true;
        }
        let init = def
            .children()
            .into_iter()
            .filter(|c| {
                !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF)
                    && !c.kind().is_attribute()
            })
            .last();
        if let Some(i) = init {
            let si = strip_implicit(i);
            if matches!(si.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR)
                || matches!(i.evaluate(), Some(EvalVal::Int(0) | EvalVal::Uint(0)))
            {
                return true;
            }
            if ct.pointee().is_const_qualified()
                && ct.pointee().canonical().kind() == TK::VOID
                && si.kind() == K::UNARY_OPERATOR
                && si.unary_operator_spelling() == "&"
                && si.children().first().is_some_and(|op| {
                    let target = strip_implicit(*op);
                    target.kind() == K::DECL_REF_EXPR
                        && target.referenced().is_some_and(|r| {
                            r.usr() == def.usr()
                                || (is_nonlocal_var_decl(r) && is_safe_static_type(r.ty()))
                        })
                })
            {
                return true;
            }
        }
    }
    false
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum StaticSyncCheck {
    Sync,
    NotSync,
    Undecided,
}

/// Decides whether `inner_t` in read-only static storage is provably `Sync`,
/// provably `!Sync`, or undecided (an unmarked non-composable user record with
/// no visible `!Sync` witness, which must remain `unknown`).
pub fn decide_lazy_lock_sync(
    inner_t: Type<'_>,
    mentions_local: bool,
    external_linkage: bool,
) -> StaticSyncCheck {
    fn walk(
        ty: Type<'_>,
        mentions_local: bool,
        external_linkage: bool,
        depth: usize,
        seen: &mut HashSet<String>,
    ) -> StaticSyncCheck {
        if depth > 16 {
            return StaticSyncCheck::Undecided;
        }
        let t = strip_ref(ty);
        let ct = t.canonical();
        match ct.kind() {
            k if is_scalar_kind(k) => return StaticSyncCheck::Sync,
            TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY => {
                return walk(ct.array_element_type(), mentions_local, external_linkage, depth + 1, seen);
            }
            TK::ATOMIC => {
                return if is_plain_data_type(ct.atomic_value_type()) {
                    StaticSyncCheck::Sync
                } else {
                    StaticSyncCheck::Undecided
                };
            }
            TK::POINTER => {
                let pt_raw = ct.pointee();
                let pt = pt_raw.canonical();
                if matches!(pt.kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO) {
                    return StaticSyncCheck::Sync;
                }
                if !mentions_local && is_atomic_type(pt_raw) && is_safe_static_type(pt_raw) {
                    return StaticSyncCheck::Sync;
                }
                if !pt_raw.is_const_qualified() && pt.kind() != TK::VOID {
                    return StaticSyncCheck::NotSync;
                }
                if !mentions_local && pt_raw.is_const_qualified() && pt.kind() != TK::VOID {
                    if is_singleton_class(type_decl(pt)) {
                        return StaticSyncCheck::Sync;
                    }
                    return walk(pt_raw, mentions_local, external_linkage, depth + 1, seen);
                }
                return StaticSyncCheck::Undecided;
            }
            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE => {
                if !ct.pointee().is_const_qualified() {
                    return StaticSyncCheck::NotSync;
                }
                return StaticSyncCheck::Undecided;
            }
            TK::MEMBERPOINTER => return StaticSyncCheck::Sync,
            TK::RECORD => {}
            _ => return StaticSyncCheck::Undecided,
        }
        if is_sync_primitive_type(t) {
            return StaticSyncCheck::Undecided;
        }
        if is_plain_data_type(t)
            || is_scalar_composable_type(t, 0)
            || (is_atomic_type(t) && is_safe_static_type(t))
            || type_has_own_attr(t, "rust::sync")
        {
            return StaticSyncCheck::Sync;
        }
        if type_has_attr(t, "rust::weak")
            || type_has_attr(t, "rust::sequence_bound")
            || type_has_attr(t, "rust::fn_mut")
        {
            return StaticSyncCheck::NotSync;
        }
        if type_has_attr(t, "rust::rc") && !is_pointer_like(t) {
            let Some(managed) = ct.template_argument_type(0).filter(|_| ct.num_template_arguments() > 0) else {
                return StaticSyncCheck::Undecided;
            };
            if type_has_attr(managed, "rust::rc_atomic") {
                return walk(managed, mentions_local, external_linkage, depth + 1, seen);
            }
            if type_has_attr(managed, "rust::rc") {
                return StaticSyncCheck::NotSync;
            }
            return StaticSyncCheck::Undecided;
        }
        if type_has_attr(t, "rust::box") {
            let Some(pt) = ct.template_argument_type(0).filter(|_| ct.num_template_arguments() > 0) else {
                return StaticSyncCheck::Undecided;
            };
            if external_linkage && !pt.is_const_qualified() {
                return StaticSyncCheck::Undecided;
            }
            let p_res = walk(pt, mentions_local, external_linkage, depth + 1, seen);
            if p_res != StaticSyncCheck::Sync {
                return p_res;
            }
            if let Some(dt) = ct.template_argument_type(1).filter(|_| ct.num_template_arguments() > 1) {
                if !value_is_stateless(dt) {
                    return walk(dt, mentions_local, external_linkage, depth + 1, seen);
                }
            }
            return StaticSyncCheck::Sync;
        }
        if is_pointer_like(t) {
            if let Some(a0) = ct.template_argument_type(0).filter(|_| ct.num_template_arguments() > 0) {
                let a0_canon = a0.canonical();
                if !mentions_local && is_atomic_type(a0) && is_safe_static_type(a0) {
                    return StaticSyncCheck::Sync;
                }
                if type_has_attr(t, "rust::raw_ptr") && !a0.is_const_qualified() {
                    return StaticSyncCheck::NotSync;
                }
                if !mentions_local {
                    let is_const_elem = a0.is_const_qualified()
                        || type_decl(ct).is_some_and(|d| d.spelling().contains("basic_string_view"));
                    if is_const_elem && a0_canon.kind() != TK::VOID {
                        if is_singleton_class(type_decl(a0_canon)) {
                            return StaticSyncCheck::Sync;
                        }
                        return walk(a0, mentions_local, external_linkage, depth + 1, seen);
                    }
                }
            }
            return StaticSyncCheck::Undecided;
        }
        let Some(d) = type_decl(ct) else {
            return StaticSyncCheck::Undecided;
        };
        let def = d.definition().unwrap_or(d);
        if type_has_attr(t, "rust::owns_args") || decl_has_attr(Some(def), "rust::container") {
            let n = ct.num_template_arguments().max(0) as u32;
            let mut saw_undecided = false;
            for i in 0..n {
                if let Some(a) = ct.template_argument_type(i) {
                    if a.canonical().kind() == TK::RECORD
                        && type_decl(a.canonical()).is_some_and(|ad| !is_user_record(ad))
                        && value_is_stateless(a)
                    {
                        continue;
                    }
                    match walk(a, mentions_local, external_linkage, depth + 1, seen) {
                        StaticSyncCheck::NotSync => return StaticSyncCheck::NotSync,
                        StaticSyncCheck::Undecided => saw_undecided = true,
                        StaticSyncCheck::Sync => {}
                    }
                }
            }
            return if saw_undecided { StaticSyncCheck::Undecided } else { StaticSyncCheck::Sync };
        }
        if !is_user_record(def) {
            return if value_is_stateless(t) {
                StaticSyncCheck::Sync
            } else {
                StaticSyncCheck::Undecided
            };
        }
        if record_has_unsync_mutable_field(t) {
            return StaticSyncCheck::NotSync;
        }
        let u = def.usr();
        if !u.is_empty() && !seen.insert(u.clone()) {
            return StaticSyncCheck::Sync;
        }
        let mut saw_not_sync = false;
        let mut saw_undecided = false;
        if ct.size_of() >= 0 {
            let is_rc = decl_has_attr(Some(def), "rust::rc");
            let has_local_lock = ct.fields().iter().any(|f| is_sync_primitive_type(f.ty()));
            for f in ct.fields() {
                if guarded_by_lock(f).is_some() {
                    continue;
                }
                let is_lock = is_sync_primitive_type(f.ty());
                let is_atomic = is_atomic_type(f.ty());
                if is_rc && !is_const_type(f.ty()) && !is_lock && !is_atomic {
                    saw_not_sync = true;
                    break;
                }
                if is_lock {
                    continue;
                }
                if is_atomic {
                    if !is_safe_static_type(f.ty()) {
                        saw_undecided = true;
                    }
                    continue;
                }
                if f.is_mutable_field() {
                    if has_local_lock {
                        saw_undecided = true;
                        continue;
                    }
                    saw_not_sync = true;
                    break;
                }
                match walk(f.ty(), mentions_local, external_linkage, depth + 1, seen) {
                    StaticSyncCheck::NotSync => {
                        saw_not_sync = true;
                        break;
                    }
                    StaticSyncCheck::Undecided => saw_undecided = true,
                    StaticSyncCheck::Sync => {}
                }
            }
            if !saw_not_sync {
                for b in ct.base_classes() {
                    if type_has_own_attr(b.ty(), "rust::rc_atomic") {
                        continue;
                    }
                    if type_has_own_attr(b.ty(), "rust::rc") {
                        saw_not_sync = true;
                        break;
                    }
                    match walk(b.ty(), mentions_local, external_linkage, depth + 1, seen) {
                        StaticSyncCheck::NotSync => {
                            saw_not_sync = true;
                            break;
                        }
                        StaticSyncCheck::Undecided => saw_undecided = true,
                        StaticSyncCheck::Sync => {}
                    }
                }
            }
        }
        if !u.is_empty() {
            seen.remove(&u);
        }
        if saw_not_sync {
            return StaticSyncCheck::NotSync;
        }
        let composable = ct.size_of() >= 0
            && record_may_compose(def)
            && !ct.methods().iter().any(|m| m.is_virtual_method())
            && (special_members_are_defaulted(ct) || type_has_own_attr(t, "rust::inert_copy"));
        if composable && !saw_undecided {
            StaticSyncCheck::Sync
        } else {
            StaticSyncCheck::Undecided
        }
    }
    let mut seen = HashSet::new();
    walk(inner_t, mentions_local, external_linkage, 0, &mut seen)
}

/// Whether mutating a static or global of type `t` without external lock
/// guards is provably unsynchronized, as opposed to an opaque user or OS
/// record that may encapsulate internal locks, atomics, or TLS.
pub fn is_provably_unsync_mutable_type(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 12 {
            return false;
        }
        let sr = strip_ref(ty);
        if is_sync_primitive_type(sr) || is_atomic_type(sr) {
            return false;
        }
        let ct = sr.canonical();
        match ct.kind() {
            k if is_scalar_kind(k) => return true,
            TK::POINTER | TK::MEMBERPOINTER => return true,
            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE => {
                return walk(ct.pointee(), depth + 1, seen);
            }
            TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY => {
                return walk(ct.array_element_type(), depth + 1, seen);
            }
            TK::RECORD => {}
            _ => return false,
        }
        if type_has_attr(sr, "rust::lazy_lock") {
            return ct.num_template_arguments() > 0
                && ct
                    .template_argument_type(0)
                    .is_some_and(|inner| walk(inner, depth + 1, seen));
        }
        if type_has_attr(sr, "rust::box")
            || type_has_attr(sr, "rust::rc")
            || type_has_attr(sr, "rust::weak")
            || type_has_attr(sr, "rust::fn_mut")
            || type_has_attr(sr, "rust::raw_ptr")
            || type_has_attr(sr, "rust::owns_args")
            || type_has_attr(sr, "rust::container")
        {
            return true;
        }
        let Some(d) = type_decl(ct) else {
            return false;
        };
        let def = d.definition().unwrap_or(d);
        if !is_user_record(def) {
            if is_plain_data_type(sr) {
                return true;
            }
            return qualified_namespaces(def).last().map(String::as_str) == Some("std")
                && matches!(
                    def.spelling().as_str(),
                    "basic_string"
                        | "basic_string_view"
                        | "vector"
                        | "map"
                        | "multimap"
                        | "unordered_map"
                        | "unordered_multimap"
                        | "set"
                        | "multiset"
                        | "unordered_set"
                        | "unordered_multiset"
                        | "deque"
                        | "list"
                        | "forward_list"
                        | "array"
                        | "optional"
                        | "variant"
                        | "pair"
                        | "tuple"
                        | "unique_ptr"
                        | "shared_ptr"
                        | "weak_ptr"
                        | "function"
                        | "span"
                );
        }
        if ct.size_of() < 0
            || !record_may_compose(def)
            || ct.methods().iter().any(|m| m.is_virtual_method())
            || !(special_members_are_defaulted(ct) || type_has_own_attr(sr, "rust::inert_copy"))
        {
            return false;
        }
        let u = def.usr();
        if !u.is_empty() && !seen.insert(u.clone()) {
            return true;
        }
        let ok = ct.fields().into_iter().all(|f| walk(f.ty(), depth + 1, seen))
            && ct.base_classes().into_iter().all(|b| walk(b.ty(), depth + 1, seen));
        if !u.is_empty() {
            seen.remove(&u);
        }
        ok
    }
    let mut seen = HashSet::new();
    walk(t, 0, &mut seen)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum StaticAccess {
    ReadOnly,
    PointeeMutable,
    SlotMutable,
    Uncertain,
}

impl StaticAccess {
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::SlotMutable, _) | (_, Self::SlotMutable) => Self::SlotMutable,
            (Self::PointeeMutable, _) | (_, Self::PointeeMutable) => Self::PointeeMutable,
            (Self::Uncertain, _) | (_, Self::Uncertain) => Self::Uncertain,
            (Self::ReadOnly, Self::ReadOnly) => Self::ReadOnly,
        }
    }
}

pub fn is_provably_unsync_static_mutation(var_ty: Type<'_>, acc: StaticAccess) -> bool {
    let sr = strip_ref(var_ty);
    let inner = if type_has_attr(sr, "rust::lazy_lock") && sr.canonical().num_template_arguments() > 0
    {
        sr.canonical().template_argument_type(0).unwrap_or(sr)
    } else {
        sr
    };
    match acc {
        StaticAccess::SlotMutable => is_provably_unsync_mutable_type(inner),
        StaticAccess::PointeeMutable => {
            let ct = inner.canonical();
            if ct.kind() == TK::POINTER {
                is_provably_unsync_mutable_type(ct.pointee())
            } else if (type_has_attr(inner, "rust::box")
                || type_has_attr(inner, "rust::raw_ptr")
                || type_has_attr(inner, "rust::rc"))
                && ct.num_template_arguments() > 0
            {
                ct.template_argument_type(0)
                    .is_some_and(is_provably_unsync_mutable_type)
            } else {
                is_provably_unsync_mutable_type(inner)
            }
        }
        StaticAccess::ReadOnly | StaticAccess::Uncertain => false,
    }
}

fn track_nonconst_ptr(t: Type<'_>) -> bool {
    let ct = t.canonical();
    ct.kind() == TK::POINTER
        && !ct.pointee().is_const_qualified()
        && !matches!(ct.pointee().canonical().kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO)
}

pub fn static_ref_access(
    n: Cursor<'_>,
    fn_cursor: Option<Cursor<'_>>,
    parents: &Parents<'_>,
) -> StaticAccess {
    let mut cur = n;
    let mut dereferenced_ptr = false;
    let mut took_slot_addr = false;
    let slot_or_pointee = |deref: bool, took_addr: bool, cur_ty: Type<'_>| {
        if !took_addr && (deref || cur_ty.canonical().kind() == TK::POINTER) {
            StaticAccess::PointeeMutable
        } else {
            StaticAccess::SlotMutable
        }
    };
    while let Some(p) = parent_of(parents, cur) {
        match p.kind() {
            K::PAREN_EXPR
            | K::UNEXPOSED_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_DYNAMIC_CAST_EXPR
            | K::CXX_FUNCTIONAL_CAST_EXPR => {
                cur = p;
            }
            K::CXX_CONST_CAST_EXPR => {
                return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
            }
            K::CXX_REINTERPRET_CAST_EXPR | K::CSTYLE_CAST_EXPR => {
                if track_nonconst_ptr(cur.ty()) && is_scalar_kind(p.ty().canonical().kind()) {
                    return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                }
                cur = p;
            }
            K::UNARY_OPERATOR => match p.unary_operator_spelling().as_str() {
                "++" | "--" => {
                    return if dereferenced_ptr {
                        StaticAccess::PointeeMutable
                    } else {
                        StaticAccess::SlotMutable
                    };
                }
                "&" => {
                    if !dereferenced_ptr {
                        took_slot_addr = true;
                    }
                    cur = p;
                }
                "*" => {
                    dereferenced_ptr = true;
                    cur = p;
                }
                "+" | "-" | "~" | "!" | "sizeof" | "__alignof" => return StaticAccess::ReadOnly,
                _ => return StaticAccess::Uncertain,
            },
            K::ARRAY_SUBSCRIPT_EXPR => {
                if p.children()
                    .first()
                    .is_some_and(|&base| is_ancestor_of(parents, base, cur))
                {
                    if cur.ty().canonical().kind() == TK::POINTER {
                        dereferenced_ptr = true;
                    }
                    cur = p;
                } else {
                    return StaticAccess::ReadOnly;
                }
            }
            K::MEMBER_REF_EXPR => {
                let Some(r) = p.referenced() else {
                    return StaticAccess::Uncertain;
                };
                if cur.ty().canonical().kind() == TK::POINTER {
                    dereferenced_ptr = true;
                }
                if r.kind() == K::FIELD_DECL {
                    cur = p;
                    continue;
                }
                if matches!(
                    r.kind(),
                    K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
                ) {
                    if r.is_static_method() {
                        return StaticAccess::ReadOnly;
                    }
                    let up_call = strip_up(parents, p).filter(|c| c.kind() == K::CALL_EXPR);
                    let ow = owning_class(r);
                    if decl_has_attr(ow, "rust::lazy_lock")
                        && matches!(
                            r.spelling().as_str(),
                            "get" | "Get" | "Pointer" | "operator*" | "operator->"
                        )
                    {
                        if let Some(call_c) = up_call {
                            cur = call_c;
                            continue;
                        }
                        return StaticAccess::Uncertain;
                    }
                    if (decl_has_attr(ow, "rust::box")
                        || decl_has_attr(ow, "rust::raw_ptr")
                        || decl_has_attr(ow, "rust::rc"))
                        && matches!(r.spelling().as_str(), "get" | "operator*" | "operator->")
                    {
                        dereferenced_ptr = true;
                    }
                    if !r.is_const_method() {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    let ret_ct = r.result_type().canonical();
                    if matches!(
                        ret_ct.kind(),
                        TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    ) && !ret_ct.pointee().is_const_qualified()
                        && !matches!(
                            ret_ct.pointee().canonical().kind(),
                            TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO
                        )
                    {
                        if let Some(call_c) = up_call {
                            cur = call_c;
                            continue;
                        }
                        return slot_or_pointee(dereferenced_ptr, took_slot_addr, ret_ct);
                    }
                    return StaticAccess::ReadOnly;
                }
                return StaticAccess::Uncertain;
            }
            K::CALL_EXPR => {
                let parts = call_parts(p);
                if parts.callee_ref.is_some_and(|cr| is_ancestor_of(parents, cr, cur))
                    && parts.receiver.is_none()
                {
                    return StaticAccess::ReadOnly;
                }
                if parts.receiver.is_some_and(|rv| is_ancestor_of(parents, rv, cur)) {
                    let Some(callee) = p.referenced() else {
                        return StaticAccess::Uncertain;
                    };
                    let ow = owning_class(callee);
                    if decl_has_attr(ow, "rust::lazy_lock")
                        && matches!(
                            callee.spelling().as_str(),
                            "get" | "Get" | "Pointer" | "operator*" | "operator->"
                        )
                    {
                        cur = p;
                        continue;
                    }
                    if (decl_has_attr(ow, "rust::box")
                        || decl_has_attr(ow, "rust::raw_ptr")
                        || decl_has_attr(ow, "rust::rc"))
                        && matches!(
                            callee.spelling().as_str(),
                            "get" | "operator*" | "operator->"
                        )
                    {
                        dereferenced_ptr = true;
                    }
                    if callee.kind() == K::CXX_METHOD && !callee.is_const_method() {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    let ret_ct = callee.result_type().canonical();
                    if matches!(
                        ret_ct.kind(),
                        TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    ) && !ret_ct.pointee().is_const_qualified()
                        && !matches!(
                            ret_ct.pointee().canonical().kind(),
                            TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO
                        )
                    {
                        cur = p;
                        continue;
                    }
                    return StaticAccess::ReadOnly;
                }
                let Some(callee) = p.referenced() else {
                    if track_nonconst_ptr(cur.ty()) {
                        return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                    }
                    if is_scalar_kind(cur.ty().canonical().kind()) && cur.key() != n.key() {
                        return StaticAccess::ReadOnly;
                    }
                    return StaticAccess::Uncertain;
                };
                if is_std_forwarding_fn(callee) {
                    if callee.spelling() == "as_const" {
                        return StaticAccess::ReadOnly;
                    }
                    return if dereferenced_ptr {
                        StaticAccess::PointeeMutable
                    } else {
                        StaticAccess::SlotMutable
                    };
                }
                let matched = call_arg_param_pairs(p)
                    .into_iter()
                    .find(|(arg_c, _)| is_ancestor_of(parents, *arg_c, cur));
                if let Some((_, parm_c)) = matched {
                    let pt = parm_c.ty().canonical();
                    if matches!(pt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                        if !pt.pointee().is_const_qualified() {
                            return if dereferenced_ptr {
                                StaticAccess::PointeeMutable
                            } else {
                                StaticAccess::SlotMutable
                            };
                        }
                        if track_nonconst_ptr(pt.pointee()) {
                            return StaticAccess::PointeeMutable;
                        }
                        return StaticAccess::ReadOnly;
                    }
                    if pt.kind() == TK::POINTER {
                        if !pt.pointee().is_const_qualified()
                            && !matches!(
                                pt.pointee().canonical().kind(),
                                TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO
                            )
                        {
                            return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                        }
                        return StaticAccess::ReadOnly;
                    }
                    if track_nonconst_ptr(cur.ty()) {
                        return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                    }
                    return StaticAccess::ReadOnly;
                }
                if track_nonconst_ptr(cur.ty()) {
                    return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                }
                if is_scalar_kind(cur.ty().canonical().kind()) {
                    return StaticAccess::ReadOnly;
                }
                return StaticAccess::Uncertain;
            }
            K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
                let op = p.binary_operator_spelling();
                if ASSIGN_TOKENS.contains(&op.as_str()) {
                    if p.children()
                        .first()
                        .is_some_and(|&lhs| is_ancestor_of(parents, lhs, cur))
                    {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    if track_nonconst_ptr(cur.ty()) {
                        return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                    }
                    return StaticAccess::ReadOnly;
                }
                if matches!(op.as_str(), "+" | "-") && track_nonconst_ptr(p.ty()) {
                    dereferenced_ptr = true;
                    cur = p;
                    continue;
                }
                return StaticAccess::ReadOnly;
            }
            K::CONDITIONAL_OPERATOR => {
                if p.children()
                    .first()
                    .is_some_and(|&cond| is_ancestor_of(parents, cond, cur))
                {
                    return StaticAccess::ReadOnly;
                }
                cur = p;
            }
            K::VAR_DECL => {
                let vt = p.ty().canonical();
                if matches!(vt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                    if !vt.pointee().is_const_qualified() {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    if track_nonconst_ptr(vt.pointee()) {
                        return StaticAccess::PointeeMutable;
                    }
                    return StaticAccess::ReadOnly;
                }
                if track_nonconst_ptr(vt) {
                    return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                }
                return StaticAccess::ReadOnly;
            }
            K::RETURN_STMT => {
                let Some(fc) = fn_cursor else {
                    return StaticAccess::Uncertain;
                };
                let rt = fc.result_type().canonical();
                if matches!(rt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                    if !rt.pointee().is_const_qualified() {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    if track_nonconst_ptr(rt.pointee()) {
                        return StaticAccess::PointeeMutable;
                    }
                    return StaticAccess::ReadOnly;
                }
                if track_nonconst_ptr(rt) {
                    return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                }
                return StaticAccess::ReadOnly;
            }
            K::CXX_FOR_RANGE_STMT => {
                let Some(&loop_var) = p.children().first() else {
                    return StaticAccess::Uncertain;
                };
                let lvt = loop_var.ty().canonical();
                if matches!(lvt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                    if !lvt.pointee().is_const_qualified() {
                        return if dereferenced_ptr {
                            StaticAccess::PointeeMutable
                        } else {
                            StaticAccess::SlotMutable
                        };
                    }
                    if track_nonconst_ptr(lvt.pointee()) {
                        return StaticAccess::PointeeMutable;
                    }
                }
                if track_nonconst_ptr(lvt) {
                    return StaticAccess::PointeeMutable;
                }
                return StaticAccess::ReadOnly;
            }
            K::INIT_LIST_EXPR => {
                if track_nonconst_ptr(cur.ty()) {
                    return slot_or_pointee(dereferenced_ptr, took_slot_addr, cur.ty());
                }
                cur = p;
            }
            K::IF_STMT
            | K::WHILE_STMT
            | K::DO_STMT
            | K::FOR_STMT
            | K::SWITCH_STMT
            | K::COMPOUND_STMT
            | K::DECL_STMT
            | K::CASE_STMT
            | K::DEFAULT_STMT => return StaticAccess::ReadOnly,
            K::CXX_DELETE_EXPR => return StaticAccess::SlotMutable,
            _ => return StaticAccess::Uncertain,
        }
    }
    StaticAccess::ReadOnly
}

pub fn var_static_access_in_scope(
    scope: Cursor<'_>,
    fn_cursor: Option<Cursor<'_>>,
    v: Cursor<'_>,
) -> StaticAccess {
    let v_usr = v.usr();
    let parents = build_parents(scope);
    let mut acc = StaticAccess::ReadOnly;
    for n in scope.walk() {
        if n.kind() == K::DECL_REF_EXPR && n.referenced().is_some_and(|r| r.usr() == v_usr) {
            acc = acc.join(static_ref_access(n, fn_cursor, &parents));
            if acc == StaticAccess::SlotMutable {
                break;
            }
        }
    }
    acc
}

pub fn tu_static_access_summary<'tu>(
    tu: &TranslationUnit<'_>,
    abs_path: &str,
    extra_funcs: &[AnalyzedFunc<'tu>],
) -> HashMap<String, StaticAccess> {
    let mut allowed = HashSet::new();
    allowed.insert(abs_path.to_string());
    let mut roots: Vec<(Cursor<'_>, Option<Cursor<'_>>)> = Vec::new();
    for d in local_defs(tu, &allowed) {
        if is_func_kind(d.kind()) && d.is_definition() {
            roots.push((d, Some(d)));
        } else if d.kind() == K::VAR_DECL
            && !d.semantic_parent().is_some_and(|p| is_func_kind(p.kind()))
        {
            roots.push((d, None));
        }
    }
    for f in extra_funcs {
        roots.push((f.cursor, Some(f.cursor)));
    }
    let mut summary: HashMap<String, StaticAccess> = HashMap::new();
    let mut visited_roots: HashSet<CursorKey> = HashSet::new();
    for (d, fn_cur) in roots {
        if !visited_roots.insert(d.key()) {
            continue;
        }
        let mut refs = Vec::new();
        for n in d.walk() {
            if n.kind() == K::DECL_REF_EXPR {
                if let Some(r) = n.referenced().filter(|r| is_nonlocal_var_decl(*r)) {
                    if !r.is_thread_local()
                        && !r.semantic_parent().is_some_and(|p| is_func_kind(p.kind()))
                        && !is_safe_static_var(r)
                    {
                        refs.push((n, r.usr()));
                    }
                }
            }
        }
        if refs.is_empty() {
            continue;
        }
        let parents = build_parents(d);
        for (n, usr) in refs {
            let acc = static_ref_access(n, fn_cur, &parents);
            summary
                .entry(usr)
                .and_modify(|prev| *prev = prev.join(acc))
                .or_insert(acc);
        }
    }
    summary
}

fn var_has_guarded_by(v: Cursor<'_>, file_cache: &mut HashMap<String, Vec<String>>) -> bool {
    if !v.children().into_iter().any(|ch| ch.kind() == K::UNEXPOSED_ATTR) {
        return false;
    }
    if crate::attrs::tokens_have_guarded_by(&v.tokens()) {
        return true;
    }
    let loc = v.location();
    let Some(file) = loc.file else {
        return false;
    };
    let lines = file_cache.entry(file.clone()).or_insert_with(|| {
        std::fs::read_to_string(&file)
            .map(|s| s.lines().map(str::to_string).collect())
            .unwrap_or_default()
    });
    if lines.is_empty() {
        return false;
    }
    let start = (loc.line as usize).saturating_sub(2).min(lines.len());
    let end = ((loc.line as usize) + 2).min(lines.len());
    lines[start..end].iter().any(|l| {
        l.contains("GUARDED_BY")
            || l.contains("PT_GUARDED_BY")
            || l.contains("ABSL_GUARDED_BY")
            || l.contains("ABSL_PT_GUARDED_BY")
    })
}

pub fn is_nonlocal_var_decl(v: Cursor<'_>) -> bool {
    if v.kind() != K::VAR_DECL {
        return false;
    }
    if v.storage_class() == StorageClass::STATIC || v.is_thread_local() {
        return true;
    }
    v.semantic_parent().is_some_and(|p| {
        matches!(
            p.kind(),
            K::TRANSLATION_UNIT
                | K::NAMESPACE
                | K::LINKAGE_SPEC
                | K::CLASS_DECL
                | K::STRUCT_DECL
                | K::CLASS_TEMPLATE
        )
    })
}

pub fn thread_local_address_or_ref_taken(fn_cursor: Cursor<'_>, v: Cursor<'_>) -> bool {
    let v_usr = v.usr();
    let parents = build_parents(fn_cursor);
    for n in fn_cursor.walk() {
        if n.kind() != K::DECL_REF_EXPR || !n.referenced().is_some_and(|r| r.usr() == v_usr) {
            continue;
        }
        let Some(up) = strip_up(&parents, n) else {
            continue;
        };
        if up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "&" {
            return true;
        }
        if up.kind() == K::RETURN_STMT
            && matches!(
                fn_cursor.result_type().canonical().kind(),
                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER
            )
        {
            return true;
        }
        if up.kind() == K::VAR_DECL
            && matches!(
                up.ty().canonical().kind(),
                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
            )
        {
            return true;
        }
        if up.kind() == K::CALL_EXPR {
            for (arg_c, parm_c) in call_arg_param_pairs(up) {
                if is_ancestor_of(&parents, arg_c, n)
                    && matches!(
                        parm_c.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    )
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Static or thread-local uses the current model does not classify (`unknown`):
/// non-plain or borrowed `thread_local` variables, and static/global variables
/// synchronized by `GUARDED_BY` or non-member `rust::lock` / `rust::lock_guard`.
pub fn unmodeled_static_users<'tu>(
    tu: &TranslationUnit<'_>,
    abs_path: &str,
    funcs: &[AnalyzedFunc<'tu>],
    tu_static_access: &HashMap<String, StaticAccess>,
) -> HashMap<String, String> {
    let is_static_lock_var = |v: Cursor<'_>| -> bool {
        if is_sync_primitive_type(v.ty()) {
            return true;
        }
        type_has_attr(strip_ref(v.ty()), "rust::lazy_lock")
            && v.ty()
                .canonical()
                .template_argument_type(0)
                .is_some_and(is_sync_primitive_type)
    };
    let mut allowed = HashSet::new();
    allowed.insert(abs_path.to_string());
    let tu_has_static_lock = local_defs(tu, &allowed).into_iter().any(|d| {
        if d.kind() == K::VAR_DECL && is_nonlocal_var_decl(d) && !d.is_thread_local() {
            is_static_lock_var(d)
        } else if is_func_kind(d.kind()) && d.is_definition() {
            d.walk().into_iter().any(|n| {
                n.kind() == K::VAR_DECL
                    && n.storage_class() == StorageClass::STATIC
                    && !n.is_thread_local()
                    && is_static_lock_var(n)
            })
        } else {
            false
        }
    });
    let mut file_cache: HashMap<String, Vec<String>> = HashMap::new();
    let mut users = HashMap::new();
    for f in funcs {
        let c = f.cursor;
        if in_dependent_context(c) {
            continue;
        }
        let owner = if c.kind() != K::FUNCTION_DECL { owning_class(c) } else { None };
        let has_nonmember_lock_guard = c.walk().into_iter().any(|n| {
            n.kind() == K::VAR_DECL
                && n.storage_class() != StorageClass::STATIC
                && is_sync_lock_guard_type(n.ty())
                && !n.walk().into_iter().any(|m| own_field_ref(m, owner).is_some())
        });
        let mut reason: Option<String> = None;
        for n in c.walk() {
            let var_opt = match n.kind() {
                K::VAR_DECL if n.storage_class() == StorageClass::STATIC || n.is_thread_local() => {
                    Some(n)
                }
                K::DECL_REF_EXPR => n.referenced().filter(|r| is_nonlocal_var_decl(*r)),
                _ => None,
            };
            let Some(v) = var_opt else {
                continue;
            };
            if v.is_thread_local() {
                if !is_plain_data_type(v.ty()) || thread_local_address_or_ref_taken(c, v) {
                    reason = Some(format!("not_verified:thread_local:{}", v.spelling()));
                    break;
                }
                continue;
            }
            if is_safe_static_var(v) {
                continue;
            }
            if is_static_lock_var(v) || var_has_guarded_by(v, &mut file_cache) {
                reason = Some(format!("not_verified:guarded_static_global:{}", v.spelling()));
                break;
            }
            if has_nonmember_lock_guard || tu_has_static_lock {
                let acc = if v.semantic_parent().is_some_and(|p| is_func_kind(p.kind())) {
                    var_static_access_in_scope(c, Some(c), v)
                } else {
                    tu_static_access
                        .get(&v.usr())
                        .copied()
                        .unwrap_or(StaticAccess::Uncertain)
                };
                if acc != StaticAccess::ReadOnly {
                    reason = Some(format!("not_verified:guarded_static_global:{}", v.spelling()));
                    break;
                }
            }
        }
        if let Some(why) = reason {
            users.insert(c.usr(), why);
        }
    }
    users
}

pub fn field_pointee_or_elem_is_const(ft: Type<'_>) -> bool {
    let ct = strip_ref(ft);
    if ct.kind() == TK::POINTER {
        return ct.pointee().is_const_qualified();
    }
    if is_pointer_like(ft) || type_has_attr(ft, "rust::box") || type_has_attr(ft, "rust::owns_args") {
        if ct.num_template_arguments() > 0 {
            if let Some(a0) = ct.template_argument_type(0) {
                return a0.is_const_qualified();
            }
        }
    }
    false
}

/// Checks whether every `return` expression in `body` of `const` method
/// `callee` projects exclusively from non-`const` fields of `this` (or
/// `nullptr` / `this`), never from a `const` field, parameter, or static.
pub fn callee_returns_only_nonconst_this_projection(
    callee: Cursor<'_>,
    body: Cursor<'_>,
) -> bool {
    fn check(callee: Cursor<'_>, body: Cursor<'_>, depth: usize) -> bool {
        if depth > 3 {
            return false;
        }
        let Some(owner) = owning_class(callee) else {
            return false;
        };
        let mut owner_usrs = HashSet::new();
        let owner_def = owner.definition().unwrap_or(owner);
        owner_usrs.insert(owner_def.usr());
        for b in owner_def.ty().canonical().base_classes() {
            if let Some(bd) = type_decl(b.ty()) {
                owner_usrs.insert(bd.definition().unwrap_or(bd).usr());
            }
        }

        fn is_proj(
            e: Cursor<'_>,
            owner_usrs: &HashSet<String>,
            valid_locals: &HashSet<String>,
            depth: usize,
        ) -> bool {
            let e = strip_implicit(e);
            match e.kind() {
                K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR | K::CXX_THIS_EXPR => true,
                K::DECL_REF_EXPR => e
                    .referenced()
                    .is_some_and(|r| r.kind() == K::VAR_DECL && valid_locals.contains(&r.usr())),
                K::UNARY_OPERATOR => {
                    matches!(e.unary_operator_spelling().as_str(), "&" | "*")
                        && e.children()
                            .first()
                            .is_some_and(|&c| is_proj(c, owner_usrs, valid_locals, depth))
                }
                K::PAREN_EXPR
                | K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CSTYLE_CAST_EXPR => {
                    let ch: Vec<_> = e
                        .children()
                        .into_iter()
                        .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF))
                        .collect();
                    ch.len() == 1 && is_proj(ch[0], owner_usrs, valid_locals, depth)
                }
                K::CONDITIONAL_OPERATOR => {
                    let ch = e.children();
                    ch.len() == 3
                        && is_proj(ch[1], owner_usrs, valid_locals, depth)
                        && is_proj(ch[2], owner_usrs, valid_locals, depth)
                }
                K::ARRAY_SUBSCRIPT_EXPR => e
                    .children()
                    .first()
                    .is_some_and(|&base| is_proj(base, owner_usrs, valid_locals, depth)),
                K::BINARY_OPERATOR => {
                    let ch = e.children();
                    is_pointer_like(e.ty())
                        && matches!(e.binary_operator_spelling().as_str(), "+" | "-")
                        && ch.len() == 2
                        && ((is_proj(ch[0], owner_usrs, valid_locals, depth)
                            && is_scalar_kind(ch[1].ty().canonical().kind()))
                            || (is_proj(ch[1], owner_usrs, valid_locals, depth)
                                && is_scalar_kind(ch[0].ty().canonical().kind())))
                }
                K::MEMBER_REF_EXPR => {
                    let Some(f) = e.referenced().filter(|r| r.kind() == K::FIELD_DECL) else {
                        return false;
                    };
                    if is_const_type(f.ty()) || field_pointee_or_elem_is_const(f.ty()) {
                        return false;
                    }
                    let ch = e.children();
                    if ch.is_empty() {
                        owning_class(f)
                            .map(|oc| oc.definition().unwrap_or(oc).usr())
                            .is_some_and(|u| owner_usrs.contains(&u))
                    } else {
                        is_proj(ch[0], owner_usrs, valid_locals, depth)
                    }
                }
                K::CALL_EXPR => {
                    let Some(c2) = e.referenced() else {
                        return false;
                    };
                    let parts = call_parts(e);
                    if c2.kind() == K::CXX_METHOD && !c2.is_static_method() {
                        if c2.is_in_system_header()
                            && c2.spelling() == "operator()"
                            && parts
                                .args
                                .first()
                                .is_some_and(|&a0| is_proj(a0, owner_usrs, valid_locals, depth))
                        {
                            return true;
                        }
                        let recv_ok = match parts.receiver {
                            None => true,
                            Some(r) => is_proj(r, owner_usrs, valid_locals, depth),
                        };
                        if !recv_ok {
                            return false;
                        }
                        if matches!(
                            c2.spelling().as_str(),
                            "get"
                                | "data"
                                | "operator[]"
                                | "at"
                                | "front"
                                | "back"
                                | "operator*"
                                | "operator->"
                                | "begin"
                                | "end"
                                | "find"
                                | "value"
                        ) && parts.receiver.is_some()
                        {
                            return true;
                        }
                        if c2.is_const_method()
                            && parts
                                .receiver
                                .is_none_or(|r| strip_implicit(r).kind() == K::CXX_THIS_EXPR)
                        {
                            if let Some(def2) = c2.definition() {
                                if let Some(b2) =
                                    def2.children().into_iter().find(|x| x.kind() == K::COMPOUND_STMT)
                                {
                                    return check(def2, b2, depth + 1);
                                }
                            }
                        }
                    } else if matches!(c2.kind(), K::FUNCTION_DECL | K::FUNCTION_TEMPLATE)
                        && matches!(qualified_namespaces(c2).last().map(String::as_str), Some("std" | "base"))
                        && (matches!(
                            c2.spelling().as_str(),
                            "find" | "find_if" | "begin" | "end" | "data" | "as_const"
                        ) || c2.spelling().starts_with("Find"))
                        && parts
                            .args
                            .first()
                            .is_some_and(|&a0| is_proj(a0, owner_usrs, valid_locals, depth))
                    {
                        return true;
                    }
                    false
                }
                _ => false,
            }
        }

        let mut stmts_outside_lambdas = Vec::new();
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            stmts_outside_lambdas.push(cur);
            if cur.kind() == K::LAMBDA_EXPR {
                continue;
            }
            for ch in cur.children().into_iter().rev() {
                if ch.kind() != K::LAMBDA_EXPR {
                    stack.push(ch);
                }
            }
        }

        let local_decls: Vec<Cursor<'_>> = stmts_outside_lambdas
            .iter()
            .copied()
            .filter(|n| n.kind() == K::VAR_DECL && n.storage_class() != StorageClass::STATIC)
            .collect();
        let mut valid_locals = HashSet::new();
        loop {
            let before = valid_locals.len();
            for d in &local_decls {
                let u = d.usr();
                if valid_locals.contains(&u) {
                    continue;
                }
                let init = d
                    .children()
                    .into_iter()
                    .filter(|c| {
                        !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !c.kind().is_attribute()
                    })
                    .last();
                if !init.is_some_and(|i| is_proj(i, &owner_usrs, &valid_locals, depth)) {
                    continue;
                }
                let bad_reassign = stmts_outside_lambdas.iter().any(|n| match n.kind() {
                    K::BINARY_OPERATOR if n.binary_operator_spelling() == "=" => {
                        let ch = n.children();
                        ch.len() == 2
                            && strip_implicit(ch[0])
                                .referenced()
                                .is_some_and(|r| r.usr() == u)
                            && !is_proj(ch[1], &owner_usrs, &valid_locals, depth)
                    }
                    _ => false,
                });
                if !bad_reassign {
                    valid_locals.insert(u);
                }
            }
            if valid_locals.len() == before {
                break;
            }
        }

        let returns: Vec<Cursor<'_>> = stmts_outside_lambdas
            .into_iter()
            .filter(|n| n.kind() == K::RETURN_STMT)
            .collect();
        !returns.is_empty()
            && returns.into_iter().all(|r| {
                r.children()
                    .first()
                    .is_some_and(|&e| is_proj(e, &owner_usrs, &valid_locals, depth))
            })
    }
    check(callee, body, 0)
}

/// Checks whether `body` of `const` method `callee` has a `return` expression
/// directly projecting from a `const` field of `this`, a `const`-pointee
/// parameter, a `const` static/global, or a string literal.
pub fn callee_returns_known_const_source(callee: Cursor<'_>, body: Cursor<'_>) -> bool {
    let owner = owning_class(callee);
    fn is_const_src(e: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
        let e = strip_implicit(e);
        match e.kind() {
            K::STRING_LITERAL => true,
            K::UNARY_OPERATOR if matches!(e.unary_operator_spelling().as_str(), "&" | "*") => {
                e.children().first().is_some_and(|&c| is_const_src(c, owner))
            }
            K::PAREN_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                let ch: Vec<_> = e
                    .children()
                    .into_iter()
                    .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF))
                    .collect();
                ch.len() == 1 && is_const_src(ch[0], owner)
            }
            K::CONDITIONAL_OPERATOR => {
                let ch = e.children();
                ch.len() == 3 && (is_const_src(ch[1], owner) || is_const_src(ch[2], owner))
            }
            K::ARRAY_SUBSCRIPT_EXPR => e
                .children()
                .first()
                .is_some_and(|&base| is_const_src(base, owner)),
            K::DECL_REF_EXPR => e.referenced().is_some_and(|r| match r.kind() {
                K::PARM_DECL => {
                    let pt = r.ty().canonical();
                    matches!(pt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
                        && pt.pointee().is_const_qualified()
                }
                K::VAR_DECL => is_nonlocal_var_decl(r) && is_const_type(r.ty()),
                _ => false,
            }),
            K::MEMBER_REF_EXPR => {
                if let Some(f) = own_field_ref(e, owner) {
                    if is_const_type(f.ty()) || field_pointee_or_elem_is_const(f.ty()) {
                        return true;
                    }
                }
                e.children().first().is_some_and(|&b| is_const_src(b, owner))
            }
            K::CALL_EXPR => {
                let parts = call_parts(e);
                e.referenced().is_some_and(|c2| {
                    c2.kind() == K::CXX_METHOD
                        && matches!(
                            c2.spelling().as_str(),
                            "get" | "data" | "c_str" | "operator[]" | "at" | "operator*" | "operator->"
                        )
                        && parts.receiver.is_some_and(|r| is_const_src(r, owner))
                })
            }
            _ => false,
        }
    }
    body.walk().into_iter().any(|n| {
        n.kind() == K::RETURN_STMT
            && n.children().first().is_some_and(|&e| is_const_src(e, owner))
    })
}

struct CachedOwnerInfo<'tu> {
    scoped_to_context: bool,
    all_fields: HashMap<String, Cursor<'tu>>,
    has_delete_this: bool,
}

fn build_analyzed_func_cached<'tu>(
    c: Cursor<'tu>,
    qname_override: Option<String>,
    owner_cache: &mut HashMap<(String, String), CachedOwnerInfo<'tu>>,
) -> AnalyzedFunc<'tu> {
    begin_function_notes(&c.usr());
    let owner = if c.kind() != K::FUNCTION_DECL { owning_class(c) } else { None };
    let mut mutated_fields = HashSet::new();
    let mut reassigned_fields = HashSet::new();
    let mut unverified_rawptr_fields = HashSet::new();
    let mut rawptr_field_basis = HashMap::new();
    let is_dtor = c.kind() == K::DESTRUCTOR;

    if let Some(ow) = owner {
        let d = ow.definition().unwrap_or(ow);
        let ow_ty = d.ty().canonical();
        let cache_key = (d.usr(), ow_ty.spelling());
        let info = owner_cache.entry(cache_key).or_insert_with(|| {
            let annotations = decl_annotations(d);
            let scoped_to_context = annotations.iter().any(|a| a == "rust::scoped_to(context)");
            let mut all_fields: HashMap<String, Cursor<'tu>> = HashMap::new();
            let mut has_delete_this = false;
            for ch in d.children() {
                if ch.kind() == K::FIELD_DECL {
                    all_fields.insert(ch.spelling(), ch);
                } else if ch.kind() == K::CXX_METHOD && ch.is_definition() && method_has_delete_this(ch) {
                    has_delete_this = true;
                }
            }
            for f in ow_ty.fields() {
                all_fields.entry(f.spelling()).or_insert(f);
            }
            for (n, f) in inherited_fields(ow) {
                all_fields.entry(n).or_insert(f);
            }
            CachedOwnerInfo {
                scoped_to_context,
                all_fields,
                has_delete_this,
            }
        });

        for (fname, f) in &info.all_fields {
            // Direct const-vs-mut rule: absence of `const` on a field is assumed mutable
            // and reassignable; presence of `const` is immutable.
            let field_is_const = is_const_type(f.ty());
            let is_lval_ref = f.ty().canonical().kind() == TK::LVALUEREFERENCE
                || type_has_attr(f.ty(), "rust::raw_ref");
            if !field_is_const {
                mutated_fields.insert(fname.clone());
            }
            if (!field_is_const && !is_lval_ref && !is_once_box_type(f.ty()))
                || (info.has_delete_this && (non_owning_ptr(*f) || is_unique_ptr_type(f.ty())))
            {
                reassigned_fields.insert(fname.clone());
            }
            if non_owning_ptr(*f) {
                let pd = pointee_decl(f.ty());
                let basis = if !is_dtor
                    && info.scoped_to_context
                    && (is_context_region(pd) || decl_has_attr(Some(*f), "rust::region(context)"))
                {
                    Some("pointee_liveness:context_region")
                } else if is_singleton_class(pd) {
                    Some("pointee_liveness:process_singleton")
                } else if raw_ptr_traits_allow_runtime_protection(*f) {
                    Some("pointee_liveness:raw_ptr_runtime_protection")
                } else {
                    None
                };
                match basis {
                    Some(b) => {
                        rawptr_field_basis.insert(fname.clone(), b);
                    }
                    None => {
                        unverified_rawptr_fields.insert(fname.clone());
                    }
                }
            }
        }
    }

    AnalyzedFunc {
        cursor: c,
        qname: qname_override.unwrap_or_else(|| qualified_name(c)),
        mutated_fields,
        reassigned_fields,
        unverified_rawptr_fields,
        rawptr_field_basis,
    }
}

pub fn analyze_tu<'tu>(tu: &'tu TranslationUnit<'_>, abs_path: &str) -> Vec<AnalyzedFunc<'tu>> {
    let mut defs = Vec::new();
    let mut allowed = HashSet::new();
    allowed.insert(abs_path.to_string());

    let mut seen_usrs: HashSet<String> = HashSet::new();
    let mut owner_cursors: Vec<Cursor<'tu>> = Vec::new();
    let mut seen_owners: HashSet<String> = HashSet::new();

    for c in local_defs(tu, &allowed) {
        if !is_func_kind(c.kind()) || !c.is_definition() {
            continue;
        }
        let Some(ref f_name) = c.location().file else {
            continue;
        };
        if lex_normpath(f_name) != abs_path {
            continue;
        }
        seen_usrs.insert(c.usr());
        defs.push(c);
        if c.kind() != K::FUNCTION_DECL {
            if let Some(owner) = owning_class(c) {
                let ow_usr = owner.usr();
                if seen_owners.insert(ow_usr) {
                    owner_cursors.push(owner);
                }
            }
        }
    }

    defs.sort_by_key(|x| x.extent().start_offset);

    for owner in owner_cursors {
        let d = owner.definition().unwrap_or(owner);
        for ch in d.children() {
            if matches!(ch.kind(), K::CXX_METHOD | K::DESTRUCTOR)
                && ch.is_definition()
                && seen_usrs.insert(ch.usr())
            {
                defs.push(ch);
            }
        }
    }

    let mut owner_cache = HashMap::new();
    let mut funcs = Vec::new();
    for c in defs {
        if !c.children().iter().any(|ch| ch.kind() == K::COMPOUND_STMT) {
            continue;
        }
        funcs.push(build_analyzed_func_cached(c, None, &mut owner_cache));
    }
    funcs
}

fn root_template_cursor(mut c: Cursor<'_>) -> Cursor<'_> {
    while let Some(t) = c.specialized_template() {
        if t.usr() == c.usr() {
            break;
        }
        c = t;
    }
    c
}

/// Checks whether the `.cc` file contains an explicit template instantiation
/// (`template class Foo<...>;` or `template void Bar<...>(...);`), which
/// libclang surfaces as `UNEXPOSED_DECL` starting with `template` without `<`.
pub fn tu_has_explicit_template_instantiation(tu: &TranslationUnit<'_>, abs_path: &str) -> bool {
    let mut allowed = HashSet::new();
    allowed.insert(abs_path.to_string());
    for c in local_defs(tu, &allowed) {
        if c.kind() == K::UNEXPOSED_DECL {
            let toks = c.tokens();
            if toks.first().map(|t| t.spelling.as_str()) == Some("template")
                && toks.get(1).map(|t| t.spelling.as_str()) != Some("<")
            {
                return true;
            }
        }
    }
    false
}

/// Discovers concrete specializations instantiated in `tu` for `.cc`-defined
/// templates in `funcs`, returning `(instantiated_funcs, inst_usr_to_tpl_usr)`.
pub fn collect_template_instantiations<'tu>(
    tu: &'tu TranslationUnit<'_>,
    abs_path: &str,
    funcs: &[AnalyzedFunc<'tu>],
) -> (Vec<AnalyzedFunc<'tu>>, HashMap<String, String>) {
    let mut tpl_qname_by_usr: HashMap<String, String> = HashMap::new();
    let mut tpl_by_owner_member: HashMap<(String, String, u32), String> = HashMap::new();
    let mut template_owner_usrs: HashSet<String> = HashSet::new();

    for f in funcs {
        if !in_dependent_context(f.cursor) {
            continue;
        }
        let u = f.cursor.usr();
        tpl_qname_by_usr.insert(u.clone(), f.qname.clone());
        if let Some(ow) = owning_class(f.cursor) {
            let root_ow = root_template_cursor(ow.definition().unwrap_or(ow));
            let ow_u = root_ow.usr();
            template_owner_usrs.insert(ow_u.clone());
            tpl_by_owner_member.insert((ow_u, f.cursor.spelling(), f.cursor.location().line), u);
        }
    }
    if tpl_qname_by_usr.is_empty() {
        return (Vec::new(), HashMap::new());
    }

    let mut allowed = HashSet::new();
    allowed.insert(abs_path.to_string());
    let defs = local_defs(tu, &allowed);

    let mut worklist: Vec<Cursor<'tu>> = Vec::new();
    for f in funcs {
        if !in_dependent_context(f.cursor) {
            worklist.push(f.cursor);
        }
    }
    for d in &defs {
        if d.kind() == K::VAR_DECL {
            worklist.push(*d);
        }
    }

    let mut inst_funcs: Vec<AnalyzedFunc<'tu>> = Vec::new();
    let mut inst_to_tpl: HashMap<String, String> = HashMap::new();
    let mut seen_inst_usrs: HashSet<String> = HashSet::new();
    let mut seen_record_types: HashSet<String> = HashSet::new();
    let mut inst_counts: HashMap<String, usize> = HashMap::new();

    let match_tpl = |defn: Cursor<'tu>| -> Option<String> {
        let mut cur = defn.specialized_template();
        while let Some(t) = cur {
            let tu_cand = t.definition().unwrap_or(t).usr();
            if tpl_qname_by_usr.contains_key(&tu_cand) {
                return Some(tu_cand);
            }
            if tpl_qname_by_usr.contains_key(&t.usr()) {
                return Some(t.usr());
            }
            cur = t.specialized_template();
        }
        if let Some(ow) = owning_class(defn) {
            let root_ow = root_template_cursor(ow.definition().unwrap_or(ow));
            let key = (root_ow.usr(), defn.spelling(), defn.location().line);
            if let Some(found) = tpl_by_owner_member.get(&key) {
                return Some(found.clone());
            }
        }
        None
    };

    let mut owner_cache = HashMap::new();
    let mut try_record_inst = |cand: Cursor<'tu>, worklist: &mut Vec<Cursor<'tu>>| {
        let defn = cand.definition().unwrap_or(cand);
        if !is_func_kind(defn.kind()) || in_dependent_context(defn) {
            return;
        }
        if defn.location().file.as_deref().map(lex_normpath).as_deref() != Some(abs_path) {
            return;
        }
        if !defn.children().iter().any(|ch| ch.kind() == K::COMPOUND_STMT) {
            return;
        }
        let Some(tpl_usr) = match_tpl(defn) else {
            return;
        };
        let inst_usr = defn.usr();
        if inst_usr.is_empty() || !seen_inst_usrs.insert(inst_usr.clone()) {
            return;
        }
        let idx = *inst_counts.entry(tpl_usr.clone()).and_modify(|k| *k += 1).or_insert(0);
        let qname = format!("{}#inst{idx}", tpl_qname_by_usr[&tpl_usr]);
        inst_funcs.push(build_analyzed_func_cached(defn, Some(qname), &mut owner_cache));
        inst_to_tpl.insert(inst_usr, tpl_usr);
        worklist.push(defn);
    };

    fn inspect_type_for_template_owners<'tu>(
        ty: Type<'tu>,
        depth: usize,
        template_owner_usrs: &HashSet<String>,
        seen_record_types: &mut HashSet<String>,
        out_methods: &mut Vec<Cursor<'tu>>,
    ) {
        if depth > 4 || template_owner_usrs.is_empty() {
            return;
        }
        let ct = strip_ref(ty).canonical();
        if ct.kind() == TK::POINTER {
            inspect_type_for_template_owners(
                ct.pointee(),
                depth + 1,
                template_owner_usrs,
                seen_record_types,
                out_methods,
            );
            return;
        }
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            inspect_type_for_template_owners(
                ct.array_element_type(),
                depth + 1,
                template_owner_usrs,
                seen_record_types,
                out_methods,
            );
            return;
        }
        if ct.kind() != TK::RECORD {
            return;
        }
        let n = ct.num_template_arguments().max(0) as u32;
        for i in 0..n {
            if let Some(arg) = ct.template_argument_type(i) {
                inspect_type_for_template_owners(
                    arg,
                    depth + 1,
                    template_owner_usrs,
                    seen_record_types,
                    out_methods,
                );
            }
        }
        if let Some(decl) = type_decl(ct) {
            let root = root_template_cursor(decl.definition().unwrap_or(decl));
            if template_owner_usrs.contains(&root.usr()) && seen_record_types.insert(ct.spelling())
            {
                out_methods.extend(ct.methods());
            }
        }
    }

    for d in &defs {
        if matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL) {
            let mut methods = Vec::new();
            inspect_type_for_template_owners(
                d.ty(),
                0,
                &template_owner_usrs,
                &mut seen_record_types,
                &mut methods,
            );
            for m in methods {
                try_record_inst(m, &mut worklist);
            }
        }
    }

    while let Some(root) = worklist.pop() {
        for n in root.walk() {
            let mut type_methods = Vec::new();
            if !template_owner_usrs.is_empty() {
                inspect_type_for_template_owners(
                    n.ty(),
                    0,
                    &template_owner_usrs,
                    &mut seen_record_types,
                    &mut type_methods,
                );
            }
            if matches!(
                n.kind(),
                K::CALL_EXPR
                    | K::DECL_REF_EXPR
                    | K::MEMBER_REF_EXPR
                    | K::CXX_NEW_EXPR
                    | K::CXX_DELETE_EXPR
                    | K::CXX_TEMPORARY_OBJECT_EXPR
                    | K::CXX_FUNCTIONAL_CAST_EXPR
                    | K::VAR_DECL
            ) {
                if let Some(r) = n.referenced() {
                    if !template_owner_usrs.is_empty() {
                        for ta in r.template_argument_types() {
                            inspect_type_for_template_owners(
                                ta,
                                0,
                                &template_owner_usrs,
                                &mut seen_record_types,
                                &mut type_methods,
                            );
                        }
                    }
                    try_record_inst(r, &mut worklist);
                }
            }
            for m in type_methods {
                try_record_inst(m, &mut worklist);
            }
        }
    }

    inst_funcs.sort_by_key(|f| (f.cursor.extent().start_offset, f.qname.clone()));
    (inst_funcs, inst_to_tpl)
}

fn call_retains_refcounted_this(r: Option<Cursor<'_>>) -> bool {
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

fn enclosing_ctor_initializer<'tu>(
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
fn param_retention_is_contracted(callee: Cursor<'_>, param: Cursor<'_>) -> bool {
    ["rust::noescape", "clang::noescape", "noescape", "rust::retain_checked", "rust::runs_on_caller"]
        .iter()
        .any(|a| decl_has_attr(Some(param), a) || type_tree_has_attr(param.ty(), a, 0))
        || decl_has_attr(Some(callee), "rust::noescape")
}

/// Whether the pointee of `t` is a process-lifetime or context-region type,
/// the same contracts that prove raw pointer fields.
fn pointee_lifetime_is_contracted(t: Type<'_>, owner_def: Option<Cursor<'_>>) -> bool {
    let pd = pointee_decl(t);
    pd.is_some()
        && (is_singleton_class(pd)
            || (decl_has_attr(owner_def, "rust::scoped_to(context)") && is_context_region(pd)))
}

/// How a value derived from an escape source is represented at the current
/// node while walking up from the source towards its consumer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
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

pub fn strip_ref(t: Type<'_>) -> Type<'_> {
    let ct = t.canonical();
    if matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        ct.pointee()
    } else {
        ct
    }
}

fn is_user_class_decl(d: Cursor<'_>) -> bool {
    matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE) && !d.is_in_system_header()
}

fn same_pointer_type(a: Type<'_>, b: Type<'_>) -> bool {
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
fn lhs_is_own_storage(lhs: Cursor<'_>, owner: Option<Cursor<'_>>, is_tracked: &dyn Fn(&str) -> bool) -> bool {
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
enum CallPos<'tu> {
    Callee,
    Receiver,
    Arg(usize, Cursor<'tu>),
    UnmatchedArg,
}

fn call_position<'tu>(call: Cursor<'tu>, cur: Cursor<'tu>, parents: &Parents<'tu>) -> CallPos<'tu> {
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
fn arg_pointer_is_retained(
    call: Cursor<'_>,
    i: usize,
    param: Cursor<'_>,
    pointer_ty: Type<'_>,
    fx: &TuEffects,
    owner: Option<Cursor<'_>>,
    is_tracked: &dyn Fn(&str) -> bool,
) -> Result<bool, ()> {
    let Some(callee) = call.referenced() else {
        return Ok(true);
    };
    if param_retention_is_contracted(callee, param) {
        return Ok(false);
    }
    if decl_has_attr(Some(callee), "rust::rc_clone") && bind_retention_is_bounded(call) {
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

/// Whether `init`, a direct child of constructor `ctor`, initializes a field
/// of `owner` (libclang emits the field's `MEMBER_REF` right before it).
fn is_own_member_initializer(ctor: Cursor<'_>, init: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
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
fn this_held_by_own_cancelling_field<'tu>(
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
                if is_pointer_like(t) {
                    if (crate::kernel::is_kernel_mode() && !is_func_kind(expr.kind()))
                        || type_has_attr(t.pointee(), "rust::runtime_owned")
                        || pointee_lifetime_is_contracted(t, owner_def)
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
            is_tracked,
        };
        if ctx.flow_is_retained(n, flow, ty, &src) {
            out.insert(src);
        }
    }
    out
}

struct EscapeCtx<'a, 'tu> {
    fn_cursor: Cursor<'tu>,
    root: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    refcounted: bool,
    src_owns_local_storage: bool,
    parents: &'a Parents<'tu>,
    fx: &'a TuEffects,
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
                                return callee
                                    .and_then(|c| self.fx.param_escapes.get(&c.usr()))
                                    .is_some_and(|flags| flags.get(i).copied().unwrap_or(true));
                            }
                            if src == "__this__"
                                && ((self.refcounted && call_retains_refcounted_this(callee))
                                    || this_held_by_own_cancelling_field(up, parents, self.owner))
                            {
                                return false;
                            }
                            match arg_pointer_is_retained(up, i, param, ty, self.fx, self.owner, self.is_tracked) {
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

/// The capture bounds a callee's declaration states for a by-value callback
/// parameter with `[[clang::annotate("rust::requires(<bounds>)")]]`: a
/// subset of `Send`, `Sync` and `'static`, joined by `+`. An empty list,
/// `requires()`, is the explicit statement that nothing is required and is
/// distinct from no annotation.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Bounds {
    pub send: bool,
    pub sync: bool,
    pub static_: bool,
}

impl Bounds {
    /// Canonical spelling: `Send + Sync + 'static` in that order, or empty.
    pub fn normalized(&self) -> String {
        let mut parts = Vec::new();
        if self.send {
            parts.push("Send");
        }
        if self.sync {
            parts.push("Sync");
        }
        if self.static_ {
            parts.push("'static");
        }
        parts.join(" + ")
    }

    /// The `oxid_runtime` identity function whose generic bound is this set.
    pub fn check_fn(&self) -> &'static str {
        match (self.send, self.sync, self.static_) {
            (false, false, false) => "require_declared_none",
            (true, false, false) => "require_declared_send",
            (false, true, false) => "require_declared_sync",
            (false, false, true) => "require_declared_static",
            (true, true, false) => "require_declared_send_sync",
            (true, false, true) => "require_declared_send_static",
            (false, true, true) => "require_declared_sync_static",
            (true, true, true) => "require_declared_send_sync_static",
        }
    }

    pub fn union(self, other: Bounds) -> Bounds {
        Bounds {
            send: self.send || other.send,
            sync: self.sync || other.sync,
            static_: self.static_ || other.static_,
        }
    }

    pub fn intersection(self, other: Bounds) -> Bounds {
        Bounds {
            send: self.send && other.send,
            sync: self.sync && other.sync,
            static_: self.static_ && other.static_,
        }
    }

    /// Whether every bound here is also in `other`.
    pub fn subset_of(self, other: Bounds) -> bool {
        (!self.send || other.send) && (!self.sync || other.sync) && (!self.static_ || other.static_)
    }

    /// What a caller checks for a callback parameter without any
    /// declaration: the hand-off to code the TU does not define.
    pub const DEFAULT: Bounds = Bounds { send: true, sync: false, static_: true };
}

/// What callers through one base of a virtual method rely on for a
/// callback parameter: the `rust::requires` of the nearest base that
/// declares one along that override chain, or `Bounds::DEFAULT` at a root
/// without one. An override may require no more than this.
pub struct BaseContract {
    pub qname: String,
    pub usr: String,
    pub bounds: Bounds,
    pub declared: bool,
}

pub fn base_contracts(method: Cursor<'_>, i: usize) -> Result<Vec<BaseContract>, String> {
    let mut out = Vec::new();
    for base in method.overridden_methods() {
        let Some(&p) = base.arguments().get(i) else { continue };
        if let Some(bounds) = param_requires(p)? {
            out.push(BaseContract { qname: qualified_name(base), usr: base.usr(), bounds, declared: true });
            continue;
        }
        let inherited = base_contracts(base, i)?;
        if inherited.is_empty() {
            out.push(BaseContract {
                qname: qualified_name(base),
                usr: base.usr(),
                bounds: Bounds::DEFAULT,
                declared: false,
            });
        } else {
            out.extend(inherited);
        }
    }
    Ok(out)
}

/// The guarantee a function declares for the callback it returns:
/// `rust::returns(<bounds>)` (`rust::returns_send_callback` is
/// `returns(Send + 'static)`). A virtual method without one inherits the
/// union of what its bases declare, since a caller through any base relies
/// on that base's; one that declares less than a base is an error, as its
/// callers through the base would be misled. The body's returns are
/// checked against this bound; a caller treats the result as providing
/// exactly it.
pub fn returns_contract(callee: Cursor<'_>) -> Result<Option<Bounds>, String> {
    let def = callee.definition().unwrap_or(callee);
    let mut own: Option<Bounds> = None;
    for a in decl_annotations(def).into_iter().chain(decl_annotations(callee)) {
        let b = if a == "rust::returns_send_callback" {
            Bounds { send: true, static_: true, ..Bounds::default() }
        } else if let Some(rest) = a.strip_prefix("rust::returns") {
            let inner = rest
                .trim()
                .strip_prefix('(')
                .and_then(|r| r.strip_suffix(')'))
                .ok_or_else(|| format!("malformed `{a}` on `{}`", qualified_name(callee)))?;
            parse_requires(inner).map_err(|e| format!("{e} on `{}`", qualified_name(callee)))?
        } else {
            continue;
        };
        match own {
            Some(prev) if prev != b => {
                return Err(format!(
                    "conflicting returns on `{}`: `{}` and `{}`",
                    qualified_name(callee),
                    prev.normalized(),
                    b.normalized()
                ))
            }
            _ => own = Some(b),
        }
    }
    let mut inherited: Option<Bounds> = None;
    for base in callee.overridden_methods() {
        if let Some(b) = returns_contract(base)? {
            inherited = Some(inherited.map_or(b, |i| i.union(b)));
        }
    }
    if let Some(o) = own {
        // The declaration goes on a function returning a callback by value;
        // this version covers `'static` callbacks only, a borrowed result
        // would need a lifetime the bound grammar does not spell.
        let ret = callee.result_type();
        let by_value = !matches!(ret.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER);
        if !by_value || !type_has_attr(ret, "rust::fn_mut") {
            return Err(format!(
                "`rust::returns` on `{}`, which does not return a callback by value",
                qualified_name(callee)
            ));
        }
        if !o.static_ {
            return Err(format!("`rust::returns({})` on `{}` must include `'static`", o.normalized(), qualified_name(callee)));
        }
    }
    let found = match (own, inherited) {
        (Some(o), Some(i)) if !i.subset_of(o) => {
            return Err(format!(
                "override `{}` returns `{}`, less than a base promises (`{}`)",
                qualified_name(callee),
                o.normalized(),
                i.normalized()
            ))
        }
        (Some(o), _) => Some(o),
        (None, i) => i,
    };
    if let Some(b) = found {
        note_assumption(format!("contract:rust::returns({})", b.normalized()));
    }
    Ok(found)
}

/// The bound a caller through `callee`'s static type checks for its
/// parameter `i`: the parameter's own `rust::requires`, else for a
/// virtual method the intersection of what its bases allow (the most an
/// override may require), when at least one base declares a bound.
pub fn effective_param_requires(callee: Cursor<'_>, i: usize) -> Result<Option<Bounds>, String> {
    let Some(&p) = callee.arguments().get(i) else { return Ok(None) };
    if let Some(b) = param_requires(p)? {
        return Ok(Some(b));
    }
    if !callee.is_virtual_method() {
        return Ok(None);
    }
    let bases = base_contracts(callee, i)?;
    if !bases.iter().any(|b| b.declared) {
        return Ok(None);
    }
    Ok(Some(bases.iter().fold(Bounds { send: true, sync: true, static_: true }, |acc, b| acc.intersection(b.bounds))))
}

/// Parses the text inside `rust::requires(` `)`. The grammar is
/// `bound ("+" bound)*` over `Send`, `Sync` and `'static`, with ASCII
/// whitespace around tokens; anything else (a lowercase name, `static`
/// without the quote, a duplicate, a trailing `+`, a comma) is an error
/// naming the offending text, so that a misspelt contract never reads as
/// a weaker one.
pub fn parse_requires(text: &str) -> Result<Bounds, String> {
    let body = text.trim();
    if body.is_empty() {
        return Ok(Bounds::default());
    }
    let mut b = Bounds::default();
    for raw in body.split('+') {
        let tok = raw.trim();
        let slot = match tok {
            "Send" => &mut b.send,
            "Sync" => &mut b.sync,
            "'static" => &mut b.static_,
            "" => return Err(format!("empty bound in `{text}`")),
            other => return Err(format!("unknown bound `{other}` in `{text}`")),
        };
        if *slot {
            return Err(format!("duplicate bound `{tok}` in `{text}`"));
        }
        *slot = true;
    }
    Ok(b)
}

/// The `rust::requires` contract on `param`, if any. Several annotations
/// with the same normalized bounds are one contract; different ones are a
/// conflict. A `rust::requires` next to an older callback contract on the
/// same parameter is accepted only when both say the same thing
/// (`reply_on_origin` with `'static`, `noescape` / `runs_on_caller` with a
/// set that has no `'static`); `scoped_to_receiver` carries a receiver
/// lifetime no bound set expresses.
pub fn param_requires(param: Cursor<'_>) -> Result<Option<Bounds>, String> {
    let mut found: Option<Bounds> = None;
    for a in decl_annotations(param) {
        let Some(rest) = a.strip_prefix("rust::requires") else {
            continue;
        };
        let inner = rest
            .trim()
            .strip_prefix('(')
            .and_then(|r| r.strip_suffix(')'))
            .ok_or_else(|| format!("malformed `{a}` on parameter `{}`", param.spelling()))?;
        let b = parse_requires(inner).map_err(|e| format!("{e} on parameter `{}`", param.spelling()))?;
        match found {
            Some(prev) if prev != b => {
                return Err(format!(
                    "conflicting requires on parameter `{}`: `{}` and `{}`",
                    param.spelling(),
                    prev.normalized(),
                    b.normalized()
                ));
            }
            _ => found = Some(b),
        }
    }
    let Some(b) = found else {
        return Ok(None);
    };
    note_assumption(format!("contract:rust::requires({})", b.normalized()));
    let has = |attr: &str| decl_annotations(param).iter().any(|x| x == attr);
    let conflict = (has("rust::reply_on_origin") && b != Bounds { static_: true, ..Bounds::default() })
        || ((has("rust::runs_on_caller") || has("rust::noescape") || has("clang::noescape") || has("noescape"))
            && b.static_)
        || has("rust::scoped_to_receiver");
    if conflict {
        return Err(format!(
            "requires(`{}`) conflicts with another callback contract on parameter `{}`",
            b.normalized(),
            param.spelling()
        ));
    }
    Ok(Some(b))
}

/// A `rust::requires` contract belongs on a by-value callback parameter
/// (`rust::fn_mut`, neither a reference nor a view). Anywhere else on a
/// callee's parameters it is an error rather than a contract silently
/// read as the unannotated default.
pub fn check_requires_placement(callee: Cursor<'_>) -> Result<(), String> {
    for p in callee.arguments() {
        if !decl_annotations(p).iter().any(|a| a.starts_with("rust::requires")) {
            continue;
        }
        let ct = p.ty().canonical();
        let by_value_callback = !matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
            && type_has_attr(p.ty(), "rust::fn_mut")
            && !is_pointer_like(p.ty());
        if !by_value_callback {
            return Err(format!(
                "rust::requires on `{}` of `{}`, which is not a by-value callback parameter",
                p.spelling(),
                qualified_name(callee)
            ));
        }
        param_requires(p)?;
    }
    Ok(())
}

/// What a hand-off requires of the callback's captures. Each variant
/// names its consumer for diagnostics.
#[derive(Clone)]
#[allow(dead_code)]
pub enum HandOff<'tu> {
    /// Reaches code the TU does not define with no retention contract: may
    /// run or be dropped on any thread at any later time (`Send + 'static`).
    Escapes(String),
    /// Argument of a parameter with a retention-only contract
    /// (`noescape`): run or dropped before the call returns, on a thread
    /// the contract does not name (`Send`, the frame may be borrowed).
    Call(String),
    /// Argument of a `rust::scoped_to_receiver` parameter whose receiver
    /// is a `rust::join_on_drop` local: run before that local is
    /// destroyed (`Send`, borrows must outlive the local).
    Scoped { consumer: String, receiver: Cursor<'tu> },
    /// Argument of a `rust::reply_on_origin` parameter: run or dropped on
    /// the calling sequence at a later time, only transported through
    /// other sequences (`'static`; `Send` is not required).
    OriginReply(String),
    /// Argument of a `rust::runs_on_target_sequence` parameter of a method
    /// called on the runner of the calling sequence (a `rust::current_sequence`
    /// getter's result): run or dropped on the calling sequence later, or
    /// dropped on it at once when the post is refused. `bounds` is the
    /// parameter's declaration without `Send` (`'static` when there is
    /// none): what the declaration asks beyond crossing threads stays;
    /// `waived` is what was taken out.
    OriginPost { consumer: String, bounds: Bounds, waived: Bounds },
    /// Argument of a parameter whose declaration states the complete
    /// capture bound with `rust::requires(...)`: exactly `bounds`, nothing
    /// implied. Without `'static` the callee consumes the value within
    /// the call, so the frame may be borrowed.
    Declared { consumer: String, bounds: Bounds },
    /// Stored in a field of `this` (directly, or into a container of
    /// callbacks held there): kept past the call, so `'static`; run or
    /// dropped by this object's own methods under the model's
    /// single-sequence assumption, so `Send` is not asked here. Where the
    /// field's own uses hand the value further is joined in separately
    /// (`TuEffects::callback_field_reqs`).
    Stored(String),
}

/// The indices of a function's by-value `rust::fn_mut` parameters: the
/// slots of its callback contract (`oxidizer::contract_graph`).
pub fn callback_slots(f: Cursor<'_>) -> Vec<usize> {
    f.arguments()
        .iter()
        .enumerate()
        .filter(|(_, p)| {
            let ct = p.ty().canonical();
            !matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
                && type_has_attr(p.ty(), "rust::fn_mut")
                && !is_pointer_like(p.ty())
        })
        .map(|(i, _)| i)
        .collect()
}

/// What one hand-off, or the join of several, requires of a callback's
/// captures: the trait and lifetime bounds, whether every consumer keeps
/// the value no longer than its call, the `rust::join_on_drop` receivers
/// it must not outlive, and whether an origin-reply protocol is involved.
/// Nothing is collapsed to a rank: a join keeps every condition.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Requirement {
    pub bounds: Bounds,
    /// Every consumer consumes the value before its call returns.
    pub call_bounded: bool,
    /// USRs of the `rust::join_on_drop` locals the value must not outlive.
    pub receivers: BTreeSet<String>,
    /// A consumer runs and destroys the value on the calling sequence and
    /// only transports it in between (`rust::reply_on_origin`).
    pub origin_reply: bool,
    /// The context that let a consumer ask less than its declaration or
    /// the default (`origin_post`, `origin_reply`), and the bounds it
    /// waived; a caller's record carries both so that the callee's
    /// requirement can be compared under the same context.
    pub context: Option<&'static str>,
    pub waived: Bounds,
    /// At least one consumer stated its bound with `rust::requires`.
    pub declared: bool,
}

impl Requirement {
    /// The requirement of a single hand-off.
    pub fn of(h: &HandOff<'_>) -> Requirement {
        let mut r = Requirement::default();
        match h {
            HandOff::Escapes(_) => {
                r.bounds = Bounds { send: true, static_: true, ..Bounds::default() };
            }
            HandOff::Call(_) => {
                r.bounds = Bounds { send: true, ..Bounds::default() };
                r.call_bounded = true;
            }
            HandOff::Scoped { receiver, .. } => {
                r.bounds = Bounds { send: true, ..Bounds::default() };
                r.receivers.insert(receiver.usr());
            }
            HandOff::OriginReply(_) => {
                r.bounds = Bounds { static_: true, ..Bounds::default() };
                r.origin_reply = true;
                r.context = Some("origin_reply");
                r.waived = Bounds { send: true, ..Bounds::default() };
            }
            HandOff::OriginPost { bounds, waived, .. } => {
                r.bounds = *bounds;
                r.origin_reply = true;
                r.context = Some("origin_post");
                r.waived = *waived;
            }
            HandOff::Stored(_) => {
                r.bounds = Bounds { static_: true, ..Bounds::default() };
            }
            HandOff::Declared { bounds, .. } => {
                r.bounds = *bounds;
                r.call_bounded = !bounds.static_;
                r.declared = true;
            }
        }
        r
    }

    /// Both requirements at once: the union of the bounds and receivers,
    /// call-bounded only when both are.
    pub fn join(&self, o: &Requirement) -> Requirement {
        let bounds = self.bounds.union(o.bounds);
        let waived = self.waived.union(o.waived);
        Requirement {
            bounds,
            call_bounded: self.call_bounded && o.call_bounded,
            receivers: self.receivers.union(&o.receivers).cloned().collect(),
            origin_reply: self.origin_reply || o.origin_reply,
            context: self.context.or(o.context),
            // A bound another consumer requires is not waived.
            waived: Bounds {
                send: waived.send && !bounds.send,
                sync: waived.sync && !bounds.sync,
                static_: waived.static_ && !bounds.static_,
            },
            declared: self.declared || o.declared,
        }
    }

    /// The requirement a caller sees for a value it stored in a local, a
    /// field or a TU-local callee's parameter before the consumer: the
    /// storage loses the frame lifetime and the receiver identity, so a
    /// value that is kept past a call must be `Send + 'static` (an
    /// origin reply through storage included), and one that is not is
    /// call-bounded.
    pub fn via_storage(&self) -> Requirement {
        let mut r = self.clone();
        r.receivers.clear();
        r.origin_reply = false;
        r.context = None;
        r.waived = Bounds::default();
        if r.bounds.static_ {
            r.bounds.send = true;
            r.call_bounded = false;
        } else {
            r.call_bounded = true;
        }
        r
    }

    /// The requirement a caller sees for a value it forwards into a
    /// TU-local callee's parameter: the callee runs on the caller's
    /// sequence within the call, so the callee's own requirement carries
    /// over as it is, its `join_on_drop` receivers (locals of the callee,
    /// joined before it returns) becoming a call-bounded `Send` for the
    /// caller.
    pub fn via_param(&self) -> Requirement {
        let mut r = self.clone();
        if !r.receivers.is_empty() {
            r.receivers.clear();
            r.bounds.send = true;
            if !r.bounds.static_ {
                r.call_bounded = true;
            }
        }
        r
    }

    /// Whether `self` asks no more of the captures than `declared`, bound
    /// by bound. An origin reply asks `'static` of the captures and offers
    /// the origin sequence in return, so a `'static` declaration covers
    /// it; a `join_on_drop` receiver is a local of the body, joined before
    /// the body returns, so it asks nothing of the caller beyond `Send`.
    pub fn within(&self, declared: Bounds) -> bool {
        (!self.bounds.send || declared.send)
            && (!self.bounds.sync || declared.sync)
            && (!self.bounds.static_ || declared.static_)
            && (!self.origin_reply || declared.static_)
    }

    /// Whether the value is kept no longer than something the frame can
    /// see: the call, or a `join_on_drop` local.
    pub fn retention_bounded(&self) -> bool {
        !self.bounds.static_ && (self.call_bounded || !self.receivers.is_empty())
    }

    /// `Send + 'static`, `Send; call`, `Send; scoped`, `'static;
    /// origin_reply`, or empty.
    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        let b = self.bounds.normalized();
        if !b.is_empty() {
            parts.push(b);
        }
        if self.call_bounded && !self.bounds.static_ {
            parts.push("call".to_string());
        }
        if !self.receivers.is_empty() {
            parts.push("scoped".to_string());
        }
        if self.origin_reply {
            parts.push("origin_reply".to_string());
        }
        parts.join("; ")
    }

    /// The `oxid_runtime` identity function for the bounds alone; the
    /// receivers are checked by `require_send_scoped` around it.
    pub fn check_fn(&self) -> &'static str {
        self.bounds.check_fn()
    }
}

impl HandOff<'_> {
    pub fn kind(&self) -> String {
        match self {
            HandOff::Escapes(_) => "escapes".to_string(),
            HandOff::Stored(_) => "stored".to_string(),
            HandOff::Call(_) => "call".to_string(),
            HandOff::OriginReply(_) => "origin_reply".to_string(),
            HandOff::OriginPost { bounds, .. } => format!("origin_post[{}]", bounds.normalized()),
            HandOff::Scoped { .. } => "scoped".to_string(),
            HandOff::Declared { bounds, .. } => format!("declared[{}]", bounds.normalized()),
        }
    }

    pub fn consumer(&self) -> &str {
        match self {
            HandOff::Escapes(c) | HandOff::Call(c) | HandOff::OriginReply(c) | HandOff::Stored(c) => c,
            HandOff::Scoped { consumer, .. }
            | HandOff::Declared { consumer, .. }
            | HandOff::OriginPost { consumer, .. } => consumer,
        }
    }
}

/// The hand-offs a bound value reaches (`callback_value_is_handed`).
pub struct HandOffReport<'tu> {
    /// The join of every hand-off's requirement, or `None` when the value
    /// is consumed before the enclosing full expression ends.
    pub requirement: Option<Requirement>,
    /// Every hand-off found, with the declaration it went to when known.
    pub consumers: Vec<(HandOff<'tu>, Option<HandOffSite>)>,
    /// Parameters of TU-local callees the value was forwarded into, as
    /// (callee USR, parameter index): the edges of the callback contract
    /// graph (`oxidizer::contract_graph`).
    pub forwards: Vec<(String, usize)>,
    /// The contracts the requirement rests on (see `ContractDep`).
    pub deps: Vec<ContractDep>,
    /// Whether the value passed through a local, a field or a parameter
    /// before any consumer. Only a value that did not is retained no
    /// longer than its strongest hand-off says, which lets the bind's
    /// pointer arguments borrow the frame rather than escape it.
    pub through_storage: bool,
    /// A malformed or conflicting `rust::requires` on a consumer the value
    /// reached: the verdict is a contract error, not a hand-off.
    pub contract_error: Option<String>,
}

impl HandOffReport<'_> {
    pub fn retention_is_bounded(&self) -> bool {
        !self.through_storage && self.requirement.as_ref().is_none_or(|r| r.retention_bounded())
    }
}

/// The declaration a hand-off went to: the callee and its parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandOffSite {
    pub callee_usr: String,
    pub callee_qname: String,
    pub param_index: usize,
}

/// A contract a function's verdict rests on: the bound of parameter
/// `param_index` of `callee`, taken from its declaration (`declaration`,
/// `origin_post` for a declaration read under a current-sequence
/// receiver) or from its TU-local body (`body`). When that body later
/// refutes its own declaration, every function that used the contract is
/// unresolved (`oxidize_file_per_function`); the linker does the same
/// across files from the `depends` records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractDep {
    pub callee_usr: String,
    pub callee_qname: String,
    /// The contract's subject on the callee: a callback parameter slot, or
    /// the callback it returns.
    pub slot: ContractSlot,
    pub basis: &'static str,
    pub bounds: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractSlot {
    Param(usize),
    Return,
}

impl ContractDep {
    /// The `requirements` record, `via` naming what carried the value:
    /// `bind`, `param <name>`, `field <name>` or `producer`.
    pub fn record(&self, via: &str) -> String {
        let (idx, slot) = match self.slot {
            ContractSlot::Param(i) => (i.to_string(), "parameter"),
            ContractSlot::Return => ("null".to_string(), "return"),
        };
        format!(
            "{{\"subject\": \"depends\", \"name\": \"{}\", \"usr\": \"{}\", \"param_index\": {idx}, \"slot\": \"{slot}\", \"bounds\": \"{}\", \"basis\": \"{}\", \"via\": \"{}\"}}",
            json_escape(&self.callee_qname),
            json_escape(&self.callee_usr),
            self.bounds,
            self.basis,
            json_escape(via),
        )
    }
}

/// Where a callback value ends up once built.
enum CallbackSink<'tu> {
    /// Reaches code the TU does not define; see `HandOff`.
    Handed(HandOff<'tu>, Option<HandOffSite>),
    /// Stored in a local, a field of `this`, or a parameter of a TU-local
    /// callee; later uses of that declaration continue the search.
    Stored(Cursor<'tu>),
    /// Consumed in place (run, queried, overwritten) or discarded.
    Dropped,
    /// A consumer whose `rust::requires` contract does not parse or
    /// conflicts with another contract on the same parameter.
    Invalid(String),
}

/// A local, parameter, or field of `this` named by `e`.
fn own_storage_decl<'tu>(e: Cursor<'tu>, owner: Option<Cursor<'tu>>) -> Option<Cursor<'tu>> {
    let e = strip_implicit(e);
    let r = e.referenced()?;
    match (e.kind(), r.kind()) {
        (K::DECL_REF_EXPR, K::VAR_DECL | K::PARM_DECL) if r.storage_class() != StorageClass::STATIC => {
            Some(r)
        }
        (K::MEMBER_REF_EXPR, K::FIELD_DECL) if owner.is_some() => match e.children().first() {
            None => Some(r),
            Some(&b) if strip_implicit(b).kind() == K::CXX_THIS_EXPR => Some(r),
            Some(_) => None,
        },
        _ => None,
    }
}

/// Follows a callback value upward from `start` to its consumer. Casts,
/// `std::move`, nested `rust::rc_clone` calls (binding the callback into
/// another), the callback type's own constructors, and callback-returning
/// methods on it (`Then`) are transparent.
fn callback_sink<'tu>(
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    fx: &TuEffects,
) -> CallbackSink<'tu> {
    use CallbackSink::*;
    let escapes = |c: String| Handed(HandOff::Escapes(c), None);
    let mut cur = start;
    while let Some(up) = parent_of(parents, cur) {
        match up.kind() {
            k if is_cast_kind(k) => {}
            K::CONDITIONAL_OPERATOR | K::MEMBER_REF_EXPR => {}
            K::CALL_EXPR => {
                let Some(callee) = up.referenced() else {
                    return escapes("<unresolved call>".to_string());
                };
                let ctor_of_callback = callee.kind() == K::CONSTRUCTOR
                    && (decl_has_attr(owning_class(callee), "rust::fn_mut") || is_callback_container(up.ty()));
                // `a.Then(b)`: the result holds `b`, and the result's own
                // hand-off decides.
                if is_std_forwarding_fn(callee)
                    || decl_has_attr(Some(callee), "rust::rc_clone")
                    || ctor_of_callback
                    || composes_callback(callee, up.ty())
                {
                    cur = up;
                    continue;
                }
                match call_position(up, cur, parents) {
                    CallPos::Callee | CallPos::Receiver => {
                        if !type_has_attr(strip_ref(callee.result_type()), "rust::fn_mut") {
                            return Dropped;
                        }
                    }
                    CallPos::Arg(i, param) => {
                        if callee.spelling() == "operator=" {
                            return match call_parts(up).receiver.and_then(|r| own_storage_decl(r, owner)) {
                                Some(d) => Stored(d),
                                None => escapes(qualified_name(callee)),
                            };
                        }
                        // Put into a container of callbacks this frame or
                        // object owns: stored there, followed from there.
                        if is_container_insertion(callee) {
                            if let Some(d) = call_parts(up)
                                .receiver
                                .and_then(|r| own_storage_decl(r, owner))
                                .filter(|d| is_callback_container(d.ty()))
                            {
                                return Stored(d);
                            }
                        }
                        let site = Some(HandOffSite {
                            callee_usr: callee.usr(),
                            callee_qname: qualified_name(callee),
                            param_index: i,
                        });
                        // A declared bound applies at the call site whether
                        // or not the callee's body is in this TU; the body
                        // is checked against its own declaration separately.
                        let declared = match effective_param_requires(callee, i) {
                            Err(e) => return Invalid(e),
                            Ok(d) => d,
                        };
                        // A task posted to the runner of the calling sequence
                        // runs there later, or is dropped there (at once if
                        // the post is refused): crossing threads is not
                        // asked, the rest of the declaration is.
                        if decl_has_attr(Some(param), "rust::runs_on_target_sequence")
                            && call_parts(up).receiver.is_some_and(receiver_is_current_sequence)
                        {
                            let full = declared.unwrap_or(Bounds { send: true, static_: true, ..Bounds::default() });
                            let bounds = Bounds { send: false, ..full };
                            let waived = Bounds { send: full.send, ..Bounds::default() };
                            return Handed(
                                HandOff::OriginPost { consumer: qualified_name(callee), bounds, waived },
                                site,
                            );
                        }
                        if let Some(bounds) = declared {
                            return Handed(HandOff::Declared { consumer: qualified_name(callee), bounds }, site);
                        }
                        // A virtual callee's body in this TU is not the one
                        // dispatch necessarily reaches; without a declaration
                        // the call is checked like one to unknown code.
                        if fx.local_fns.contains(&callee.usr()) && !callee.is_virtual_method() {
                            let def = callee.definition().unwrap_or(callee);
                            if let Some(&p) = def.arguments().get(i) {
                                return Stored(p);
                            }
                        }
                        if decl_has_attr(Some(param), "rust::runs_on_caller") {
                            return Dropped;
                        }
                        if decl_has_attr(Some(param), "rust::scoped_to_receiver") {
                            let receiver = call_parts(up)
                                .receiver
                                .and_then(|r| own_storage_decl(r, owner))
                                .filter(|d| {
                                    d.kind() == K::VAR_DECL
                                        && type_has_attr(strip_ref(d.ty()), "rust::join_on_drop")
                                });
                            // A worker that is not a local of this frame
                            // (a field, a parameter) joins at a point the
                            // frame does not see.
                            return match receiver {
                                Some(receiver) => Handed(
                                    HandOff::Scoped { consumer: qualified_name(callee), receiver },
                                    site,
                                ),
                                None => Handed(HandOff::Escapes(qualified_name(callee)), site),
                            };
                        }
                        if decl_has_attr(Some(param), "rust::reply_on_origin") {
                            return Handed(HandOff::OriginReply(qualified_name(callee)), site);
                        }
                        if callback_param_is_noescape(callee, param) {
                            return Handed(HandOff::Call(qualified_name(callee)), site);
                        }
                        if is_sync_callback_callee(callee) {
                            return Dropped;
                        }
                        return Handed(HandOff::Escapes(qualified_name(callee)), site);
                    }
                    CallPos::UnmatchedArg => {
                        if is_sync_callback_callee(callee) {
                            return Dropped;
                        }
                        return escapes(qualified_name(callee));
                    }
                }
            }
            K::BINARY_OPERATOR => {
                let op = up.binary_operator_spelling();
                if op != "=" {
                    return escapes(format!("operator{op}"));
                }
                let lhs = up.children().first().copied();
                if lhs.is_some_and(|l| is_ancestor_of(parents, l, cur)) {
                    return Dropped;
                }
                return match lhs.and_then(|l| own_storage_decl(l, owner)) {
                    Some(d) => Stored(d),
                    None => escapes("assignment".to_string()),
                };
            }
            K::VAR_DECL => {
                // An init-capture is a member of the closure, not a local:
                // the lambda carries the value from here on.
                match parent_of(parents, up) {
                    Some(l) if l.kind() == K::LAMBDA_EXPR => {
                        cur = l;
                        continue;
                    }
                    _ => return Stored(up),
                }
            }
            K::CONSTRUCTOR => {
                let ch = up.children();
                let field = ch
                    .iter()
                    .position(|c| c.key() == cur.key())
                    .and_then(|i| i.checked_sub(1))
                    .and_then(|i| ch.get(i))
                    .filter(|c| c.kind() == K::MEMBER_REF)
                    .and_then(|c| c.referenced());
                return match field {
                    Some(f) if owner.is_some() => Stored(f),
                    _ => escapes("member_initializer".to_string()),
                };
            }
            K::RETURN_STMT => {
                // Returned under a `rust::returns` declaration: exactly that
                // bound; without one, the default of a value that leaves.
                let mut f = up;
                while let Some(p) = parent_of(parents, f) {
                    f = p;
                }
                return match returns_contract(f) {
                    Err(e) => Invalid(e),
                    Ok(Some(bounds)) => Handed(HandOff::Declared { consumer: "return".to_string(), bounds }, None),
                    Ok(None) => escapes("return".to_string()),
                };
            }
            K::CXX_FOR_RANGE_STMT => {
                // A container of callbacks as the range: each element goes
                // to the loop variable.
                let ch = up.children();
                let is_range = ch.iter().skip(1).any(|c| c.key() == cur.key());
                return match ch.first() {
                    Some(&var) if is_range && var.kind() == K::VAR_DECL && is_callback_container(cur.ty()) => Stored(var),
                    _ => Dropped,
                };
            }
            K::COMPOUND_STMT
            | K::DECL_STMT
            | K::IF_STMT
            | K::WHILE_STMT
            | K::DO_STMT
            | K::FOR_STMT
            | K::SWITCH_STMT
            | K::CASE_STMT => return Dropped,
            k => return escapes(format!("{k:?}")),
        }
        cur = up;
    }
    Dropped
}

/// Whether the first call that consumes the value at `start` (through
/// casts and `std::move`) receives it in a parameter carrying `attr`.
pub fn direct_consumer_param_has_attr<'tu>(
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    attr: &str,
) -> bool {
    let mut cur = start;
    while let Some(up) = parent_of(parents, cur) {
        if is_cast_kind(up.kind()) {
            cur = up;
            continue;
        }
        if up.kind() != K::CALL_EXPR {
            return false;
        }
        let Some(callee) = up.referenced() else {
            return false;
        };
        if is_std_forwarding_fn(callee) {
            cur = up;
            continue;
        }
        return match call_position(up, cur, parents) {
            CallPos::Arg(_, param) => decl_has_attr(Some(param), attr),
            _ => false,
        };
    }
    false
}

fn is_sync_callback_callee(callee: Cursor<'_>) -> bool {
    if is_sync_std_algorithm(callee) {
        return true;
    }
    let qn = qualified_name(callee);
    if crate::chrome::is_sync_trace_callback_callee(&qn) {
        note_assumption("contract:perfetto:sync_trace_callback");
        return true;
    }
    false
}

/// Standard library algorithms that invoke their callable argument strictly
/// synchronously on the calling thread before returning (excluding C++17
/// parallel/unsequenced execution-policy overloads).
fn is_sync_std_algorithm(callee: Cursor<'_>) -> bool {
    if !callee.is_in_system_header() {
        return false;
    }
    let qn = qualified_name(callee);
    if !qn.starts_with("std::") {
        return false;
    }
    if callee
        .arguments()
        .first()
        .is_some_and(|p| p.ty().canonical().spelling().contains("execution::"))
    {
        return false;
    }
    let name = callee.spelling();
    matches!(
        name.as_str(),
        "sort"
            | "stable_sort"
            | "partial_sort"
            | "partial_sort_copy"
            | "nth_element"
            | "is_sorted"
            | "is_sorted_until"
            | "find_if"
            | "find_if_not"
            | "adjacent_find"
            | "find_first_of"
            | "find_end"
            | "search"
            | "search_n"
            | "for_each"
            | "for_each_n"
            | "transform"
            | "copy_if"
            | "remove_if"
            | "remove_copy_if"
            | "replace_if"
            | "replace_copy_if"
            | "count_if"
            | "all_of"
            | "any_of"
            | "none_of"
            | "equal"
            | "mismatch"
            | "lexicographical_compare"
            | "partition"
            | "stable_partition"
            | "partition_copy"
            | "partition_point"
            | "is_partitioned"
            | "lower_bound"
            | "upper_bound"
            | "equal_range"
            | "binary_search"
            | "merge"
            | "inplace_merge"
            | "includes"
            | "set_union"
            | "set_intersection"
            | "set_difference"
            | "set_symmetric_difference"
            | "min"
            | "max"
            | "minmax"
            | "min_element"
            | "max_element"
            | "minmax_element"
            | "clamp"
            | "unique"
            | "unique_copy"
            | "erase_if"
            | "accumulate"
            | "inner_product"
            | "partial_sum"
            | "adjacent_difference"
            | "generate"
            | "generate_n"
            | "make_heap"
            | "push_heap"
            | "pop_heap"
            | "sort_heap"
            | "is_heap"
            | "is_heap_until"
            | "visit"
            | "call_once"
    )
}

/// Whether `param` of `callee` carries a retention-only contract: the
/// callback is run or dropped before the call returns. The contract says
/// nothing about the thread that runs it; `rust::runs_on_caller` does.
fn callback_param_is_noescape(callee: Cursor<'_>, param: Cursor<'_>) -> bool {
    decl_has(Some(param), crate::attrs::ContractAttr::Noescape)
        || decl_has(Some(callee), crate::attrs::ContractAttr::Noescape)
}

/// The strongest hand-off the callback value at `start` reaches: an
/// argument of a callee without a TU-local body, the function's return
/// value, or a consumer the walk does not understand (see `HandOff`).
/// Storage is followed: later uses of a local in the same function, and
/// the TU-wide verdict for a parameter of a TU-local callee or a field of
/// `this` (`TuEffects::handed_callback_*`, `called_callback_*`).
pub fn callback_value_is_handed<'tu>(
    fn_cursor: Cursor<'tu>,
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    fx: &TuEffects,
) -> HandOffReport<'tu> {
    let mut pending = vec![start];
    let mut seen_locals: HashSet<String> = HashSet::new();
    let mut requirement: Option<Requirement> = None;
    let mut consumers: Vec<(HandOff<'tu>, Option<HandOffSite>)> = Vec::new();
    let mut forwards: Vec<(String, usize)> = Vec::new();
    let mut deps: Vec<ContractDep> = Vec::new();
    let mut through_storage = false;
    let mut contract_error = None;
    let mut add = |r: Requirement| {
        requirement = Some(match requirement.take() {
            None => r,
            Some(s) => s.join(&r),
        });
    };
    while let Some(n) = pending.pop() {
        match callback_sink(parents, n, owner, fx) {
            CallbackSink::Handed(h, site) => {
                add(Requirement::of(&h));
                let basis = match h {
                    HandOff::Declared { .. } => Some("declaration"),
                    HandOff::OriginPost { .. } => Some("origin_post"),
                    _ => None,
                };
                if let (Some(basis), Some(site)) = (basis, &site) {
                    deps.push(ContractDep {
                        callee_usr: site.callee_usr.clone(),
                        callee_qname: site.callee_qname.clone(),
                        slot: ContractSlot::Param(site.param_index),
                        basis,
                        bounds: Requirement::of(&h).bounds.normalized(),
                    });
                }
                consumers.push((h, site));
            }
            CallbackSink::Dropped => {}
            CallbackSink::Invalid(e) => {
                if contract_error.is_none() {
                    contract_error = Some(e);
                }
            }
            CallbackSink::Stored(d) => {
                through_storage = true;
                let usr = d.usr();
                match d.kind() {
                    K::PARM_DECL | K::FIELD_DECL => {
                        let (reqs, what) = if d.kind() == K::PARM_DECL {
                            (&fx.callback_param_reqs, "param")
                        } else {
                            (&fx.callback_field_reqs, "field")
                        };
                        let site = (d.kind() == K::PARM_DECL)
                            .then(|| d.semantic_parent())
                            .flatten()
                            .filter(|f| is_func_kind(f.kind()))
                            .and_then(|f| {
                                let idx = f.arguments().iter().position(|a| a.usr() == usr)?;
                                Some(HandOffSite {
                                    callee_usr: f.usr(),
                                    callee_qname: qualified_name(f),
                                    param_index: idx,
                                })
                            });
                        if let Some(site) = &site {
                            forwards.push((site.callee_usr.clone(), site.param_index));
                        }
                        if d.kind() == K::FIELD_DECL {
                            let h = HandOff::Stored(d.spelling());
                            add(Requirement::of(&h));
                            consumers.push((h, None));
                        }
                        if let Some(r) = reqs.get(&usr) {
                            let stored = if d.kind() == K::PARM_DECL { r.via_param() } else { r.via_storage() };
                            // The requirement came from the callee's body
                            // (a parameter) or from the uses of the field,
                            // each resting on contracts of its own.
                            match (&site, d.kind()) {
                                (Some(site), K::PARM_DECL) => deps.push(ContractDep {
                                    callee_usr: site.callee_usr.clone(),
                                    callee_qname: site.callee_qname.clone(),
                                    slot: ContractSlot::Param(site.param_index),
                                    basis: "body",
                                    bounds: stored.bounds.normalized(),
                                }),
                                _ => {
                                    if let Some(more) = fx.callback_field_deps.get(&usr) {
                                        deps.extend(more.iter().cloned());
                                    }
                                }
                            }
                            let name = format!("{what} {}", d.spelling());
                            consumers.push((
                                if stored.bounds.static_ { HandOff::Escapes(name) } else { HandOff::Call(name) },
                                site,
                            ));
                            add(stored);
                        }
                    }
                    _ => {
                        if !seen_locals.insert(usr.clone()) {
                            continue;
                        }
                        for use_ in fn_cursor.walk() {
                            if use_.kind() == K::DECL_REF_EXPR
                                && use_.referenced().is_some_and(|r| r.usr() == usr)
                            {
                                pending.push(use_);
                            }
                        }
                    }
                }
            }
        }
    }
    deps.dedup();
    HandOffReport { requirement, consumers, forwards, deps, through_storage, contract_error }
}

/// A call to a `rust::rc_clone` callee that yields a `rust::fn_mut` value:
/// `base::BindOnce` / `BindRepeating`. Its arguments are the callback's
/// captures.
pub fn is_bind_call(n: Cursor<'_>) -> bool {
    n.kind() == K::CALL_EXPR
        && decl_has_attr(n.referenced(), "rust::rc_clone")
        && type_has_attr(strip_ref(n.ty()), "rust::fn_mut")
}

/// A call with a `rust::args_to_target` parameter: the arguments passed to
/// such parameters are bound into a task that runs on another sequence
/// (`SequenceBound` construction, `emplace`, `AsyncCall(..).WithArgs`).
/// They are typed like a bind's captures and always escape.
pub fn is_args_to_target_call(n: Cursor<'_>) -> bool {
    n.kind() == K::CALL_EXPR
        && n.referenced().is_some_and(|c| {
            c.arguments().iter().any(|p| decl_has_attr(Some(*p), "rust::args_to_target"))
        })
}

/// A bind or a posting call: its (annotated) arguments are captures.
pub fn is_capturing_call(n: Cursor<'_>) -> bool {
    is_bind_call(n) || is_args_to_target_call(n)
}

/// The arguments of a capturing call that become captures: every
/// argument of a bind, the `rust::args_to_target` arguments of a posting
/// call.
pub fn capture_args<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    if is_bind_call(call) {
        return call_args(call);
    }
    call_arg_param_pairs(call)
        .into_iter()
        .filter(|(_, p)| decl_has_attr(Some(*p), "rust::args_to_target"))
        .map(|(a, _)| a)
        .collect()
}

/// Whether a value of type `t` holds no data at all: a function pointer,
/// or a record with no field through any base (`std::default_delete`, a
/// stateless deleter). What such a value does when invoked is a question
/// of call effects, not of what it carries to another sequence. An
/// incomplete type is not known to be empty.
pub fn value_is_stateless(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize) -> bool {
        if depth > LAYOUT_WALK_DEPTH_LIMIT {
            return false;
        }
        let ct = ty.canonical();
        if ct.kind() != TK::RECORD || ct.size_of() < 0 {
            return false;
        }
        ct.fields().is_empty() && ct.base_classes().iter().all(|b| walk(b.ty(), depth + 1))
    }
    let ct = t.canonical();
    if ct.kind() == TK::POINTER {
        return matches!(ct.pointee().canonical().kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO);
    }
    walk(t, 0)
}

pub fn is_atomic_type(t: Type<'_>) -> bool {
    let ct = t.canonical();
    if ct.kind() == TK::ATOMIC || crate::kernel::is_atomic_type(t) {
        return true;
    }
    if type_has_attr(t, "rust::atomic") {
        return true;
    }
    if ct.kind() == TK::RECORD {
        if let Some(d) = type_decl(ct) {
            return !is_user_record(d)
                && d.spelling() == "atomic"
                && qualified_namespaces(d).last().map(|s| s.as_str()) == Some("std");
        }
    }
    false
}

/// Whether an owned value of type `t` carries nothing another sequence
/// could observe through it: a scalar, or a standard library record (or
/// `rust::container`) that is not a pointer wrapper, whose template
/// arguments are plain data and whose layout reaches no code or user type
/// (`record_layout_carries_code`). A user record is not plain data: no
/// contract says what its members alias.
pub fn is_plain_data_type(t: Type<'_>) -> bool {
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return true;
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY) {
        return is_plain_data_type(ct.array_element_type());
    }
    if k != TK::RECORD {
        return false;
    }
    let Some(d) = type_decl(ct) else {
        return false;
    };
    if is_user_record(d)
        || is_sync_primitive_type(t)
        || is_atomic_type(t)
        || type_has_attr_matching(ct, crate::attrs::ContractAttr::is_pointer_wrapper)
    {
        return false;
    }
    let n = ct.num_template_arguments();
    if !(0..n.max(0)).all(|i| {
        ct.template_argument_type(i as u32)
            .map_or_else(|| special_members_are_defaulted(ct), is_plain_data_type)
    }) {
        return false;
    }
    let mut seen = HashSet::new();
    !record_layout_carries_code(d, 0, &mut seen)
}

pub fn is_provably_self_contained_record(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 8 || is_non_owning_type(ty) {
            return false;
        }
        if is_plain_data_type(ty) {
            return true;
        }
        let sr = strip_ref(ty);
        if type_has_attr(sr, "rust::box")
            || type_has_attr(sr, "rust::rc")
            || type_has_attr(sr, "rust::rc_atomic")
            || type_has_attr(sr, "rust::container")
        {
            return true;
        }
        let ct = sr.canonical();
        if type_has_attr(sr, "rust::owns_args") || type_has_attr(ct, "rust::owns_args") {
            let n = ct.num_template_arguments();
            return n > 0
                && (0..n).all(|i| {
                    ct.template_argument_type(i as u32)
                        .map_or(true, |arg| walk(arg, depth + 1, seen))
                });
        }
        match ct.kind() {
            k if is_scalar_kind(k) => true,
            TK::CONSTANTARRAY => walk(ct.array_element_type(), depth + 1, seen),
            TK::RECORD => {
                if ct.size_of() < 0 {
                    return false;
                }
                let Some(d) = type_decl(ct) else {
                    return false;
                };
                let def = d.definition().unwrap_or(d);
                if !def.is_definition() {
                    return false;
                }
                let u = def.usr();
                if !u.is_empty() && !seen.insert(u.clone()) {
                    return true;
                }
                let ok = ct.fields().into_iter().all(|f| walk(f.ty(), depth + 1, seen))
                    && ct.base_classes().into_iter().all(|b| walk(b.ty(), depth + 1, seen));
                if !u.is_empty() {
                    seen.remove(&u);
                }
                ok
            }
            _ => false,
        }
    }
    let mut seen = HashSet::new();
    walk(t, 0, &mut seen)
}
