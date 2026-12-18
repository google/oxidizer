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


mod callbacks;
mod contracts;
mod effects;
mod escape;
mod statics;

pub use callbacks::*;
pub use contracts::*;
pub use effects::*;
pub use escape::*;
pub use statics::*;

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


pub(super) const ASSIGN_TOKENS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<=", ">>="];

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

pub(super) fn is_scope_kind(k: K) -> bool {
    matches!(k, K::NAMESPACE | K::LINKAGE_SPEC | K::UNEXPOSED_DECL)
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

/// Qualified name with inline namespaces (such as `absl::lts_*` or `std::__Cr`)
/// omitted so out-of-line contract tables match across ABI versions.
pub fn canonical_qualified_name(cursor: Cursor<'_>) -> String {
    let sp = cursor.spelling();
    let mut parts = vec![if sp.is_empty() { "?".to_string() } else { sp }];
    let mut c = cursor.semantic_parent();
    while let Some(cur) = c {
        if cur.kind() == K::TRANSLATION_UNIT {
            break;
        }
        if cur.kind() == K::NAMESPACE && cur.is_inline_namespace() {
            c = cur.semantic_parent();
            continue;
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

pub(super) struct CachedOwnerInfo<'tu> {
    scoped_to_context: bool,
    all_fields: HashMap<String, Cursor<'tu>>,
    has_delete_this: bool,
}

pub(super) fn build_analyzed_func_cached<'tu>(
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

pub(super) fn root_template_cursor(mut c: Cursor<'_>) -> Cursor<'_> {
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
