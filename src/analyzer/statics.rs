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


//! Static storage, `Sync` composition, and lazy-lock verification.

use super::*;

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

pub(super) fn record_has_sync_primitive_field(t: Type<'_>) -> bool {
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

pub(super) fn record_has_unsync_mutable_field(t: Type<'_>) -> bool {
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

pub(super) fn is_scalar_composable_type(t: Type<'_>, depth: usize) -> bool {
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

pub(super) fn has_shallow_mutable_wrapper(t: Type<'_>) -> bool {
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
            || ((d.is_in_system_header() || crate::abseil::is_trusted_library_decl(d))
                && crate::abseil::is_sync_primitive(&ns_vec, sp.as_str()))
        {
            return true;
        }
    }
    false
}

pub(super) fn is_sync_lock_guard_type(t: Type<'_>) -> bool {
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
            || ((d.is_in_system_header() || crate::abseil::is_trusted_library_decl(d))
                && crate::abseil::is_lock_guard(&ns_vec, sp.as_str()));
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

pub(super) fn track_nonconst_ptr(t: Type<'_>) -> bool {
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

pub(super) fn var_has_guarded_by(v: Cursor<'_>, file_cache: &mut HashMap<String, Vec<String>>) -> bool {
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
