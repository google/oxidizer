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


//! FFI thunk construction, subexpression lifting, lock/guard checks, and pure
//! read-projection classification.

use super::*;


pub(super) struct ThunkParam {
    pub(super) extern_rust_ty: RustType,
    pub(super) wrapper_rust_ty: RustType,
    pub(super) wrapper_to_raw: String,
    pub(super) caller_rust_expr: String,
}

struct ThunkAnalysis {
    escaping: HashSet<String>,
    used_bindings: Vec<(LocalBinding, String)>,
    seen_usrs: HashSet<String>,
    mutated_binding_usrs: HashSet<String>,
    borrowed_scalar_usrs: HashSet<String>,
    duplicate_call_sources: HashSet<String>,
    needs_this: bool,
    has_external_call: bool,
    has_self_mut_call: bool,
    has_scott_meyers_mut: bool,
    has_manual_dealloc: bool,
    accessed_fields: BTreeMap<String, (bool, bool, bool)>,
    accessed_ptr_fields: HashSet<String>,
    scalar_fields: HashSet<String>,
    has_lifted_field_ref: bool,
    /// `GUARDED_BY` fields read while their non-reentrant lock is held:
    /// no caller code can reassign them during an external call, since
    /// doing so needs the same lock.
    lock_held_fields: HashSet<String>,
    result_checks: Vec<String>,
}

struct ThisThunkHazards {
    has_delete_this: bool,
    has_escape: bool,
    has_call_on_reassigned_field: bool,
    has_unverified_rawptr: bool,
    ext_call_mutates_this: bool,
    any_field_mutated: bool,
    is_pure_read_projection: bool,
    mut_ret_mutates_this: bool,
}

struct AssembledThunkParams {
    extern_p: Vec<FnParam>,
    wrapper_p: Vec<FnParam>,
    forward_p: Vec<String>,
    caller_p: Vec<String>,
    lts: Vec<Lifetime>,
    used_unified_lt: bool,
}

fn enclosing_lambda_within<'tu>(
    parents: &analyzer::Parents<'tu>,
    node: Cursor<'tu>,
    limit: Cursor<'tu>,
) -> Option<Cursor<'tu>> {
    let mut anc = analyzer::parent_of(parents, node);
    while let Some(a) = anc {
        if a.kind() == K::LAMBDA_EXPR {
            return Some(a);
        }
        if a.key() == limit.key() {
            break;
        }
        anc = analyzer::parent_of(parents, a);
    }
    None
}

/// Like `enclosing_lambda_within`, but matches only nodes inside a lambda's
/// `COMPOUND_STMT` body (not capture initializers, which execute eagerly in
/// the enclosing scope and are not translated into the companion lambda fn).
fn enclosing_lambda_body_within<'tu>(
    parents: &analyzer::Parents<'tu>,
    node: Cursor<'tu>,
    limit: Cursor<'tu>,
) -> Option<Cursor<'tu>> {
    let mut prev = node;
    let mut anc = analyzer::parent_of(parents, node);
    while let Some(a) = anc {
        if a.kind() == K::LAMBDA_EXPR && prev.kind() == K::COMPOUND_STMT {
            return Some(a);
        }
        if a.key() == limit.key() {
            break;
        }
        prev = a;
        anc = analyzer::parent_of(parents, a);
    }
    None
}


/// A bound value whose captures borrow the frame names `'a_ret` in its
/// `CppBound<(...)>`; a thunk that takes such a value must declare it. The
/// lifetime stays free in a storing thunk: the `'static` requirement of a
/// stored bind was imposed at the bind itself.
pub(super) fn push_bound_capture_lt(lts: &mut Vec<Lifetime>, params: &[ThunkParam]) {
    if params.iter().any(|p| p.wrapper_rust_ty.contains_lifetime(&Lifetime::RET))
        && !lts.contains(&Lifetime::RET)
    {
        lts.push(Lifetime::RET);
    }
}


impl<'a, 'tu> FunctionTranslator<'a, 'tu> {
    /// Types a binding whose address can be retained by `expr` as a
    /// `'static` borrow, so that rustc rejects it unless the source really
    /// lives that long.
    pub(super) fn escaping_thunk_param(
        ti: &TypeInfo,
        b: &LocalBinding,
        idx: usize,
        r_arg: &str,
        is_mutated: bool,
    ) -> (RustType, String, String) {
        match ti.category {
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float
            | TypeCategory::Enum => {
                let scalar = RustType::scalar(ti.rust_scalar_ty.clone());
                if is_mutated {
                    (
                        RustType::reference(Lifetime::Static, true, scalar),
                        format!("*p{idx}"),
                        format!("&mut {r_arg}"),
                    )
                } else {
                    (
                        RustType::reference(Lifetime::Static, false, scalar),
                        format!("*p{idx}"),
                        format!("&{r_arg}"),
                    )
                }
            }
            TypeCategory::Ptr => (
                RustType::cpp_ptr(Lifetime::Static, ti.nominal_ty.clone()),
                format!("p{idx}.raw()"),
                r_arg.to_string(),
            ),
            TypeCategory::ConstRef => (
                RustType::cpp_ref(Lifetime::Static, ti.nominal_ty.clone()),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_const()"),
            ),
            TypeCategory::MutRef => (
                RustType::cpp_mut(Lifetime::Static, ti.nominal_ty.clone()),
                format!("p{idx}.raw()"),
                format!("{}.reborrow()", b.rust_name),
            ),
            TypeCategory::RvalueRef | TypeCategory::Record => (
                RustType::cpp_ref(Lifetime::Static, ti.nominal_ty.clone()),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_ref()"),
            ),
            TypeCategory::ScopedRecord => (
                RustType::cpp_mut(Lifetime::Static, ti.nominal_ty.clone()),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_mut()"),
            ),
            TypeCategory::Void => (RustType::Unit, "()".to_string(), r_arg.to_string()),
        }
    }

    /// `this` of a const method handed to a call that may reenter the
    /// object. `CppRef` cannot become `CppMut`, so the reentrancy is encoded
    /// as an exclusive reborrow of the binding: it conflicts with every
    /// borrow still derived from `__oxid_this` without asserting mutation.
    pub(super) fn reentrant_const_this_param(idx: usize, this_nominal: &str) -> ThunkParam {
        ThunkParam {
            extern_rust_ty: RustType::usize_ty(),
            wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(idx), this_nominal),
            wrapper_to_raw: format!("p{idx}.raw()"),
            caller_rust_expr: "__oxid_this.borrow_exclusive()".to_string(),
        }
    }


    pub(super) fn call_ref_return_type_info(n: Cursor<'_>) -> Option<TypeInfo> {
        if n.kind() != K::CALL_EXPR {
            return None;
        }
        let r = n.referenced()?;
        if r.spelling().starts_with("operator=") {
            return None;
        }
        let rt = r.result_type();
        if rt.kind() != TK::INVALID {
            if let Ok(ti) = classify_type(rt) {
                if matches!(ti.category, TypeCategory::ConstRef | TypeCategory::MutRef)
                    && !ti.pointee_ty.is_empty()
                {
                    return Some(ti);
                }
            }
        }
        None
    }

    pub(super) fn find_lifted_subexprs(
        &self,
        root: Cursor<'tu>,
    ) -> (Vec<Cursor<'tu>>, HashSet<CursorKey>) {
        let mut lifted = Vec::new();
        let mut lifted_keys = HashSet::new();
        self.visit_lifted(root, root, &mut lifted, &mut lifted_keys);
        (lifted, lifted_keys)
    }

    pub(super) fn standalone_lambda_is_handed(&self, lam: Cursor<'tu>) -> bool {
        if !self.binds_in_progress.is_empty() {
            return false;
        }
        let report = analyzer::without_notes(|| {
            analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                lam,
                self.sig.owner,
                self.fx,
            )
        });
        report.contract_error.is_some() || report.requirement.is_some()
    }

    pub(super) fn visit_lifted(
        &self,
        root: Cursor<'tu>,
        n: Cursor<'tu>,
        lifted: &mut Vec<Cursor<'tu>>,
        lifted_keys: &mut HashSet<CursorKey>,
    ) {
        if analyzer::is_capturing_call(n) && !self.binds_in_progress.contains(&n.key()) {
            lifted_keys.extend(n.walk().into_iter().map(|c| c.key()));
            lifted.push(n);
            return;
        }
        if n.kind() == K::LAMBDA_EXPR
            && !self.binds_in_progress.contains(&n.key())
            && self.standalone_lambda_is_handed(n)
        {
            lifted_keys.extend(n.walk().into_iter().map(|c| c.key()));
            lifted.push(n);
            return;
        }
        if n.kind() == K::CXX_CONST_CAST_EXPR {
            if let Some((inner_call, _)) = self.scott_meyers_inner_call(n) {
                let (_, args) = analyzer::call_receiver_and_args(inner_call);
                for arg in args {
                    self.visit_lifted(root, arg, lifted, lifted_keys);
                }
                return;
            }
        }
        if n.key() != root.key() {
            if n.kind() == K::STMT_EXPR
                && n.ty().canonical().kind() != TK::VOID
                && self.stmt_expr_needs_block_lowering(n)
            {
                lifted_keys.extend(n.walk().into_iter().map(|c| c.key()));
                lifted.push(n);
                return;
            }
            if self.is_direct_oxidized_call(n) {
                let requires_lift = n
                    .referenced()
                    .is_some_and(|r| {
                        self.sig_by_usr
                            .get(&r.usr())
                            .is_some_and(|s| !s.locks_required.is_empty())
                            || !analyzer::callback_slots(r).is_empty()
                    });
                if requires_lift || !self.refs_stmt_expr_local(root, n) {
                    for sub in n.walk() {
                        lifted_keys.insert(sub.key());
                    }
                    lifted.push(n);
                    return;
                }
            }
            if n.kind() == K::CALL_EXPR
                && Self::call_ref_return_type_info(n).is_some()
                && !self.refs_stmt_expr_local(root, n)
                && !self.proper_subtree_has_external_call(n)
                && !self.parents.get(&n.key()).is_some_and(|p| {
                    analyzer::strip_implicit(*p).kind() == K::MEMBER_REF_EXPR
                })
                && (analyzer::mentions_rooted_field(n, self.sig.owner).is_some_and(|f| {
                    !analyzer::non_owning_ptr(f) && !analyzer::is_unique_ptr_type(f.ty())
                }) || (n.referenced().is_some_and(|callee| {
                    callee.kind() == K::CXX_METHOD
                        && !callee.is_static_method()
                        && analyzer::call_receiver_is_self(n, callee, self.sig.owner)
                }) && !analyzer::is_singleton_class(
                    self.sig.owner.map(|o| o.definition().unwrap_or(o)),
                )))
            {
                let mut sub_keys: HashSet<CursorKey> = n.walk().into_iter().map(|c| c.key()).collect();
                // C++17 [expr.ass]/1: in `E1 = E2` and `E1 @= E2` every value
                // computation and side effect of E2 is sequenced before E1, so
                // calls inside the right operand cannot overlap a reference
                // produced by the left operand.
                if let Some(rhs) = analyzer::assignment_rhs_of_lhs(&self.parents, n) {
                    sub_keys.extend(rhs.walk().into_iter().map(|c| c.key()));
                }
                if self.has_external_call_outside(root, &sub_keys) {
                    lifted_keys.extend(n.walk().into_iter().map(|c| c.key()));
                    lifted.push(n);
                    return;
                }
            }
        }
        let is_lam = n.kind() == K::LAMBDA_EXPR;
        for ch in n.children() {
            if is_lam && ch.kind() == K::COMPOUND_STMT {
                continue;
            }
            self.visit_lifted(root, ch, lifted, lifted_keys);
        }
    }

    pub(super) fn extract_direct_alias_source(&self, mut expr: Cursor<'tu>) -> Option<String> {
        loop {
            expr = analyzer::strip_implicit(expr);
            match expr.kind() {
                K::CXX_THIS_EXPR => return Some("__this__".to_string()),
                K::DECL_REF_EXPR => {
                    let r = expr.referenced()?;
                    let u = r.usr();
                    if self.env.contains_key(&u) {
                        return Some(u);
                    }
                    return None;
                }
                K::PAREN_EXPR
                | K::UNARY_OPERATOR
                | K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CXX_CONST_CAST_EXPR
                | K::CSTYLE_CAST_EXPR => {
                    let ch = expr_children(expr);
                    if ch.len() == 1 {
                        expr = ch[0];
                        continue;
                    }
                    return None;
                }
                _ => return None,
            }
        }
    }

    pub(super) fn call_duplicate_mut_sources(&self, call_node: Cursor<'tu>) -> Vec<String> {
        if call_node.kind() != K::CALL_EXPR {
            return Vec::new();
        }
        let Some(r) = call_node.referenced() else {
            return Vec::new();
        };
        let mut counts: HashMap<String, (usize, bool)> = HashMap::new();
        if r.kind() == K::CXX_METHOD && !r.is_static_method() {
            let recv_src = call_node
                .children()
                .first()
                .map(|&c| analyzer::strip_implicit(c))
                .and_then(|first| {
                    if first.kind() == K::MEMBER_REF_EXPR {
                        let mc = first.children();
                        if mc.is_empty() {
                            Some("__this__".to_string())
                        } else {
                            self.extract_direct_alias_source(mc[0])
                        }
                    } else {
                        None
                    }
                });
            if let Some(src) = recv_src {
                let entry = counts.entry(src).or_insert((0, false));
                entry.0 += 1;
                entry.1 |= !r.is_const_method();
            }
        }
        let param_decls = r.arguments();
        for (idx, arg_expr) in self.call_arguments(call_node).into_iter().enumerate() {
            let Some(src) = self.extract_direct_alias_source(arg_expr) else {
                continue;
            };
            let param_ty = param_decls
                .get(idx)
                .map(|p| p.ty())
                .unwrap_or_else(|| arg_expr.ty());
            let Ok(pti) = classify_type(param_ty) else {
                continue;
            };
            if matches!(
                pti.category,
                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
            ) {
                let entry = counts.entry(src).or_insert((0, false));
                entry.0 += 1;
                entry.1 |= pti.category == TypeCategory::MutRef;
            }
        }
        let mut dups: Vec<String> = counts
            .into_iter()
            .filter_map(|(src, (cnt, has_mut))| (cnt >= 2 && has_mut).then_some(src))
            .collect();
        dups.sort();
        dups
    }

    /// Bind calls in `expr` whose bound value is consumed within its full
    /// expression under a bounded hand-off (`HandOffReport`), with the binds
    /// nested in them: their pointer arguments borrow the frame for the
    /// capture lifetime instead of escaping it.
    pub(super) fn bounded_bind_keys(&self, expr: Cursor<'tu>) -> Vec<CursorKey> {
        let mut keys = Vec::new();
        let mut covered: HashSet<CursorKey> = HashSet::new();
        for n in expr.walk() {
            if !analyzer::is_capturing_call(n) || covered.contains(&n.key()) {
                continue;
            }
            let nested: Vec<CursorKey> = n
                .walk()
                .into_iter()
                .filter(|m| analyzer::is_capturing_call(*m))
                .map(|m| m.key())
                .collect();
            covered.extend(nested.iter().copied());
            if analyzer::is_args_to_target_call(n) {
                continue;
            }
            let report = analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                n,
                self.sig.owner,
                self.fx,
            );
            if report.retention_is_bounded() {
                keys.extend(nested);
            }
        }
        keys
    }

    pub(super) fn build_thunk_components(&mut self, expr: Cursor<'tu>) -> Result<Vec<ThunkParam>, String> {
        // Inside a bind's own thunk the enclosing call has set the keys.
        let keys = if self.binds_in_progress.is_empty() {
            self.bounded_bind_keys(expr)
        } else {
            Vec::new()
        };
        let added: Vec<CursorKey> = keys
            .into_iter()
            .filter(|k| self.bounded_bind_calls.insert(*k))
            .collect();
        let result = self.build_thunk_components_inner(expr);
        for k in &added {
            self.bounded_bind_calls.remove(k);
        }
        result
    }

    pub(super) fn tracked_member_base_usr(&self, member_ref: Cursor<'tu>) -> Option<String> {
        let mut cur = *member_ref.children().first()?;
        for _ in 0..8 {
            cur = analyzer::strip_implicit(cur);
            match cur.kind() {
                K::DECL_REF_EXPR => {
                    let u = cur.referenced()?.usr();
                    return self.env.contains_key(&u).then_some(u);
                }
                K::PAREN_EXPR => {
                    cur = *expr_children(cur).first()?;
                }
                K::UNARY_OPERATOR
                    if matches!(cur.unary_operator_spelling().as_str(), "*" | "&") =>
                {
                    cur = *expr_children(cur).first()?;
                }
                K::CALL_EXPR => {
                    let callee = cur.referenced()?;
                    if !matches!(callee.spelling().as_str(), "operator->" | "operator*" | "get") {
                        return None;
                    }
                    let recv = analyzer::call_parts(cur).receiver?;
                    let rt = analyzer::strip_ref(recv.ty());
                    if !analyzer::is_pointer_like(rt)
                        && !analyzer::type_has_attr(rt, "rust::box")
                        && !analyzer::type_has_attr(rt, "rust::rc")
                        && !analyzer::type_has_attr(rt, "rust::weak")
                    {
                        return None;
                    }
                    cur = recv;
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn check_other_guarded_field(
        &mut self,
        expr: Cursor<'tu>,
        n: Cursor<'tu>,
    ) -> Result<(), String> {
        let Some(f) = n.referenced().filter(|r| r.kind() == K::FIELD_DECL) else {
            return Ok(());
        };
        let Some(lock) = analyzer::guarded_by_lock(f) else {
            return Ok(());
        };
        let enclosing_lam = enclosing_lambda_body_within(&self.parents, n, expr);
        if enclosing_lam.is_some_and(|lam| self.translated_lambdas.contains(&lam.key())) {
            return Ok(());
        }
        let fname = f.spelling();
        if enclosing_lam.is_some_and(|lam| !self.lambda_runs_synchronously_on_caller(lam)) {
            return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
        }
        let Some(base_usr) = self.tracked_member_base_usr(n) else {
            return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
        };
        let lock_key = format!("{base_usr}::{lock}");
        if self.is_lock_untracked(&lock) || self.is_lock_untracked(&lock_key) {
            return Err(format!("thread_safety:lock_state_not_tracked:{fname}"));
        }
        let Some(guard) = self.active_lock_guard(&lock_key).map(str::to_string) else {
            return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
        };
        analyzer::note_assumption(format!("lock_held:{lock}"));
        if !self.lock_guards_for_result.contains(&guard) {
            self.lock_guards_for_result.push(guard);
        }
        Ok(())
    }

    fn lock_field_from_member_ref(&self, cur: Cursor<'tu>) -> Option<String> {
        if cur.kind() != K::MEMBER_REF_EXPR {
            return None;
        }
        if let Some(f) = analyzer::own_field_ref(cur, self.sig.owner)
            .or_else(|| {
                cur.referenced()
                    .filter(|r| r.kind() == K::FIELD_DECL && cur.children().is_empty())
            })
            .filter(|f| analyzer::type_has_attr(f.ty(), "rust::lock"))
        {
            return Some(f.spelling());
        }
        let f = cur.referenced().filter(|r| {
            r.kind() == K::FIELD_DECL && analyzer::type_has_attr(r.ty(), "rust::lock")
        })?;
        let base_usr = self.tracked_member_base_usr(cur)?;
        Some(format!("{base_usr}::{}", f.spelling()))
    }

    fn lock_field_member_ref_named_by(&self, expr: Cursor<'tu>) -> Option<(String, Cursor<'tu>)> {
        let mut cur = if expr.kind() == K::VAR_DECL {
            let inits = expr_children(expr);
            if inits.len() != 1 {
                return None;
            }
            inits[0]
        } else {
            expr
        };
        for _ in 0..8 {
            cur = analyzer::strip_implicit(cur);
            match cur.kind() {
                K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR => {
                    let is_guard_ctor = cur.referenced().is_some_and(|r| {
                        r.kind() == K::CONSTRUCTOR
                            && analyzer::owning_class(r).is_some_and(|cls| {
                                analyzer::decl_has_attr(Some(cls), "rust::lock_guard")
                                    || analyzer::decl_has_attr(Some(cls), "rust::lock_release")
                            })
                    });
                    if !is_guard_ctor {
                        return None;
                    }
                    let args = analyzer::call_args(cur);
                    cur = *args.first()?;
                }
                K::INIT_LIST_EXPR => {
                    if !(analyzer::type_has_attr(cur.ty(), "rust::lock_guard")
                        || analyzer::type_has_attr(cur.ty(), "rust::lock_release"))
                    {
                        return None;
                    }
                    let elems = expr_children(cur);
                    cur = *elems.first()?;
                }
                K::UNARY_OPERATOR
                    if matches!(cur.unary_operator_spelling().as_str(), "&" | "*") =>
                {
                    let ch = expr_children(cur);
                    if ch.len() != 1 {
                        return None;
                    }
                    cur = ch[0];
                }
                K::CXX_STATIC_CAST_EXPR | K::CXX_CONST_CAST_EXPR | K::CSTYLE_CAST_EXPR => {
                    let ch = expr_children(cur);
                    if ch.len() != 1 {
                        return None;
                    }
                    cur = ch[0];
                }
                K::MEMBER_REF_EXPR => {
                    return self.lock_field_from_member_ref(cur).map(|k| (k, cur));
                }
                _ => return None,
            }
        }
        None
    }

    /// The `rust::lock` field unconditionally passed as the first argument of a
    /// guard/release constructor (or its `VAR_DECL` initializer). Does not
    /// descend into ternary/comma expressions or later constructor arguments
    /// (such as `absl::Condition`).
    pub(super) fn lock_field_named_by(&self, expr: Cursor<'tu>) -> Option<String> {
        self.lock_field_member_ref_named_by(expr).map(|(k, _)| k)
    }

    /// Whether the object owning the `rust::lock` field locked by `expr`
    /// cannot be reset, moved, or reassigned during the guard's lifetime.
    pub(super) fn lock_guard_base_is_stable(&self, expr: Cursor<'tu>) -> bool {
        let Some((lock, mref)) = self.lock_field_member_ref_named_by(expr) else {
            return false;
        };
        if !lock.contains("::") {
            return true;
        }
        analyzer::member_base_is_stable(self.fn_cursor, mref)
    }

    /// Every `rust::lock` field referenced anywhere inside `expr`, used to fail
    /// closed (`lock_untracked`) when a `rust::lock_release` local names a lock
    /// conditionally.
    pub(super) fn lock_fields_referenced_by(&self, expr: Cursor<'tu>) -> Vec<String> {
        let mut out = Vec::new();
        for n in expr.walk() {
            if let Some(lock) = self.lock_field_from_member_ref(n) {
                if !out.contains(&lock) {
                    out.push(lock);
                }
            }
        }
        out
    }

    /// `call` yields access that lasts only to the end of the full
    /// expression: a member of a `rust::guard` object that is a prvalue
    /// (`box_.BorrowMut().get()`, the guard's `operator->` inside
    /// `box_->Read()`), or any member of a `rust::weak` value (`weak.get()`,
    /// `weak->`, `*weak`: the pointee is resolved for this use and nothing
    /// pins it afterwards; a raw pointer copied out has lost the check).
    pub(super) fn is_guard_temporary_call(call: Cursor<'tu>) -> bool {
        let Some(r) = call.referenced() else {
            return false;
        };
        if r.kind() != K::CXX_METHOD {
            return false;
        }
        if analyzer::is_weak_resolution(call) {
            return true;
        }
        if !analyzer::decl_has_attr(analyzer::owning_class(r), "rust::guard") {
            return false;
        }
        let obj = expr_children(call).into_iter().find_map(|c| {
            let c = analyzer::strip_implicit(c);
            if c.kind() == K::MEMBER_REF_EXPR {
                expr_children(c).first().copied().map(analyzer::strip_implicit)
            } else if analyzer::is_guard_type(c.ty()) {
                Some(c)
            } else {
                None
            }
        });
        obj.is_some_and(|o| {
            analyzer::is_guard_type(o.ty())
                && matches!(
                    o.kind(),
                    K::CALL_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR
                )
        })
    }

    /// A weak pointer resolved in one operand of a call while another
    /// operand of the same call runs code outside the TU: the postfix
    /// expression is sequenced before the arguments and the arguments are
    /// unsequenced among themselves, so the pointee may be destroyed
    /// between its resolution and its use. The shadow model lifts the whole
    /// expression into one thunk and cannot show the order, so the shape is
    /// refused outright.
    pub(super) fn weak_resolution_across_call(&self, expr: Cursor<'tu>) -> Option<String> {
        let resolves = |c: Cursor<'tu>| {
            walk_without_lambda_bodies(c)
                .into_iter()
                .any(|m| m.kind() == K::CALL_EXPR && analyzer::is_weak_resolution(m))
        };
        // A constructor that cannot re-enter the TU: an implicit one of a
        // record with inert special members (the copy of a closure of plain
        // captures), or a library one (`std::function` from such a
        // closure), with every argument inert to copy or move.
        let ctor_cannot_reenter = |m: Cursor<'tu>| {
            let Some(r) = m.referenced().filter(|r| r.kind() == K::CONSTRUCTOR) else {
                return false;
            };
            let library_or_implicit = r.is_in_system_header()
                || crate::abseil::is_trusted_library_decl(r)
                || (r.is_defaulted_method() && analyzer::special_members_are_inert(m.ty(), 0));
            library_or_implicit && analyzer::call_args(m).into_iter().all(analyzer::posted_arg_is_inert)
        };
        let runs_code = |c: Cursor<'tu>| {
            walk_without_lambda_bodies(c).into_iter().any(|m| {
                m.kind() == K::CALL_EXPR
                    && !ctor_cannot_reenter(m)
                    && analyzer::classify_call(m, self.sig.owner, self.fx).is_some()
            })
        };
        for n in walk_without_lambda_bodies(expr) {
            if n.kind() != K::CALL_EXPR {
                continue;
            }
            let (receiver, args) = analyzer::call_receiver_and_args(n);
            let parts: Vec<Cursor<'tu>> = receiver.into_iter().chain(args).collect();
            for (i, p) in parts.iter().enumerate() {
                if !resolves(*p) {
                    continue;
                }
                if parts.iter().enumerate().any(|(j, q)| j != i && runs_code(*q)) {
                    let callee = n.referenced().map(analyzer::qualified_name).unwrap_or_default();
                    return Some(callee);
                }
            }
        }
        None
    }

    /// Whether `expr` performs only non-mutating, non-invalidating reads (field
    /// projections, dereferences, const container accessors, or sequence
    /// container accessors whose C++ overloads are non-const only because they
    /// return `T&`). Mutating container methods (`emplace_back`, `push_back`,
    /// `map::operator[]`, user non-const methods, assignments, external calls)
    /// return `false` so `in_local_ref_init` cannot downgrade them to `CppRef`.
    pub(super) fn expr_is_pure_read_projection(expr: Cursor<'tu>, lifted_keys: &HashSet<CursorKey>) -> bool {
        let mut stack = vec![expr];
        while let Some(n) = stack.pop() {
            if n.key() != expr.key() && lifted_keys.contains(&n.key()) {
                continue;
            }
            match n.kind() {
                K::LAMBDA_EXPR => return false,
                K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR => {
                    let has_mut_ref_or_ptr_field = |ct: Type<'tu>| {
                        ct.fields().into_iter().any(|f| {
                            let fc = f.ty().canonical();
                            matches!(
                                fc.kind(),
                                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER
                            ) && !analyzer::is_const_type(fc.pointee())
                        })
                    };
                    let ct = n.ty().canonical();
                    if has_mut_ref_or_ptr_field(ct)
                        || ct
                            .base_classes()
                            .into_iter()
                            .any(|b| has_mut_ref_or_ptr_field(b.ty().canonical()))
                    {
                        return false;
                    }
                }
                K::CXX_DELETE_EXPR => return false,
                K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
                    let op = n.binary_operator_spelling();
                    if matches!(
                        op.as_str(),
                        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=" | "^=" | "<<=" | ">>="
                    ) {
                        return false;
                    }
                }
                K::UNARY_OPERATOR => {
                    let op = n.unary_operator_spelling();
                    if matches!(op.as_str(), "++" | "--") {
                        return false;
                    }
                }
                K::CALL_EXPR => {
                    let Some(callee) = n.referenced() else {
                        return false;
                    };
                    if !Self::is_pure_read_projection_callee(callee) {
                        return false;
                    }
                }
                _ => {}
            }
            for ch in n.children() {
                stack.push(ch);
            }
        }
        true
    }

    pub(super) fn is_pure_read_projection_callee(callee: Cursor<'tu>) -> bool {
        let cls = analyzer::owning_class(callee);
        let name = callee.spelling();
        if matches!(name.as_str(), "Run" | "Notify")
            || (name == "operator()"
                && !(analyzer::is_readonly_std_ranges_cpo(callee, cls)
                    && !analyzer::system_callee_runs_foreign_code(callee, cls)))
            || analyzer::decl_has_attr(cls, "rust::fn_mut")
            || analyzer::decl_has_attr(cls, "rust::snapshot_iter")
            || analyzer::decl_has_attr(cls, "rust::reentrant")
            || analyzer::decl_has_attr(Some(callee), "rust::reentrant")
        {
            return false;
        }
        if callee.kind() == K::CONSTRUCTOR {
            if analyzer::decl_has_attr(cls, "rust::weak") {
                return true;
            }
            if analyzer::decl_has_attr(cls, "gsl::Pointer")
                || analyzer::decl_has_attr(cls, "rust::raw_ptr")
            {
                return cls.is_some_and(|c| analyzer::view_type_is_const_only(c.ty()));
            }
            return false;
        }
        if matches!(callee.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION)
            && !callee.is_static_method()
        {
            let trusted_container = callee.is_in_system_header()
                || crate::abseil::is_trusted_library_decl(callee)
                || cls.is_some_and(|c| {
                    c.is_in_system_header() || crate::abseil::is_trusted_library_decl(c)
                })
                || analyzer::decl_has_attr(cls, "rust::container")
                || analyzer::decl_has_attr(cls, "rust::box")
                || analyzer::decl_has_attr(cls, "rust::rc")
                || analyzer::decl_has_attr(cls, "gsl::Pointer")
                || analyzer::decl_has_attr(cls, "rust::raw_ptr")
                || analyzer::decl_has_attr(cls, "rust::weak")
                || analyzer::decl_has_attr(cls, "rust::guard")
                || cls.is_some_and(|c| {
                    crate::chrome::is_projection_accessor(&analyzer::qualified_name(c), &name)
                });
            if callee.is_const_method() {
                return trusted_container;
            }
            if !trusted_container {
                return false;
            }
            if matches!(
                name.as_str(),
                "at" | "front" | "back" | "data" | "get" | "c_str" | "begin" | "end"
                    | "rbegin" | "rend" | "cbegin" | "cend" | "find" | "lower_bound"
                    | "upper_bound" | "equal_range" | "value" | "operator*" | "operator->"
            ) {
                return true;
            }
            if name == "operator[]" {
                let is_map = cls.is_some_and(|c| {
                    let cn = c.spelling();
                    cn.ends_with("map") || cn.ends_with("Map") || cn.contains("_map_")
                });
                return !is_map;
            }
            return false;
        }
        if callee.is_in_system_header() {
            let qn = analyzer::qualified_name(callee);
            if qn.starts_with("std::")
                && matches!(
                    name.as_str(),
                    "get" | "data" | "begin" | "end" | "cbegin" | "cend" | "addressof" | "as_const"
                )
            {
                return true;
            }
        }
        false
    }

    pub(super) fn build_thunk_components_inner(&mut self, expr: Cursor<'tu>) -> Result<Vec<ThunkParam>, String> {
        self.ensure_lambdas_translated(expr)?;
        if let Some(callee) = self.weak_resolution_across_call(expr) {
            return Err(format!("reentrancy:weak_resolution_across_call:{callee}"));
        }
        let (lifted_nodes, lifted_keys) = self.find_lifted_subexprs(expr);
        for c in walk_without_lambda_bodies(expr) {
            if !lifted_keys.contains(&c.key())
                && c.kind() == K::STMT_EXPR
                && self.stmt_expr_needs_block_lowering(c)
            {
                return Err("Control-flow statement expression inside opaque thunk".to_string());
            }
        }
        let escaping = {
            let env = &self.env;
            analyzer::escaping_sources(
                self.fn_cursor,
                expr,
                self.sig.owner,
                &self.parents,
                self.fx,
                self.bounded_bind_calls,
                &|u| env.contains_key(u),
            )
        };

        let mut state = ThunkAnalysis {
            escaping,
            used_bindings: Vec::new(),
            seen_usrs: HashSet::new(),
            mutated_binding_usrs: HashSet::new(),
            borrowed_scalar_usrs: HashSet::new(),
            duplicate_call_sources: HashSet::new(),
            needs_this: false,
            has_external_call: false,
            has_self_mut_call: false,
            has_scott_meyers_mut: false,
            has_manual_dealloc: false,
            accessed_fields: BTreeMap::new(),
            accessed_ptr_fields: HashSet::new(),
            scalar_fields: HashSet::new(),
            has_lifted_field_ref: false,
            lock_held_fields: HashSet::new(),
            result_checks: Vec::new(),
        };

        self.collect_lifted_subexpr_bindings(&lifted_nodes, &mut state)?;
        self.walk_thunk_effects(expr, &lifted_keys, &mut state)?;
        let (had_aliased_local_ref, prev_aliased_usrs) =
            self.update_local_ref_alias_tracking(expr, &mut state);
        let hazards =
            self.compute_this_thunk_hazards(expr, &lifted_keys, had_aliased_local_ref, &state);
        if state.has_manual_dealloc && !(self.sig.has_this && hazards.has_delete_this) {
            state
                .result_checks
                .push("require_owned_dealloc::<()>(CppMut::<()>::null());".to_string());
        }

        if self.sig.has_this
            && (state.needs_this
                || hazards.ext_call_mutates_this
                || hazards.has_delete_this
                || hazards.has_escape
                || hazards.has_call_on_reassigned_field
                || hazards.has_unverified_rawptr)
        {
            if let Some(this_b) = self.env.get("__this__") {
                // Lifted sub-expressions returning owned values evaluate before
                // the exclusive `this` borrow so their temporary borrows end first.
                let pos = state
                    .used_bindings
                    .iter()
                    .position(|(b, _)| {
                        !(b.usr.starts_with("__lifted_sub_")
                            && !matches!(
                                b.type_info.category,
                                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                            ))
                    })
                    .unwrap_or(state.used_bindings.len());
                state
                    .used_bindings
                    .insert(pos, (this_b.clone(), "__oxid_this".to_string()));
            }
        }

        let mut thunk_params = Vec::new();
        let used_bindings = std::mem::take(&mut state.used_bindings);
        for (b, r_arg) in used_bindings {
            if b.is_this {
                self.push_this_thunk_params(&state, &hazards, &mut thunk_params);
            } else {
                self.push_binding_thunk_params(
                    expr,
                    b,
                    r_arg,
                    &state,
                    &prev_aliased_usrs,
                    hazards.is_pure_read_projection,
                    &mut thunk_params,
                );
            }
        }

        self.thunk_result_checks = state.result_checks;
        Ok(thunk_params)
    }

    fn collect_lifted_subexpr_bindings(
        &mut self,
        lifted_nodes: &[Cursor<'tu>],
        state: &mut ThunkAnalysis,
    ) -> Result<(), String> {
        for (idx, &sub_node) in lifted_nodes.iter().enumerate() {
            let mut sub_mutated = analyzer::member_or_deref_mutates(sub_node, &self.parents);
            if let Some(up) = analyzer::strip_up(&self.parents, sub_node) {
                if up.kind() == K::MEMBER_REF_EXPR {
                    if let Some(m) = up.referenced() {
                        if self.sig_by_usr.get(&m.usr()).is_some_and(|msig| msig.this_is_mut) {
                            sub_mutated = true;
                        }
                    }
                }
            }
            let (sub_ti, sub_rust) =
                if analyzer::is_capturing_call(sub_node) || sub_node.kind() == K::LAMBDA_EXPR {
                    self.translate_lifted_capturing_subexpr(sub_node)?
                } else if self.is_direct_oxidized_call(sub_node) {
                    let mut ti = classify_type(sub_node.ty())?;
                    if let Some(r) = sub_node.referenced() {
                        if let Some(tsig) = self.sig_by_usr.get(&r.usr()) {
                            ti = tsig.ret_info.clone();
                        }
                    }
                    self.register_type(&ti);
                    let rust_expr = self.translate_expr(sub_node)?.to_string();
                    (ti, rust_expr)
                } else if let Some(mut ti) = Self::call_ref_return_type_info(sub_node) {
                    // A reference read through a guard temporary is consumed
                    // within this full expression, where the guard is alive;
                    // the cell behind it cannot be reset by the consumer.
                    let through_guard = sub_node
                        .walk()
                        .into_iter()
                        .any(|n| n.kind() == K::CALL_EXPR && Self::is_guard_temporary_call(n));
                    state.has_lifted_field_ref |= !through_guard;
                    if !(sub_mutated && ti.category == TypeCategory::MutRef) {
                        ti.category = TypeCategory::ConstRef;
                    }
                    self.register_type(&ti);
                    let next_ctx = self
                        .eval_ctx
                        .with_local_ref_init(true)
                        .with_lifted_sub(true)
                        .with_guard_local_init(self.eval_ctx.guard_local_init || through_guard);
                    let rust_expr = self
                        .with_eval_ctx(next_ctx, |this| this.emit_value_thunk(sub_node, &ti))?
                        .to_string();
                    (ti, rust_expr)
                } else {
                    let mut ti = classify_type(sub_node.ty())?;
                    if ti.category == TypeCategory::Record
                        && ti.bound_captures.is_none()
                        && (ti.is_borrowed_view
                            || !analyzer::is_provably_self_contained_record(sub_node.ty()))
                    {
                        ti.category = TypeCategory::ScopedRecord;
                    }
                    self.register_type(&ti);
                    let rust_expr = self.translate_expr(sub_node)?.to_string();
                    (ti, rust_expr)
                };
            let sub_usr = format!("__lifted_sub_{idx}");
            if sub_mutated {
                state.mutated_binding_usrs.insert(sub_usr.clone());
            }
            state.used_bindings.push((
                LocalBinding {
                    rust_name: sub_rust.clone(),
                    type_info: sub_ti,
                    is_this: false,
                    usr: sub_usr,
                },
                sub_rust,
            ));
        }
        Ok(())
    }

    fn translate_lifted_capturing_subexpr(
        &mut self,
        sub_node: Cursor<'tu>,
    ) -> Result<(TypeInfo, String), String> {
        let is_standalone_lambda = sub_node.kind() == K::LAMBDA_EXPR;
        let mut ti = classify_type(sub_node.ty())?;
        ti.category = TypeCategory::Record;
        ti.bound_captures = Some(if is_standalone_lambda {
            self.lambda_capture_tuple(sub_node)
        } else {
            self.bind_capture_tuple(sub_node)?
        });
        self.register_type(&ti);
        // Only the outermost bind meets the boundary; a nested one
        // contributes its captures to the enclosing tuple. A posting
        // call's captures always cross to the target sequence.
        let was_outermost = self.binds_in_progress.is_empty();
        let posts = !is_standalone_lambda && analyzer::is_args_to_target_call(sub_node);
        if posts {
            analyzer::note_assumption("contract:rust::args_to_target");
        }
        let report = (was_outermost && !posts).then(|| {
            analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                sub_node,
                self.sig.owner,
                self.fx,
            )
        });
        if let Some(e) = report.as_ref().and_then(|r| r.contract_error.clone()) {
            return Err(format!("contract_error:{e}"));
        }
        let (requirement, consumers) = if posts {
            let h = analyzer::HandOff::Escapes("args_to_target".to_string());
            (Some(Requirement::of(&h)), vec![(h, None)])
        } else {
            match report {
                Some(r) => {
                    for dep in &r.deps {
                        analyzer::note_record(dep.record("bind"));
                    }
                    (r.requirement, r.consumers)
                }
                None => (None, Vec::new()),
            }
        };
        self.binds_in_progress.insert(sub_node.key());
        let rust_expr_res = self.emit_value_thunk(sub_node, &ti);
        self.binds_in_progress.remove(&sub_node.key());
        let mut rust_expr = rust_expr_res?.to_string();
        for (h, site) in &consumers {
            let consumer = h.consumer();
            // A storage or operator consumer (`param x`, `field y`,
            // `assignment`, `return`, `<unresolved call>`) names no
            // callee.
            if !posts
                && !matches!(consumer, "return" | "assignment" | "member_initializer")
                && consumer.chars().all(|c| c.is_alphanumeric() || matches!(c, ':' | '_' | '~'))
            {
                analyzer::note_assumption(format!("hand_off:{}({consumer})", h.kind()));
                analyzer::note_record(analyzer::requirement_record(
                    "hand_off",
                    consumer,
                    site.as_ref().map_or("", |s| s.callee_usr.as_str()),
                    site.as_ref().map(|s| s.param_index),
                    &Requirement::of(h),
                    if matches!(h, analyzer::HandOff::Declared { .. }) { "declaration" } else { "default" },
                    "checked",
                ));
            }
        }
        // A bind handed to a TU-local callee with a contract type is
        // also checked against that callee's `CanCall` impl, which
        // composes what its own callees need. The capture type is
        // taken from the value, not spelled, so its lifetimes are
        // the real ones.
        for (_, site) in &consumers {
            let Some(site) = site else { continue };
            let Some(c) = self.contracts.get(&site.callee_usr) else { continue };
            if c.in_cycle {
                analyzer::note_assumption(format!("unresolved:callback_contract_cycle({})", c.qname));
                continue;
            }
            let Some(j) = c.slots.iter().position(|s| *s == site.param_index) else { continue };
            let env: Vec<String> =
                (0..c.slots.len()).map(|m| if m == j { "E".to_string() } else { "()".to_string() }).collect();
            analyzer::note_assumption(format!("check:callback_contract({})", c.qname));
            let ffi = format!("super::{}_ffi", self.module_name);
            rust_expr = format!(
                "{{ let __cb = {rust_expr}; {{ fn __need<F: {ffi}::CanCall<({},)>, E>(_: &E) {{}} __need::<{ffi}::{}, _>(&__cb); }} __cb }}",
                env.join(", "),
                c.type_name
            );
        }
        if let Some(r) = requirement {
            analyzer::note_assumption(format!("check:callback_bound({})", r.describe()));
            // The capture tuple the check runs on, for reading a
            // rejection without the generated module.
            analyzer::note_record(format!(
                "{{\"subject\": \"bind\", \"shadow\": \"{}\", \"bound\": \"{}\"}}",
                ti.rust_type_elided().replace('"', "'"),
                r.describe()
            ));
            if r.bounds.static_
                && analyzer::direct_consumer_param_has_attr(
                    &self.parents,
                    sub_node,
                    "rust::result_to_origin",
                )
            {
                if let Some(shadow) = self.result_shadow_type(sub_node) {
                    analyzer::note_assumption("check:result_send");
                    rust_expr = format!(
                        "{{ require_send_value::<{shadow}>(); {rust_expr} }}"
                    );
                }
            }
            if r.origin_reply {
                analyzer::note_assumption("contract:rust::reply_on_origin");
            }
            for receiver_usr in &r.receivers {
                let scope = self
                    .env
                    .get(receiver_usr)
                    .map(|b| b.rust_name.clone())
                    .ok_or_else(|| {
                        format!("join_on_drop receiver {receiver_usr} is not a translated local")
                    })?;
                analyzer::note_assumption("contract:rust::join_on_drop");
                rust_expr = format!("require_send_scoped(&mut {scope}, {rust_expr})");
            }
            // A return under the function's own `rust::returns`
            // declaration is checked by a function of its own name,
            // so that the rejection names the contract it refutes.
            let returned_declared = consumers
                .iter()
                .any(|(h, _)| matches!(h, analyzer::HandOff::Declared { consumer, .. } if consumer == "return"));
            let check = if returned_declared && r.declared {
                r.check_fn().replacen("require_declared_", "require_returns_", 1)
            } else {
                r.check_fn().to_string()
            };
            rust_expr = format!("{check}({rust_expr})");
        }
        Ok((ti, rust_expr))
    }

    fn walk_thunk_effects(
        &mut self,
        expr: Cursor<'tu>,
        lifted_keys: &HashSet<CursorKey>,
        state: &mut ThunkAnalysis,
    ) -> Result<(), String> {
        for n in expr.walk() {
            let access = match n.kind() {
                K::CALL_EXPR => analyzer::shared_owner_mutable_access(n),
                K::MEMBER_REF_EXPR => analyzer::shared_owner_field_write(n, &self.parents),
                _ => None,
            };
            if let Some(access) = access {
                let under_lock =
                    self.lock_guards.iter().any(|(l, _)| self.active_lock_guard(l).is_some());
                analyzer::note_assumption(format!(
                    "shared_owner_exclusive_access:{access}{}",
                    if under_lock { ":under_lock" } else { "" }
                ));
            }
        }
        for n in expr.walk() {
            if lifted_keys.contains(&n.key()) {
                continue;
            }
            if n.kind() == K::CALL_EXPR {
                if Self::is_guard_temporary_call(n) {
                    self.saw_guard_temporary = true;
                }
                if let Some((kind, _)) = analyzer::classify_call(n, self.sig.owner, self.fx) {
                    if !analyzer::lambda_call_op_touches_only_mut_ref_captures(n, self.fx) {
                        state.has_external_call = true;
                    }
                    if kind == "self_mut" {
                        state.has_self_mut_call = true;
                    }
                }
                for dup_src in self.call_duplicate_mut_sources(n) {
                    state.duplicate_call_sources.insert(dup_src.clone());
                    if dup_src == "__this__" {
                        state.has_self_mut_call = true;
                        state.needs_this = true;
                    } else {
                        state.mutated_binding_usrs.insert(dup_src);
                    }
                }
                // A callable handed to a `rust::result_to_origin` parameter
                // that is not a bind (a member function pointer to
                // `AsyncCall`): its result crosses to the origin sequence.
                for (arg, param) in analyzer::call_arg_param_pairs(n) {
                    if !analyzer::decl_has_attr(Some(param), "rust::result_to_origin")
                        || analyzer::is_capturing_call(analyzer::strip_implicit(arg))
                    {
                        continue;
                    }
                    analyzer::note_assumption("contract:rust::result_to_origin");
                    if let Some(shadow) = self.result_shadow_type(arg) {
                        analyzer::note_assumption("check:result_send");
                        state
                            .result_checks
                            .push(format!("require_send_value::<{shadow}>();"));
                    }
                }
            }
            if n.kind() == K::STMT_EXPR {
                self.check_thunk_stmt_expr_temps(n);
            }
            if n.kind() == K::LAMBDA_EXPR {
                // Libclang emits by-value init-capture expressions as children
                // of `LAMBDA_EXPR` (checked directly by the normal AST walk
                // via `enclosing_lambda_body_within`), but drops the top-level
                // target lvalue for by-reference init-captures (`[&x = v_]`).
                let lam_off = n.extent().start_offset;
                let lookup_scoped_local = |id: &str| -> Option<Cursor<'tu>> {
                    let best_var = self
                        .fn_cursor
                        .walk()
                        .into_iter()
                        .filter(|d| {
                            d.kind() == K::VAR_DECL
                                && d.storage_class() != StorageClass::STATIC
                                && d.spelling() == id
                                && self.env.contains_key(&d.usr())
                                && d.extent().start_offset < lam_off
                                && analyzer::parent_of(&self.parents, *d)
                                    .and_then(|p| analyzer::parent_of(&self.parents, p))
                                    .is_none_or(|sc| {
                                        analyzer::is_ancestor_of(&self.parents, sc, n)
                                    })
                        })
                        .max_by_key(|d| d.extent().start_offset);
                    best_var.or_else(|| {
                        self.sig
                            .param_infos
                            .iter()
                            .find(|(p, _)| p.spelling() == id)
                            .map(|(p, _)| *p)
                    })
                };
                let body_init_types: HashMap<String, Type<'tu>> = n
                    .walk()
                    .into_iter()
                    .filter(|c| c.kind() == K::DECL_REF_EXPR)
                    .filter_map(|c| c.referenced())
                    .filter(|d| d.kind() == K::VAR_DECL && !self.env.contains_key(&d.usr()))
                    .map(|d| (d.spelling(), d.ty()))
                    .collect();
                let cap_fields = n.ty().fields();
                let has_ref_field = cap_fields.iter().any(|f| {
                    matches!(
                        f.ty().canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    )
                });
                if has_ref_field {
                    let context_has_locks = self
                        .sig
                        .owner
                        .is_some_and(|o| analyzer::type_contains_lock_field(o.ty()))
                        || self
                            .sig
                            .param_infos
                            .iter()
                            .any(|(p, _)| analyzer::type_contains_lock_field(p.ty()))
                        || n.children().into_iter().any(|c| {
                            c.kind() != K::COMPOUND_STMT
                                && analyzer::type_contains_lock_field(c.ty())
                        });
                    match analyzer::lambda_introducer(n) {
                        None => {
                            if analyzer::lambda_has_capture_children(n) && context_has_locks {
                                return Err(
                                    "thread_safety:guarded_field_without_lock:lambda_ref_init_capture"
                                        .to_string(),
                                );
                            }
                        }
                        Some(entries) => {
                            let var_refs = analyzer::lambda_var_ref_names(n);
                            let has_default =
                                entries.iter().any(|e| matches!(e, IntroducerEntry::Default));
                            let mut explicit_idx = 0usize;
                            for entry in &entries {
                                match entry {
                                    IntroducerEntry::Default => continue,
                                    IntroducerEntry::This => {
                                        explicit_idx += 1;
                                        continue;
                                    }
                                    IntroducerEntry::Named { by_ref, name, init_tokens } => {
                                        let field_idx = explicit_idx;
                                        explicit_idx += 1;
                                        let is_macro_like = !var_refs.contains(name)
                                            && !body_init_types.contains_key(name)
                                            && !(*by_ref
                                                && init_tokens.first().map(String::as_str)
                                                    == Some("="));
                                        if is_macro_like {
                                            if context_has_locks {
                                                return Err(
                                                    "thread_safety:guarded_field_without_lock:lambda_ref_init_capture"
                                                        .to_string(),
                                                );
                                            }
                                            continue;
                                        }
                                        if !*by_ref || init_tokens.is_empty() {
                                            continue;
                                        }
                                        let toks: Vec<&str> =
                                            init_tokens.iter().map(String::as_str).collect();
                                        let target = match toks.as_slice() {
                                            ["=", id] | ["(", id, ")"] | ["{", id, "}"] => {
                                                Some((false, *id))
                                            }
                                            ["=", "this", "->", id]
                                            | ["(", "this", "->", id, ")"]
                                            | ["{", "this", "->", id, "}"] => Some((true, *id)),
                                            _ => None,
                                        };
                                        let Some((explicit_this, id)) = target else {
                                            if context_has_locks {
                                                return Err(
                                                    "thread_safety:guarded_field_without_lock:lambda_ref_init_capture"
                                                        .to_string(),
                                                );
                                            }
                                            continue;
                                        };
                                        if !explicit_this && lookup_scoped_local(id).is_some() {
                                            continue;
                                        }
                                        if let Some(f) = self
                                            .sig
                                            .owner
                                            .and_then(|o| analyzer::find_owner_field(o, id))
                                        {
                                            let fname = f.spelling();
                                            let cap_field_ty = body_init_types
                                                .get(name)
                                                .copied()
                                                .or_else(|| {
                                                    cap_fields
                                                        .iter()
                                                        .find(|cf| cf.spelling() == *name)
                                                        .map(|cf| cf.ty())
                                                })
                                                .or_else(|| {
                                                    (!has_default)
                                                        .then(|| {
                                                            cap_fields
                                                                .get(field_idx)
                                                                .map(|cf| cf.ty())
                                                        })
                                                        .flatten()
                                                });
                                            let mutate = cap_field_ty.map_or_else(
                                                || !analyzer::is_const_type(f.ty()),
                                                |ft| !analyzer::is_const_type(analyzer::strip_ref(ft)),
                                            );
                                            state.needs_this = true;
                                            if analyzer::non_owning_ptr(f)
                                                || analyzer::is_unique_ptr_type(f.ty())
                                            {
                                                state.accessed_ptr_fields.insert(fname.clone());
                                            }
                                            let fk = f.ty().canonical().kind();
                                            if (2..=23).contains(&fk.0) || fk == TK::ENUM {
                                                state.scalar_fields.insert(fname.clone());
                                            }
                                            let acc = state
                                                .accessed_fields
                                                .entry(fname.clone())
                                                .or_insert((false, false, false));
                                            acc.0 |= mutate;
                                            if let Some(lock) = analyzer::guarded_by_lock(f) {
                                                if !self.lambda_runs_synchronously_while_locked(n) {
                                                    return Err(format!(
                                                        "thread_safety:guarded_field_without_lock:{fname}"
                                                    ));
                                                }
                                                if matches!(
                                                    self.fn_cursor.kind(),
                                                    K::CONSTRUCTOR | K::DESTRUCTOR
                                                ) {
                                                    analyzer::note_assumption(
                                                        "lock_exclusive:ctor_dtor",
                                                    );
                                                    state.lock_held_fields.insert(fname);
                                                } else {
                                                    if self.is_lock_untracked(&lock) {
                                                        return Err(format!(
                                                            "thread_safety:lock_state_not_tracked:{fname}"
                                                        ));
                                                    }
                                                    let Some(guard) = self
                                                        .active_lock_guard(&lock)
                                                        .map(str::to_string)
                                                    else {
                                                        return Err(format!(
                                                            "thread_safety:guarded_field_without_lock:{fname}"
                                                        ));
                                                    };
                                                    analyzer::note_assumption(format!(
                                                        "lock_held:{lock}"
                                                    ));
                                                    state.lock_held_fields.insert(fname);
                                                    if !self.lock_guards_for_result.contains(&guard)
                                                    {
                                                        self.lock_guards_for_result.push(guard);
                                                    }
                                                }
                                            }
                                        } else if context_has_locks {
                                            return Err(
                                                "thread_safety:guarded_field_without_lock:lambda_ref_init_capture"
                                                    .to_string(),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                // Libclang 21 drops `VAR_DECL` init-capture children under
                // `LAMBDA_EXPR`, and closure `FieldDecl`s have empty spellings,
                // so resolve each init-capture's type from body references or
                // positional closure fields.
                if !n.children().iter().any(|c| c.kind() == K::VAR_DECL) {
                    let has_mut_ref_field = cap_fields.iter().any(|f| {
                        let fc = f.ty().canonical();
                        matches!(fc.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                            && !analyzer::is_const_type(fc.pointee())
                    });
                    let field_type_borrows = |ft: Type<'tu>| {
                        analyzer::is_non_owning_type(ft)
                            && !analyzer::type_has_attr(ft, "rust::weak")
                    };
                    let field_type_mut_borrows = |ft: Type<'tu>| {
                        let fc = ft.canonical();
                        if matches!(
                            fc.kind(),
                            TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                        ) {
                            !analyzer::is_const_type(fc.pointee())
                        } else {
                            analyzer::is_non_owning_type(ft)
                                && !analyzer::type_has_attr(ft, "rust::weak")
                                && !analyzer::view_type_is_const_only(ft)
                        }
                    };
                    if let Some(entries) = analyzer::lambda_introducer(n) {
                        let has_default =
                            entries.iter().any(|e| matches!(e, IntroducerEntry::Default));
                        let mut explicit_idx = 0usize;
                        for entry in entries {
                            match entry {
                                IntroducerEntry::Default => continue,
                                IntroducerEntry::This => {
                                    explicit_idx += 1;
                                    continue;
                                }
                                IntroducerEntry::Named { by_ref, name, init_tokens } => {
                                    let field_idx = explicit_idx;
                                    explicit_idx += 1;
                                    if init_tokens.is_empty() {
                                        continue;
                                    }
                                    let cap_field_ty = body_init_types
                                        .get(&name)
                                        .copied()
                                        .or_else(|| {
                                            cap_fields
                                                .iter()
                                                .find(|f| f.spelling() == name)
                                                .map(|f| f.ty())
                                        })
                                        .or_else(|| {
                                            (!has_default)
                                                .then(|| cap_fields.get(field_idx).map(|f| f.ty()))
                                                .flatten()
                                        });
                                    let field_borrows = cap_field_ty.map_or_else(
                                        || cap_fields.iter().any(|f| field_type_borrows(f.ty())),
                                        field_type_borrows,
                                    );
                                    let field_mut_borrows = cap_field_ty.map_or_else(
                                        || cap_fields.iter().any(|f| field_type_mut_borrows(f.ty())),
                                        field_type_mut_borrows,
                                    );
                                    let takes_addr = init_tokens.iter().any(|t| t == "&");
                                    for tok in &init_tokens {
                                        let is_ident = tok.chars().next().is_some_and(|c| {
                                            c.is_ascii_alphabetic() || c == '_'
                                        });
                                        if !is_ident {
                                            continue;
                                        }
                                        let decl = lookup_scoped_local(tok);
                                        if let Some(d) = decl {
                                            let u = d.usr();
                                            if let Some(b) = self.env.get(&u) {
                                                if state.seen_usrs.insert(u.clone()) {
                                                    state
                                                        .used_bindings
                                                        .push((b.clone(), b.rust_name.clone()));
                                                }
                                                if by_ref || takes_addr || field_borrows {
                                                    state.borrowed_scalar_usrs.insert(u.clone());
                                                    let mut_borrow = if cap_field_ty.is_some() {
                                                        field_mut_borrows
                                                    } else {
                                                        ((by_ref || takes_addr || field_mut_borrows)
                                                            && !analyzer::is_const_type(d.ty()))
                                                            || (by_ref && has_mut_ref_field)
                                                    };
                                                    if mut_borrow {
                                                        state.mutated_binding_usrs.insert(u);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if analyzer::is_manual_dealloc_expr(n) {
                state.has_manual_dealloc = true;
            }
            if n.kind() == K::CXX_CONST_CAST_EXPR
                || (!crate::kernel::is_c_mode()
                    && matches!(n.kind(), K::CSTYLE_CAST_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR)
                    && analyzer::cstyle_cast_strips_const(n))
            {
                match self.check_scott_meyers_const_cast(n)? {
                    None => {}
                    Some(true) => {
                        state.needs_this = true;
                        state.has_self_mut_call = true;
                        state.has_scott_meyers_mut = true;
                    }
                    Some(false) => {
                        state
                            .result_checks
                            .push("require_const_cast_mutable::<()>();".to_string());
                    }
                }
            } else if !crate::kernel::is_c_mode()
                && n.kind() == K::CXX_REINTERPRET_CAST_EXPR
                && analyzer::reinterpret_cast_strips_const(n)
            {
                state
                    .result_checks
                    .push("require_const_cast_mutable::<()>();".to_string());
            }
            if n.kind() == K::CXX_THIS_EXPR {
                state.needs_this = true;
            } else if n.kind() == K::MEMBER_REF_EXPR && self.sig.has_this {
                if let Some(f) = analyzer::own_field_ref(n, self.sig.owner) {
                    self.record_thunk_own_field_access(expr, n, f, state)?;
                } else {
                    let mc = n.children();
                    let is_member = n.referenced().is_some_and(|r| {
                        (r.kind() == K::CXX_METHOD && !r.is_static_method())
                            || r.kind() == K::FIELD_DECL
                    });
                    if mc.is_empty() && is_member {
                        state.needs_this = true;
                    } else if let Some(&mc0) = mc.first() {
                        if analyzer::strip_implicit(mc0).kind() == K::CXX_THIS_EXPR {
                            state.needs_this = true;
                        }
                    }
                    self.check_other_guarded_field(expr, n)?;
                }
            } else if n.kind() == K::MEMBER_REF_EXPR && !self.sig.has_this {
                self.check_other_guarded_field(expr, n)?;
            } else if n.kind() == K::VARIABLE_REF {
                // An explicit lambda capture: the closure holds the variable
                // (by value) or a reference to it, whether or not the body
                // names it.
                if let Some(r) = n.referenced() {
                    let u = r.usr();
                    if let Some(b) = self.env.get(&u) {
                        if state.seen_usrs.insert(u.clone()) {
                            state.used_bindings.push((b.clone(), b.rust_name.clone()));
                        }
                        let by_ref = analyzer::strip_up(&self.parents, n)
                            .filter(|l| l.kind() == K::LAMBDA_EXPR)
                            .is_some_and(|l| analyzer::lambda_captures_decl_by_ref(l, r));
                        if by_ref {
                            state.borrowed_scalar_usrs.insert(u.clone());
                            if !analyzer::is_const_type(r.ty()) {
                                state.mutated_binding_usrs.insert(u);
                            }
                        }
                    }
                }
            } else if n.kind() == K::DECL_REF_EXPR {
                if let Some(r) = n.referenced() {
                    self.record_thunk_decl_ref(expr, n, r, state)?;
                }
            }
        }
        Ok(())
    }

    fn check_thunk_stmt_expr_temps(&mut self, stmt_expr: Cursor<'tu>) {
        let mut local_scalar_usrs: HashSet<String> = HashSet::new();
        for inner in walk_without_lambda_bodies(stmt_expr) {
            if inner.kind() == K::VAR_DECL
                && inner.storage_class() != StorageClass::STATIC
                && !inner.is_thread_local()
                && !self.env.contains_key(&inner.usr())
            {
                let ck = inner.ty().canonical().kind();
                if matches!(
                    ck,
                    TK::RECORD | TK::CONSTANTARRAY | TK::VARIABLEARRAY | TK::INCOMPLETEARRAY
                ) && !analyzer::is_non_owning_type(inner.ty())
                {
                    self.saw_guard_temporary = true;
                } else if !matches!(ck, TK::POINTER | TK::NULLPTR) {
                    local_scalar_usrs.insert(inner.usr());
                } else {
                    let du = inner.usr();
                    if walk_without_lambda_bodies(stmt_expr).into_iter().any(|rn| {
                        rn.kind() == K::DECL_REF_EXPR
                            && rn.referenced().is_some_and(|r| r.usr() == du)
                            && analyzer::scalar_decl_ref_is_borrowed(rn, &self.parents)
                    }) {
                        self.saw_guard_temporary = true;
                    }
                }
            }
        }
        if !local_scalar_usrs.is_empty()
            && walk_without_lambda_bodies(stmt_expr).into_iter().any(|rn| {
                rn.kind() == K::DECL_REF_EXPR
                    && rn.referenced().is_some_and(|r| local_scalar_usrs.contains(&r.usr()))
                    && (analyzer::scalar_decl_ref_is_borrowed(rn, &self.parents)
                        || analyzer::strip_up(&self.parents, rn).is_some_and(|up| {
                            up.ty().canonical().kind() == TK::LVALUEREFERENCE
                                || up.kind() == K::COMPOUND_STMT
                        }))
            })
        {
            self.saw_guard_temporary = true;
        }
    }

    fn record_thunk_own_field_access(
        &mut self,
        expr: Cursor<'tu>,
        n: Cursor<'tu>,
        f: Cursor<'tu>,
        state: &mut ThunkAnalysis,
    ) -> Result<(), String> {
        state.needs_this = true;
        let fname = f.spelling();
        if let Some(lock) = analyzer::guarded_by_lock(f) {
            let enclosing_lam = enclosing_lambda_body_within(&self.parents, n, expr);
            if let Some(lam) = enclosing_lam {
                if self.translated_lambdas.contains(&lam.key()) {
                    if self.lambda_runs_synchronously_on_caller(lam) {
                        if let Some(guard) = self.active_lock_guard(&lock).map(str::to_string) {
                            state.lock_held_fields.insert(fname.clone());
                            if !self.lock_guards_for_result.contains(&guard) {
                                self.lock_guards_for_result.push(guard);
                            }
                        }
                    }
                } else {
                    if !self.lambda_runs_synchronously_on_caller(lam) {
                        return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
                    }
                    if self.is_lock_untracked(&lock) {
                        return Err(format!("thread_safety:lock_state_not_tracked:{fname}"));
                    }
                    let Some(guard) = self.active_lock_guard(&lock).map(str::to_string) else {
                        return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
                    };
                    analyzer::note_assumption(format!("lock_held:{lock}"));
                    state.lock_held_fields.insert(fname.clone());
                    if !self.lock_guards_for_result.contains(&guard) {
                        self.lock_guards_for_result.push(guard);
                    }
                }
            } else if matches!(self.fn_cursor.kind(), K::CONSTRUCTOR | K::DESTRUCTOR) {
                analyzer::note_assumption("lock_exclusive:ctor_dtor");
                state.lock_held_fields.insert(fname.clone());
            } else {
                if self.is_lock_untracked(&lock) {
                    return Err(format!("thread_safety:lock_state_not_tracked:{fname}"));
                }
                let Some(guard) = self.active_lock_guard(&lock).map(str::to_string) else {
                    return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
                };
                analyzer::note_assumption(format!("lock_held:{lock}"));
                state.lock_held_fields.insert(fname.clone());
                if !self.lock_guards_for_result.contains(&guard) {
                    self.lock_guards_for_result.push(guard);
                }
            }
        }
        let (mutate, reassign, deref) = analyzer::field_use(n, f, &self.parents);
        let is_ptr_slot = analyzer::non_owning_ptr(f) || analyzer::is_unique_ptr_type(f.ty());
        if is_ptr_slot {
            state.accessed_ptr_fields.insert(fname.clone());
        }
        let fk = f.ty().canonical().kind();
        if (2..=23).contains(&fk.0) || fk == TK::ENUM {
            state.scalar_fields.insert(fname.clone());
        }
        let entry = state.accessed_fields.entry(fname).or_insert((false, false, false));
        entry.0 |= mutate;
        entry.1 |= reassign;
        entry.2 |= deref;
        Ok(())
    }

    fn record_thunk_decl_ref(
        &self,
        expr: Cursor<'tu>,
        n: Cursor<'tu>,
        r: Cursor<'tu>,
        state: &mut ThunkAnalysis,
    ) -> Result<(), String> {
        let u = r.usr();
        if let Some(b) = self.env.get(&u) {
            if state.seen_usrs.insert(u.clone()) {
                state.used_bindings.push((b.clone(), b.rust_name.clone()));
            }
            let is_borrowed_scalar_here = analyzer::scalar_decl_ref_is_borrowed(n, &self.parents)
                || ((self.eval_ctx.local_ref_init || self.eval_ctx.return_expr)
                    && analyzer::strip_implicit(expr).key() == n.key());
            let enclosing_lam = enclosing_lambda_within(&self.parents, n, expr);
            let captured_by_ref =
                enclosing_lam.is_some_and(|lam| analyzer::lambda_captures_decl_by_ref(lam, r));
            let captured_mut_by_ref = captured_by_ref && !analyzer::is_const_type(r.ty());
            if is_borrowed_scalar_here || captured_by_ref {
                state.borrowed_scalar_usrs.insert(u.clone());
            }
            let is_scalar_cat = matches!(
                b.type_info.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            );
            let mut decl_mutated = captured_mut_by_ref
                || analyzer::member_or_deref_mutates(n, &self.parents)
                || (self.eval_ctx.mut_ret_thunk
                    && !b.type_info.is_cpp_const_ref
                    && (!is_scalar_cat || is_borrowed_scalar_here));
            if let Some(up) = analyzer::strip_up(&self.parents, n) {
                if up.kind() == K::MEMBER_REF_EXPR {
                    if let Some(m) = up.referenced() {
                        if self.sig_by_usr.get(&m.usr()).is_some_and(|msig| msig.this_is_mut) {
                            decl_mutated = true;
                        }
                    }
                }
            }
            if decl_mutated {
                state.mutated_binding_usrs.insert(u);
            }
        } else if analyzer::is_nonlocal_var_decl(r)
            && !r.is_thread_local()
            && !analyzer::is_safe_static_var(r)
        {
            self.check_thunk_nonlocal_static(expr, r, &u, &mut state.result_checks)?;
        }
        Ok(())
    }

    fn check_thunk_nonlocal_static(
        &self,
        expr: Cursor<'tu>,
        r: Cursor<'tu>,
        u: &str,
        result_checks: &mut Vec<String>,
    ) -> Result<(), String> {
        let (mentions_local, acc, is_local_static) =
            if let Some(&(ml, la)) = self.local_static_info.get(u) {
                (ml, la, true)
            } else if r.semantic_parent().is_some_and(|p| analyzer::is_func_kind(p.kind())) {
                (
                    false,
                    analyzer::var_static_access_in_scope(self.fn_cursor, Some(self.fn_cursor), r),
                    true,
                )
            } else {
                (
                    false,
                    self.tu_static_access
                        .get(u)
                        .copied()
                        .unwrap_or(analyzer::StaticAccess::Uncertain),
                    false,
                )
            };
        let returns_mut_from_static = self.sig.ret_info.category == TypeCategory::MutRef
            && Self::expr_projects_from_decl(self.fn_cursor, expr, u)
            && (self.eval_ctx.return_expr
                || Self::fn_returns_projection_from_decl(self.fn_cursor, u));
        let r_in_main_cc = r
            .location()
            .file
            .as_deref()
            .map(analyzer::lex_normpath)
            .as_deref()
            == Some(self.abs_path);
        if returns_mut_from_static {
            result_checks.push("require_const_cast_mutable::<()>();".to_string());
        } else if !is_local_static
            && !analyzer::is_const_type(r.ty())
            && (!r.is_tu_local_linkage() || !r_in_main_cc)
        {
            return Err(format!("external_mutable_static:{}", r.spelling()));
        } else if matches!(
            acc,
            analyzer::StaticAccess::SlotMutable | analyzer::StaticAccess::PointeeMutable
        ) {
            if analyzer::is_provably_unsync_static_mutation(r.ty(), acc) {
                result_checks.push(
                    "{ static mut __OXID_MUTABLE_STATIC: u8 = 0; let _ = __OXID_MUTABLE_STATIC; }"
                        .to_string(),
                );
            } else {
                return Err(format!("unverified_sync_static:{}", r.spelling()));
            }
        } else if acc == analyzer::StaticAccess::ReadOnly {
            let sr = analyzer::strip_ref(r.ty());
            let inner_ty = if analyzer::type_has_attr(sr, "rust::lazy_lock")
                && sr.canonical().num_template_arguments() > 0
            {
                sr.canonical().template_argument_type(0).unwrap_or(sr)
            } else {
                sr
            };
            match analyzer::decide_lazy_lock_sync(inner_ty, mentions_local, false) {
                analyzer::StaticSyncCheck::Sync => {
                    analyzer::note_assumption(format!("sync_static:{}", r.spelling()));
                }
                analyzer::StaticSyncCheck::NotSync => {
                    result_checks.push("require_sync_value::<*mut ()>();".to_string());
                }
                analyzer::StaticSyncCheck::Undecided => {
                    return Err(format!("unverified_sync_static:{}", r.spelling()));
                }
            }
        } else {
            return Err(format!("uncertain_static_access:{}", r.spelling()));
        }
        Ok(())
    }

    fn update_local_ref_alias_tracking(
        &mut self,
        expr: Cursor<'tu>,
        state: &mut ThunkAnalysis,
    ) -> (bool, BTreeSet<String>) {
        let had_aliased_local_ref = self.has_aliased_local_ref;
        let prev_aliased_usrs = self.aliased_ref_binding_usrs.clone();

        if self.eval_ctx.local_ref_init {
            if state.needs_this && !self.eval_ctx.guard_local_init {
                self.borrowed_source_rust_names.insert("__oxid_this".to_string());
            }
            for (b, _) in &state.used_bindings {
                if !b.is_this
                    && !b.usr.is_empty()
                    && matches!(
                        b.type_info.category,
                        TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                    )
                {
                    self.borrowed_source_rust_names.insert(b.rust_name.clone());
                }
            }
            let has_any_call = expr.walk().into_iter().any(|n| n.kind() == K::CALL_EXPR);
            let is_pure_readonly_own_field_ref = !has_any_call
                && !state.accessed_fields.is_empty()
                && state.accessed_ptr_fields.is_empty()
                && state.accessed_fields.keys().all(|f| {
                    !self.sig.mutated_fields.contains(f) && !self.sig.reassigned_fields.contains(f)
                });
            if !is_pure_readonly_own_field_ref {
                if state.needs_this && !self.eval_ctx.guard_local_init {
                    self.has_aliased_local_ref = true;
                }
                if self.eval_ctx.interior_ref_init {
                    for (b, _) in &state.used_bindings {
                        if !b.is_this
                            && !b.usr.is_empty()
                            && matches!(
                                b.type_info.category,
                                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                            )
                        {
                            self.aliased_ref_binding_usrs.insert(b.usr.clone());
                        }
                    }
                }
            }
        }

        if state.has_external_call && (had_aliased_local_ref || !prev_aliased_usrs.is_empty()) {
            for u in &prev_aliased_usrs {
                if let Some(b) = self.env.get(u) {
                    if state.seen_usrs.insert(u.clone()) {
                        state.used_bindings.push((b.clone(), b.rust_name.clone()));
                    }
                    if matches!(
                        b.type_info.category,
                        TypeCategory::MutRef | TypeCategory::ScopedRecord
                    ) {
                        state.mutated_binding_usrs.insert(u.clone());
                    }
                }
            }
        }

        (had_aliased_local_ref, prev_aliased_usrs)
    }

    fn compute_this_thunk_hazards(
        &self,
        expr: Cursor<'tu>,
        lifted_keys: &HashSet<CursorKey>,
        had_aliased_local_ref: bool,
        state: &ThunkAnalysis,
    ) -> ThisThunkHazards {
        let has_delete_this = expr.kind() == K::CXX_DELETE_EXPR && state.needs_this;
        let has_escape = self.sig.has_this && state.escaping.contains("__this__");
        let has_call_on_reassigned_field = state.has_external_call
            && state.accessed_fields.iter().any(|(f, &(mutate, reassign, _))| {
                !state.scalar_fields.contains(f)
                    && self.sig.reassigned_fields.contains(f)
                    && !state.lock_held_fields.contains(f)
                    && ((state.accessed_ptr_fields.contains(f) && !reassign)
                        || (!mutate && !reassign))
            });
        let has_unverified_rawptr = state
            .accessed_fields
            .iter()
            .any(|(fname, (_, _, deref))| *deref && self.sig.unverified_rawptr_fields.contains(fname));
        for (fname, (_, _, deref)) in &state.accessed_fields {
            if let (true, Some(basis)) = (*deref, self.sig.rawptr_field_basis.get(fname)) {
                analyzer::note_assumption(*basis);
            }
        }

        let has_active_this_borrow = had_aliased_local_ref
            || self.borrowed_source_rust_names.contains("__oxid_this")
            || state.has_lifted_field_ref;
        let ext_call_mutates_this = state.has_self_mut_call
            || (state.has_external_call
                && has_active_this_borrow
                && (!self.sig.mutated_fields.is_empty()
                    || !self.sig.reassigned_fields.is_empty()
                    || had_aliased_local_ref
                    || state.has_lifted_field_ref));

        let any_field_mutated = state.accessed_fields.values().any(|&(m, r, _)| m || r);
        let is_pure_read_projection = self.eval_ctx.local_ref_init
            && Self::expr_is_pure_read_projection(expr, lifted_keys);
        let mut_ret_mutates_this = self.eval_ctx.mut_ret_thunk
            && (any_field_mutated
                || state.has_scott_meyers_mut
                || !self.eval_ctx.local_ref_init
                || state.accessed_ptr_fields.is_empty());

        ThisThunkHazards {
            has_delete_this,
            has_escape,
            has_call_on_reassigned_field,
            has_unverified_rawptr,
            ext_call_mutates_this,
            any_field_mutated,
            is_pure_read_projection,
            mut_ret_mutates_this,
        }
    }

    fn push_this_thunk_params(
        &self,
        state: &ThunkAnalysis,
        hazards: &ThisThunkHazards,
        thunk_params: &mut Vec<ThunkParam>,
    ) {
        let idx = thunk_params.len();
        if hazards.has_delete_this {
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_owned(self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.into_raw()"),
                caller_rust_expr: "__oxid_this.reborrow()".to_string(),
            });
        } else if hazards.has_escape {
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_mut(Lifetime::Static, self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: "__oxid_this.reborrow()".to_string(),
            });
        } else if hazards.has_call_on_reassigned_field {
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(idx), self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: "__oxid_this.as_const()".to_string(),
            });
            let idx2 = thunk_params.len();
            if self.sig.this_is_mut {
                let reborrow_expr = self
                    .wrap_with_same_type_aliases(
                        "__oxid_this",
                        &self.sig.this_nominal,
                        RustExpr::ident("__oxid_this").method("reborrow"),
                    )
                    .to_string();
                thunk_params.push(ThunkParam {
                    extern_rust_ty: RustType::usize_ty(),
                    wrapper_rust_ty: RustType::cpp_mut(
                        Lifetime::Param(idx2),
                        self.sig.this_nominal.clone(),
                    ),
                    wrapper_to_raw: format!("p{idx2}.raw()"),
                    caller_rust_expr: reborrow_expr,
                });
            } else {
                thunk_params.push(Self::reentrant_const_this_param(idx2, &self.sig.this_nominal));
            }
        } else if !self.sig.this_is_mut
            && hazards.ext_call_mutates_this
            && !hazards.any_field_mutated
            && !hazards.mut_ret_mutates_this
        {
            thunk_params.push(Self::reentrant_const_this_param(idx, &self.sig.this_nominal));
        } else if self.eval_ctx.local_ref_init
            && !hazards.mut_ret_mutates_this
            && !(self.eval_ctx.guard_local_init && hazards.any_field_mutated)
            && ((!hazards.any_field_mutated && !hazards.ext_call_mutates_this)
                || hazards.is_pure_read_projection)
        {
            let caller_expr = if self.eval_ctx.return_expr {
                "__oxid_this.as_const()".to_string()
            } else {
                "__oxid_this.borrow_const()".to_string()
            };
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(idx), self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: caller_expr,
            });
        } else if self.eval_ctx.lock_guard_init
            && !self.sig.this_is_mut
            && hazards.any_field_mutated
            && !hazards.ext_call_mutates_this
            && !hazards.mut_ret_mutates_this
            && state.accessed_fields.iter().filter(|(_, (m, r, _))| *m || *r).all(|(fname, _)| {
                self.sig.owner.is_some_and(|o| analyzer::class_has_lock_field(o, fname))
            })
        {
            // A guard over a `mutable` lock member taken in a const
            // method (C++ admits the acquisition only through
            // `mutable`): the lock contract encapsulates the
            // acquisition's state, so the shared `this` is enough;
            // it is taken exclusively as a binding so a borrow still
            // derived from it conflicts, without asserting mutation.
            analyzer::note_assumption("contract:rust::lock:mutable_in_const_method");
            thunk_params.push(Self::reentrant_const_this_param(idx, &self.sig.this_nominal));
        } else if hazards.any_field_mutated
            || hazards.ext_call_mutates_this
            || hazards.mut_ret_mutates_this
        {
            let caller_expr = if self.eval_ctx.return_expr && self.sig.this_is_mut {
                "__oxid_this.into_mut()".to_string()
            } else {
                self.wrap_with_same_type_aliases(
                    "__oxid_this",
                    &self.sig.this_nominal,
                    RustExpr::ident("__oxid_this").method("reborrow"),
                )
                .to_string()
            };
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_mut(Lifetime::Param(idx), self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: caller_expr,
            });
        } else {
            let caller_expr = if self.eval_ctx.return_expr && self.sig.this_is_mut {
                "__oxid_this.into_const()".to_string()
            } else {
                "__oxid_this.as_const()".to_string()
            };
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(idx), self.sig.this_nominal.clone()),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: caller_expr,
            });
        }

        if state.duplicate_call_sources.contains("__this__") {
            let idx_d = thunk_params.len();
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_mut(
                    Lifetime::Param(idx_d),
                    self.sig.this_nominal.clone(),
                ),
                wrapper_to_raw: format!("p{idx_d}.raw()"),
                caller_rust_expr: "__oxid_this.reborrow()".to_string(),
            });
        }

        if hazards.has_unverified_rawptr {
            let idx_u = thunk_params.len();
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ptr(
                    Lifetime::Param(idx_u),
                    self.sig.this_nominal.clone(),
                ),
                wrapper_to_raw: format!("p{idx_u}.raw()"),
                caller_rust_expr: "__oxid_this.unverified_rawptr()".to_string(),
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_binding_thunk_params(
        &mut self,
        expr: Cursor<'tu>,
        b: LocalBinding,
        r_arg: String,
        state: &ThunkAnalysis,
        prev_aliased_usrs: &BTreeSet<String>,
        is_pure_read_projection: bool,
        thunk_params: &mut Vec<ThunkParam>,
    ) {
        let idx = thunk_params.len();
        let ti = &b.type_info;
        let is_mutated_binding = !b.usr.is_empty() && state.mutated_binding_usrs.contains(&b.usr);
        let is_borrowed_scalar = !b.usr.is_empty()
            && !b.usr.starts_with("__lifted_sub_")
            && state.borrowed_scalar_usrs.contains(&b.usr);
        let is_invalidated_alias =
            state.has_external_call && !b.usr.is_empty() && prev_aliased_usrs.contains(&b.usr);
        let is_escaping = !b.usr.is_empty() && state.escaping.contains(&b.usr);
        let only_mutable_lock_acquire = matches!(
            ti.category,
            TypeCategory::Ptr | TypeCategory::ConstRef
        ) && self.eval_ctx.lock_guard_init
            && is_mutated_binding
            && !state.has_external_call
            && !self.eval_ctx.mut_ret_thunk
            && !b.usr.is_empty()
            && self
                .lock_field_named_by(expr)
                .is_some_and(|k| k.starts_with(&format!("{}::", b.usr)))
            && expr.walk().into_iter().all(|n| {
                if n.kind() != K::DECL_REF_EXPR
                    || !n.referenced().is_some_and(|r| r.usr() == b.usr)
                    || !analyzer::member_or_deref_mutates(n, &self.parents)
                {
                    return true;
                }
                let mref = analyzer::strip_up(&self.parents, n).and_then(|up| {
                    if up.kind() == K::MEMBER_REF_EXPR {
                        Some(up)
                    } else if up.kind() == K::UNARY_OPERATOR
                        && up.unary_operator_spelling() == "*"
                    {
                        analyzer::strip_up(&self.parents, up)
                            .filter(|m| m.kind() == K::MEMBER_REF_EXPR)
                    } else {
                        None
                    }
                });
                mref.and_then(|m| m.referenced()).is_some_and(|f| {
                    f.kind() == K::FIELD_DECL && analyzer::type_has_attr(f.ty(), "rust::lock")
                })
            });
        let (wrapper_rust_ty, wrapper_to_raw, caller_rust_expr) = match ti.category {
            _ if is_escaping => {
                self.register_type(ti);
                Self::escaping_thunk_param(ti, &b, idx, &r_arg, is_mutated_binding)
            }
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float
            | TypeCategory::Enum => {
                let is_local_scalar = !b.usr.is_empty() && !b.usr.starts_with("__lifted_sub_");
                let scalar = RustType::scalar(ti.rust_scalar_ty.clone());
                if is_local_scalar && is_mutated_binding {
                    (
                        RustType::reference(Lifetime::Param(idx), true, scalar),
                        format!("*p{idx}"),
                        format!("&mut {r_arg}"),
                    )
                } else if is_local_scalar && is_borrowed_scalar {
                    (
                        RustType::reference(Lifetime::Param(idx), false, scalar),
                        format!("*p{idx}"),
                        format!("&{r_arg}"),
                    )
                } else {
                    (scalar, format!("p{idx}"), r_arg)
                }
            }
            TypeCategory::Ptr => {
                if only_mutable_lock_acquire {
                    analyzer::note_assumption("contract:rust::lock:mutable_in_const_method");
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.borrow_exclusive()"),
                    )
                } else if is_mutated_binding {
                    let reborrow_expr = RustExpr::Raw(r_arg).method("reborrow");
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        self.wrap_with_same_type_aliases(&b.rust_name, &ti.nominal_ty, reborrow_expr)
                            .to_string(),
                    )
                } else if is_invalidated_alias {
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.borrow_exclusive()"),
                    )
                } else if self.eval_ctx.local_ref_init {
                    let const_expr = if self.eval_ctx.return_expr {
                        format!("{r_arg}.as_const()")
                    } else {
                        format!("{r_arg}.borrow_const()")
                    };
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        const_expr,
                    )
                } else {
                    (
                        RustType::cpp_ptr(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        r_arg,
                    )
                }
            }
            TypeCategory::ConstRef => {
                if only_mutable_lock_acquire {
                    analyzer::note_assumption("contract:rust::lock:mutable_in_const_method");
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.borrow_exclusive()"),
                    )
                } else if is_mutated_binding {
                    let reborrow_expr = RustExpr::Raw(r_arg).method("reborrow");
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        self.wrap_with_same_type_aliases(&b.rust_name, &ti.nominal_ty, reborrow_expr)
                            .to_string(),
                    )
                } else if is_invalidated_alias {
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.borrow_exclusive()"),
                    )
                } else {
                    let const_expr = if self.eval_ctx.local_ref_init && !self.eval_ctx.return_expr {
                        format!("{r_arg}.borrow_const()")
                    } else {
                        format!("{r_arg}.as_const()")
                    };
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        const_expr,
                    )
                }
            }
            TypeCategory::MutRef => {
                let is_lifted_rval = b.usr.starts_with("__lifted_sub_");
                let is_mut_binding = !is_lifted_rval;
                let is_deallocated = !b.usr.is_empty()
                    && crate::kernel::expr_deallocates_usr(self.fn_cursor, expr, &b.usr);
                if (!is_mutated_binding
                    || (self.eval_ctx.local_ref_init && is_pure_read_projection))
                    && !self.eval_ctx.mut_ret_thunk
                    && !is_lifted_rval
                    && !is_deallocated
                {
                    let caller_expr = if self.eval_ctx.return_expr && is_mut_binding {
                        format!("{r_arg}.into_const()")
                    } else {
                        format!("{r_arg}.as_const()")
                    };
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        caller_expr,
                    )
                } else if is_lifted_rval {
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        r_arg,
                    )
                } else if (self.eval_ctx.return_expr || is_deallocated) && is_mut_binding {
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.into_mut()"),
                    )
                } else {
                    let reborrow_expr = RustExpr::Raw(r_arg).method("reborrow");
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        self.wrap_with_same_type_aliases(&b.rust_name, &ti.nominal_ty, reborrow_expr)
                            .to_string(),
                    )
                }
            }
            TypeCategory::RvalueRef | TypeCategory::Record | TypeCategory::ScopedRecord
                if ti.bound_captures.is_some() && b.usr.starts_with("__lifted_sub_") =>
            {
                (
                    RustType::CppBound {
                        captures: ti.bound_captures.clone().unwrap_or_default(),
                    },
                    format!("p{idx}.into_raw()"),
                    r_arg,
                )
            }
            TypeCategory::RvalueRef | TypeCategory::Record => {
                if expr_moves_usr(expr, &b.usr) {
                    (
                        RustType::cpp_owned(ti.nominal_ty.clone()),
                        format!("p{idx}.into_raw()"),
                        r_arg,
                    )
                } else if is_mutated_binding
                    && !(self.eval_ctx.local_ref_init
                        && !self.eval_ctx.mut_ret_thunk
                        && is_pure_read_projection)
                {
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.as_mut()"),
                    )
                } else {
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.as_ref()"),
                    )
                }
            }
            TypeCategory::ScopedRecord => {
                if expr_moves_usr(expr, &b.usr) && !ti.is_borrowed_view {
                    (
                        RustType::cpp_owned(ti.nominal_ty.clone()),
                        format!("p{idx}.into_raw()"),
                        format!("{r_arg}.into_owned()"),
                    )
                } else if ti.is_borrowed_view
                    && !self.eval_ctx.mut_ret_thunk
                    && (!is_mutated_binding
                        || (self.eval_ctx.local_ref_init && is_pure_read_projection)
                        || self.eval_ctx.return_expr)
                {
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.view_ref()"),
                    )
                } else if is_mutated_binding
                    && !(self.eval_ctx.local_ref_init
                        && !self.eval_ctx.mut_ret_thunk
                        && is_pure_read_projection)
                {
                    (
                        RustType::cpp_mut(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.as_mut()"),
                    )
                } else {
                    (
                        RustType::cpp_ref(Lifetime::Param(idx), ti.nominal_ty.clone()),
                        format!("p{idx}.raw()"),
                        format!("{r_arg}.as_ref()"),
                    )
                }
            }
            TypeCategory::Void => (RustType::Unit, "()".to_string(), r_arg),
        };

        thunk_params.push(ThunkParam {
            extern_rust_ty: RustType::scalar(ti.rust_scalar_ty.clone()),
            wrapper_rust_ty,
            wrapper_to_raw,
            caller_rust_expr,
        });

        if !b.usr.is_empty() && state.duplicate_call_sources.contains(&b.usr) {
            let idx_d = thunk_params.len();
            let (dup_wrap_ty, dup_to_raw, dup_caller_expr) = match ti.category {
                TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float
                | TypeCategory::Enum => (
                    RustType::reference(
                        Lifetime::Param(idx_d),
                        true,
                        RustType::scalar(ti.rust_scalar_ty.clone()),
                    ),
                    format!("*p{idx_d}"),
                    format!("&mut {}", b.rust_name),
                ),
                TypeCategory::ScopedRecord | TypeCategory::Record | TypeCategory::RvalueRef => (
                    RustType::cpp_mut(Lifetime::Param(idx_d), ti.nominal_ty.clone()),
                    format!("p{idx_d}.raw()"),
                    format!("{}.as_mut()", b.rust_name),
                ),
                _ => (
                    RustType::cpp_mut(Lifetime::Param(idx_d), ti.nominal_ty.clone()),
                    format!("p{idx_d}.raw()"),
                    format!("{}.reborrow()", b.rust_name),
                ),
            };
            thunk_params.push(ThunkParam {
                extern_rust_ty: RustType::scalar(ti.rust_scalar_ty.clone()),
                wrapper_rust_ty: dup_wrap_ty,
                wrapper_to_raw: dup_to_raw,
                caller_rust_expr: dup_caller_expr,
            });
        }
    }

    fn push_borrowed_result_guard_params(
        &self,
        params: &mut Vec<ThunkParam>,
        lock_guards: Vec<String>,
        saw_guard_temporary: bool,
    ) {
        for guard in lock_guards {
            let idx = params.len();
            params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(idx), "CppLockHeld"),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: format!("{guard}.lock_held()"),
            });
        }
        if saw_guard_temporary && !self.eval_ctx.lifted_sub {
            // The result borrows a guard that dies with this expression:
            // a block-scoped stand-in makes `rustc` say so (E0597) at the
            // first use of the result outside it.
            let idx = params.len();
            params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_mut(Lifetime::Param(idx), "CppGuardTemporary"),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr:
                    "{ let mut __oxid_guard_tmp = CppGuardTemporary; __oxid_guard_tmp.borrow_mut() }"
                        .to_string(),
            });
        }
    }

    fn assemble_thunk_params(
        &mut self,
        params: &[ThunkParam],
        thunk_idx: usize,
        unified_lt: Lifetime,
        unify_param: impl Fn(usize) -> bool,
    ) -> AssembledThunkParams {
        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();
        let mut used_unified_lt = false;

        for (i, p) in params.iter().enumerate() {
            let param_name = format!("p{i}");
            extern_p.push(FnParam::immutable(param_name.clone(), p.extern_rust_ty.clone()));
            let param_lt = Lifetime::Param(i);
            let w_ty = if unify_param(i) {
                p.wrapper_rust_ty.rebind_lifetime(&param_lt, &unified_lt)
            } else {
                p.wrapper_rust_ty.clone()
            };
            if w_ty.contains_lifetime(&unified_lt) {
                used_unified_lt = true;
                if !lts.contains(&unified_lt) {
                    lts.push(unified_lt.clone());
                }
            } else if w_ty.contains_lifetime(&param_lt) {
                lts.push(param_lt);
            }
            let has_lt = w_ty.has_any_lifetime();
            wrapper_p.push(FnParam::immutable(param_name, w_ty));
            forward_p.push(p.wrapper_to_raw.clone());
            if i > 0
                && crate::kernel::is_c_mode()
                && !has_lt
                && p.caller_rust_expr.contains("__oxidized_")
            {
                let sub_var = format!("__oxid_sub_{thunk_idx}_{i}");
                self.thunk_result_checks
                    .push(format!("let {sub_var} = {};", p.caller_rust_expr));
                caller_p.push(sub_var);
            } else {
                caller_p.push(p.caller_rust_expr.clone());
            }
        }

        AssembledThunkParams {
            extern_p,
            wrapper_p,
            forward_p,
            caller_p,
            lts,
            used_unified_lt,
        }
    }

    /// Prefixes the result checks collected for the thunk just built.
    pub(super) fn with_result_checks(&mut self, call: RustExpr) -> RustExpr {
        let checks = std::mem::take(&mut self.thunk_result_checks);
        if checks.is_empty() {
            call
        } else {
            RustExpr::InlineBlock { stmts: checks, tail: Box::new(call) }
        }
    }

    pub(super) fn emit_value_thunk(
        &mut self,
        expr: Cursor<'tu>,
        ret_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        // The callees this thunk stands for, by the line of the expression.
        let line = expr.location().line;
        for n in expr.walk() {
            if n.kind() == K::CALL_EXPR {
                if let Some(c) = n.referenced() {
                    if analyzer::is_func_kind(c.kind()) {
                        analyzer::note_assumption(format!("call_site:{line}:{}", analyzer::qualified_name(c)));
                    }
                }
            }
        }
        self.register_type(ret_ti);
        let next_ctx = self
            .eval_ctx
            .with_mut_ret_thunk(ret_ti.category == TypeCategory::MutRef);
        let (params, saw_guard_temporary, lock_guards_for_result) =
            self.with_eval_ctx(next_ctx, |this| {
                this.with_thunk_capture(true, |this| this.build_thunk_components(expr))
            });
        let mut params = params?;
        let expr_is_lifetimebound = {
            let clean = analyzer::strip_implicit(expr);
            clean.kind() == K::CALL_EXPR && analyzer::call_is_lifetimebound(clean)
        };
        let self_contained_rec = ret_ti.category == TypeCategory::Record
            && !ret_ti.is_borrowed_view
            && !expr_is_lifetimebound
            && analyzer::is_provably_self_contained_record(expr.ty());
        let scoped_rec_ret = matches!(
            ret_ti.category,
            TypeCategory::Record | TypeCategory::ScopedRecord
        ) && ret_ti.bound_captures.is_none()
            && !self_contained_rec;
        let lt_result = matches!(
            ret_ti.category,
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
        ) || scoped_rec_ret;
        if lt_result {
            self.push_borrowed_result_guard_params(
                &mut params,
                lock_guards_for_result,
                saw_guard_temporary,
            );
        }
        let thunk_idx = self.next_thunk_idx();
        let thunk_name = format!("__oxid_thunk_{}_{thunk_idx}", self.mod_prefix);

        // A bound value whose captures borrow the frame carries the
        // thunk's lifetime the same way a returned reference does: every
        // borrowed parameter unifies to `'a_ret`.
        let bound_borrows = ret_ti
            .bound_captures
            .as_deref()
            .is_some_and(|c| c.contains("'a_ret"));
        let is_lt_ret = matches!(
            ret_ti.category,
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
        ) || scoped_rec_ret
            || bound_borrows;
        let tie_params_to_ret = is_lt_ret && !crate::kernel::is_independent_ptr_load(expr);
        let AssembledThunkParams {
            extern_p,
            wrapper_p,
            forward_p,
            caller_p,
            mut lts,
            used_unified_lt: params_carry_ret_lt,
        } = self.assemble_thunk_params(&params, thunk_idx, Lifetime::RET, |_| tie_params_to_ret);

        if is_lt_ret && !lts.contains(&Lifetime::RET) {
            lts.push(Lifetime::RET);
        }

        let (extern_ret, wrapper_ret, wrapper_body) = match ret_ti.category {
            _ if ret_ti.bound_captures.is_some() => (
                Some(RustType::usize_ty()),
                Some(RustType::CppBound {
                    captures: ret_ti.bound_captures.clone().unwrap_or_default(),
                }),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppBound",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            TypeCategory::Void if analyzer::expr_diverges(expr) => (
                Some(RustType::Never),
                Some(RustType::Never),
                WrapperBody::DirectCall {
                    callee: thunk_name.clone(),
                    args: forward_p,
                    trailing_semi: false,
                },
            ),
            TypeCategory::Void => (
                None,
                None,
                WrapperBody::DirectCall {
                    callee: thunk_name.clone(),
                    args: forward_p,
                    trailing_semi: true,
                },
            ),
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float => {
                let scalar = RustType::scalar(ret_ti.rust_scalar_ty.clone());
                (
                    Some(scalar.clone()),
                    Some(scalar),
                    WrapperBody::DirectCall {
                        callee: thunk_name.clone(),
                        args: forward_p,
                        trailing_semi: false,
                    },
                )
            }
            TypeCategory::Enum => (
                Some(RustType::i32_ty()),
                Some(RustType::i32_ty()),
                WrapperBody::DirectCall {
                    callee: thunk_name.clone(),
                    args: forward_p,
                    trailing_semi: false,
                },
            ),
            TypeCategory::Ptr => (
                Some(RustType::usize_ty()),
                Some(RustType::cpp_ptr(Lifetime::RET, ret_ti.nominal_ty.clone())),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppPtr",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            TypeCategory::ConstRef => (
                Some(RustType::usize_ty()),
                Some(RustType::cpp_ref(Lifetime::RET, ret_ti.nominal_ty.clone())),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppRef",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            TypeCategory::MutRef => (
                Some(RustType::usize_ty()),
                Some(RustType::cpp_mut(Lifetime::RET, ret_ti.nominal_ty.clone())),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppMut",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            TypeCategory::Record if self_contained_rec => (
                Some(RustType::usize_ty()),
                Some(RustType::cpp_owned(ret_ti.nominal_ty.clone())),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppOwned",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            TypeCategory::ScopedRecord | TypeCategory::Record => (
                Some(RustType::usize_ty()),
                Some(RustType::cpp_scoped_record(Lifetime::RET, ret_ti.nominal_ty.clone())),
                WrapperBody::WrappedCall {
                    wrapper_ty: "CppScopedRecord",
                    callee: thunk_name.clone(),
                    args: forward_p,
                },
            ),
            other => return Err(format!("Unexpected return category {other:?}")),
        };

        self.extern_decls.push(ExternFnDecl {
            name: thunk_name.clone(),
            params: extern_p,
            ret: extern_ret,
        });
        self.safe_wrappers.push(SafeWrapperFn {
            name: format!("call_{thunk_name}"),
            lifetimes: lts.clone(),
            params: wrapper_p,
            ret: wrapper_ret,
            where_outlives: None,
            body: wrapper_body,
        });

        // A lifetime no parameter pins would be inferred freely (and could
        // satisfy `'static`); pin it to the function's scope.
        let turbofish: Vec<String> = if is_lt_ret
            && !params_carry_ret_lt
            && !crate::kernel::is_independent_ptr_load(expr)
        {
            let is_process_scoped = analyzer::pointee_decl(expr.ty()).is_some_and(|d| {
                analyzer::decl_has_attr(
                    Some(d.definition().unwrap_or(d)),
                    "rust::scoped_to(process)",
                )
            }) || analyzer::strip_implicit(expr).kind() == K::STRING_LITERAL;
            let ret_pin = if is_process_scoped { "'static" } else { "'s" };
            lts.iter()
                .map(|lt| if *lt == Lifetime::RET { ret_pin } else { "_" }.to_string())
                .collect()
        } else {
            Vec::new()
        };
        let call = RustExpr::call_turbofish(
            format!("super::{}_ffi::call_{thunk_name}", self.module_name),
            turbofish,
            caller_p.into_iter().map(RustExpr::Raw).collect(),
        );
        Ok(self.with_result_checks(call))
    }

    pub(super) fn emit_record_out_thunk(
        &mut self,
        expr: Cursor<'tu>,
        out_rust_var: &str,
    ) -> Result<RustExpr, String> {
        let is_borrowed_ret = self.sig.ret_info.is_borrowed_view;
        let next_ctx = if is_borrowed_ret {
            self.eval_ctx.with_return_expr(true)
        } else {
            self.eval_ctx
        };
        let (params_res, saw_guard_temporary, lock_guards_for_result) =
            self.with_eval_ctx(next_ctx, |this| {
                this.with_thunk_capture(is_borrowed_ret, |this| this.build_thunk_components(expr))
            });
        let mut params = params_res?;
        if is_borrowed_ret {
            self.push_borrowed_result_guard_params(
                &mut params,
                lock_guards_for_result,
                saw_guard_temporary,
            );
        }
        let thunk_idx = self.next_thunk_idx();
        let thunk_name = format!("__oxid_thunk_{}_{thunk_idx}", self.mod_prefix);
        let out_idx = params.len();
        let ret_nom = self.sig.ret_info.nominal_ty.clone();
        let out_lt = if is_borrowed_ret {
            Lifetime::OUT
        } else {
            Lifetime::Param(out_idx)
        };
        params.push(ThunkParam {
            extern_rust_ty: RustType::usize_ty(),
            wrapper_rust_ty: RustType::cpp_uninit_slot(out_lt, ret_nom),
            wrapper_to_raw: format!("p{out_idx}.into_raw()"),
            caller_rust_expr: out_rust_var.to_string(),
        });

        let AssembledThunkParams {
            extern_p,
            wrapper_p,
            forward_p,
            caller_p,
            mut lts,
            ..
        } = self.assemble_thunk_params(&params, thunk_idx, Lifetime::OUT, |i| {
            is_borrowed_ret && i < out_idx
        });
        push_bound_capture_lt(&mut lts, &params);

        self.extern_decls.push(ExternFnDecl {
            name: thunk_name.clone(),
            params: extern_p,
            ret: None,
        });
        self.safe_wrappers.push(SafeWrapperFn {
            name: format!("call_{thunk_name}"),
            lifetimes: lts,
            params: wrapper_p,
            ret: None,
            where_outlives: None,
            body: WrapperBody::DirectCall {
                callee: thunk_name.clone(),
                args: forward_p,
                trailing_semi: false,
            },
        });

        let call = RustExpr::call(
            format!("super::{}_ffi::call_{thunk_name}", self.module_name),
            caller_p.into_iter().map(RustExpr::Raw).collect(),
        );
        Ok(self.with_result_checks(call))
    }

    pub(super) fn emit_local_record_init_thunk(
        &mut self,
        decl: Cursor<'tu>,
        v_ti: &TypeInfo,
        slot_name: &str,
        is_non_owning_record: bool,
    ) -> Result<RustExpr, String> {
        let inits = expr_children(decl);
        let init_node = if inits.len() == 1 { inits[0] } else { decl };
        self.emit_record_slot_init_from_expr(init_node, v_ti, slot_name, is_non_owning_record)
    }

    pub(super) fn emit_record_slot_init_from_expr(
        &mut self,
        init_node: Cursor<'tu>,
        v_ti: &TypeInfo,
        slot_name: &str,
        is_non_owning_record: bool,
    ) -> Result<RustExpr, String> {
        let next_ctx = if is_non_owning_record {
            let ctx = self.eval_ctx.with_local_ref_init(true);
            let is_lock_guard = analyzer::type_has_attr(init_node.ty(), "rust::lock_guard")
                || analyzer::type_has_attr(init_node.ty(), "rust::lock_release")
                || analyzer::is_guard_type(init_node.ty());
            if !is_lock_guard && !analyzer::view_type_is_const_only(init_node.ty()) {
                ctx.with_mut_ret_thunk(true)
            } else {
                ctx
            }
        } else {
            self.eval_ctx
        };
        let (params_res, saw_guard_temporary, lock_guards_for_result) =
            self.with_eval_ctx(next_ctx, |this| {
                this.with_thunk_capture(is_non_owning_record, |this| {
                    this.build_thunk_components(init_node)
                })
            });
        let mut params = params_res?;
        if is_non_owning_record {
            self.push_borrowed_result_guard_params(
                &mut params,
                lock_guards_for_result,
                saw_guard_temporary,
            );
        }
        // A `rust::lock_release` local suspends its guard's section for its
        // own scope: it holds the guard's `CppLockHeld` exclusively, and
        // nothing else of the frame.
        let mut release_param_indices: Vec<usize> = Vec::new();
        for guard in std::mem::take(&mut self.releasing_lock_guards) {
            let idx = params.len();
            release_param_indices.push(idx);
            params.push(ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_mut(Lifetime::Param(idx), "CppLockHeld"),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: format!("{guard}.lock_released()"),
            });
        }
        let thunk_idx = self.next_thunk_idx();
        let thunk_name = format!("__oxid_thunk_{}_{thunk_idx}", self.mod_prefix);
        let drop_thunk_name = format!("{thunk_name}_drop");
        let slot_idx = params.len();
        let rec_nom = v_ti.nominal_ty.clone();
        params.push(ThunkParam {
            extern_rust_ty: RustType::usize_ty(),
            wrapper_rust_ty: RustType::cpp_slot_borrow(Lifetime::Param(slot_idx), rec_nom.clone()),
            wrapper_to_raw: format!("p{slot_idx}.raw()"),
            caller_rust_expr: format!("{slot_name}.borrow_slot()"),
        });

        let AssembledThunkParams {
            extern_p,
            wrapper_p,
            forward_p,
            caller_p,
            mut lts,
            used_unified_lt: has_borrow_lt,
        } = self.assemble_thunk_params(&params, thunk_idx, Lifetime::BORROW, |i| {
            (is_non_owning_record && i < slot_idx) || release_param_indices.contains(&i)
        });
        push_bound_capture_lt(&mut lts, &params);
        let scoped_rec_lt = if has_borrow_lt {
            Lifetime::BORROW
        } else {
            Lifetime::Param(slot_idx)
        };
        let drop_guard_lt = if is_non_owning_record
            && has_borrow_lt
            && (self.eval_ctx.lock_guard_init
                || analyzer::local_init_dtor_may_access_borrows(init_node))
        {
            Lifetime::BORROW
        } else {
            Lifetime::Param(slot_idx)
        };

        self.extern_decls.push(ExternFnDecl {
            name: thunk_name.clone(),
            params: extern_p,
            ret: Some(RustType::usize_ty()),
        });
        self.extern_decls.push(ExternFnDecl {
            name: drop_thunk_name.clone(),
            params: vec![FnParam::immutable("__oxid_slot", RustType::usize_ty())],
            ret: None,
        });
        self.safe_wrappers.push(SafeWrapperFn {
            name: format!("call_{thunk_name}"),
            lifetimes: lts,
            params: wrapper_p,
            ret: Some(RustType::Tuple {
                elems: vec![
                    RustType::cpp_slot_drop_guard(drop_guard_lt, rec_nom.clone()),
                    RustType::cpp_scoped_record(scoped_rec_lt, rec_nom),
                ],
                trailing_comma: false,
            }),
            where_outlives: None,
            body: WrapperBody::SlotInitCall {
                slot_param: format!("p{slot_idx}"),
                init_callee: thunk_name.clone(),
                args: forward_p,
                drop_callee: drop_thunk_name,
            },
        });

        let call = RustExpr::call(
            format!("super::{}_ffi::call_{thunk_name}", self.module_name),
            caller_p.into_iter().map(RustExpr::Raw).collect(),
        );
        Ok(self.with_result_checks(call))
    }
}
