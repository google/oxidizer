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


//! Expression lowering, direct oxidized calls, statement-expressions, and
//! `const_cast` / Scott Meyers checks.

use super::*;

impl<'a, 'tu> FunctionTranslator<'a, 'tu> {
    pub(super) fn const_cast_strips_const(&self, node: Cursor<'tu>, sub: Cursor<'tu>) -> bool {
        if matches!(node.kind(), K::CSTYLE_CAST_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR) {
            return analyzer::cstyle_cast_strips_const(node);
        }
        let s_raw = analyzer::strip_ref(sub.ty());
        let d = analyzer::strip_ref(node.ty());
        if s_raw.is_const_qualified() && !d.is_const_qualified() {
            return true;
        }
        let orig = analyzer::strip_implicit(sub);
        let s = analyzer::strip_ref(orig.ty());
        if s.canonical().kind() != TK::POINTER && s.is_const_qualified() && !d.is_const_qualified()
        {
            return true;
        }
        analyzer::type_cast_strips_const(s, d)
    }

    pub(super) fn is_this_or_const_this_expr(&self, expr: Cursor<'tu>) -> bool {
        let e = analyzer::strip_implicit(expr);
        match e.kind() {
            K::CXX_THIS_EXPR => true,
            K::PAREN_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_CONST_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                let ch = expr_children(e);
                ch.len() == 1 && self.is_this_or_const_this_expr(ch[0])
            }
            K::UNARY_OPERATOR => {
                matches!(e.unary_operator_spelling().as_str(), "*" | "&")
                    && e.children()
                        .first()
                        .is_some_and(|&c| self.is_this_or_const_this_expr(c))
            }
            K::CALL_EXPR => {
                let (_, args) = analyzer::call_receiver_and_args(e);
                e.referenced().is_some_and(|c| {
                    c.spelling() == "as_const"
                        && analyzer::qualified_name(c).starts_with("std::")
                }) && args.len() == 1
                    && self.is_this_or_const_this_expr(args[0])
            }
            _ => false,
        }
    }

    pub(super) fn scott_meyers_inner_call(&self, node: Cursor<'tu>) -> Option<(Cursor<'tu>, Cursor<'tu>)> {
        if !self.sig.has_this || !self.sig.this_is_mut {
            return None;
        }
        let ch = expr_children(node);
        let Some(&sub) = ch.last() else {
            return None;
        };
        if !self.const_cast_strips_const(node, sub) {
            return None;
        }
        let mut inner = analyzer::strip_implicit(sub);
        while inner.kind() == K::PAREN_EXPR {
            let ich = expr_children(inner);
            if ich.len() != 1 {
                return None;
            }
            inner = analyzer::strip_implicit(ich[0]);
        }
        if inner.kind() != K::CALL_EXPR {
            return None;
        }
        let callee = inner.referenced()?;
        if callee.kind() != K::CXX_METHOD || callee.is_static_method() || !callee.is_const_method() {
            return None;
        }
        let (recv, _) = analyzer::call_receiver_and_args(inner);
        if !recv.is_none_or(|r| self.is_this_or_const_this_expr(r)) {
            return None;
        }
        let owner = self.sig.owner?;
        let owner_def = owner.definition().unwrap_or(owner);
        let callee_owner = analyzer::owning_class(callee)?;
        let callee_owner_nom = nominal_type_name(callee_owner.definition().unwrap_or(callee_owner).ty());
        let self_nom = nominal_type_name(owner_def.ty());
        if callee_owner_nom != self_nom && !self.sig.this_base_nominals.contains(&callee_owner_nom) {
            return None;
        }
        Some((inner, callee))
    }

    pub(super) fn const_cast_has_immutable_source(&self, sub: Cursor<'tu>) -> bool {
        let e = analyzer::strip_implicit(sub);
        match e.kind() {
            K::STRING_LITERAL => true,
            K::CXX_THIS_EXPR => self.sig.has_this && !self.sig.this_is_mut,
            K::PAREN_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                let ch = expr_children(e);
                ch.len() == 1 && self.const_cast_has_immutable_source(ch[0])
            }
            K::UNARY_OPERATOR
                if matches!(e.unary_operator_spelling().as_str(), "&" | "*") =>
            {
                e.children()
                    .first()
                    .is_some_and(|&c| self.const_cast_has_immutable_source(c))
            }
            K::ARRAY_SUBSCRIPT_EXPR => e
                .children()
                .first()
                .is_some_and(|&c| self.const_cast_has_immutable_source(c)),
            K::MEMBER_REF_EXPR => {
                let Some(f) = e.referenced().filter(|r| r.kind() == K::FIELD_DECL) else {
                    return false;
                };
                if f.is_mutable_field() {
                    return false;
                }
                if analyzer::is_const_type(f.ty())
                    || analyzer::field_pointee_or_elem_is_const(f.ty())
                {
                    return true;
                }
                let ch = e.children();
                if ch.is_empty() {
                    self.sig.has_this && !self.sig.this_is_mut
                } else {
                    self.const_cast_has_immutable_source(ch[0])
                }
            }
            K::DECL_REF_EXPR => e.referenced().is_some_and(|r| match r.kind() {
                K::PARM_DECL => {
                    let pt = r.ty().canonical();
                    if matches!(pt.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                    {
                        pt.pointee().is_const_qualified()
                    } else {
                        analyzer::is_const_type(r.ty())
                    }
                }
                K::VAR_DECL => {
                    let vt = r.ty().canonical();
                    !matches!(vt.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
                        && analyzer::is_const_type(r.ty())
                }
                _ => false,
            }),
            K::CALL_EXPR => {
                let Some(c2) = e.referenced() else {
                    return false;
                };
                if c2.spelling() == "as_const"
                    && analyzer::qualified_name(c2).starts_with("std::")
                {
                    let (_, args) = analyzer::call_receiver_and_args(e);
                    return args.len() == 1 && self.const_cast_has_immutable_source(args[0]);
                }
                if c2.kind() == K::CXX_METHOD && !c2.is_static_method() && c2.is_const_method() {
                    let (recv, _) = analyzer::call_receiver_and_args(e);
                    let recv_imm = match recv {
                        None => self.sig.has_this && !self.sig.this_is_mut,
                        Some(r) => self.const_cast_has_immutable_source(r),
                    };
                    if recv_imm {
                        if matches!(
                            c2.spelling().as_str(),
                            "get" | "data" | "operator[]" | "at" | "front" | "back" | "operator*" | "operator->"
                        ) && (c2.is_in_system_header()
                            || crate::abseil::is_trusted_library_decl(c2)
                            || analyzer::decl_has_attr(analyzer::owning_class(c2), "rust::box")
                            || analyzer::decl_has_attr(analyzer::owning_class(c2), "rust::raw_ptr")
                            || analyzer::decl_has_attr(analyzer::owning_class(c2), "gsl::Pointer"))
                        {
                            return true;
                        }
                        if let Some(def2) = c2.definition() {
                            if let Some(b2) = get_body(def2) {
                                if analyzer::callee_returns_only_nonconst_this_projection(def2, b2)
                                    || analyzer::callee_returns_known_const_source(def2, b2)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
                false
            }
            _ => false,
        }
    }

    pub(super) fn check_scott_meyers_const_cast(&self, node: Cursor<'tu>) -> Result<Option<bool>, String> {
        let ch = expr_children(node);
        let Some(&sub) = ch.last() else {
            return Ok(None);
        };
        if !self.const_cast_strips_const(node, sub) {
            return Ok(None);
        }
        if let Some((_inner_call, callee)) = self.scott_meyers_inner_call(node) {
            let Some(def_m) = callee.definition() else {
                return Err(format!("unverified_scott_meyers_const_cast:{}", callee.spelling()));
            };
            let Some(body_m) = get_body(def_m) else {
                return Err(format!("unverified_scott_meyers_const_cast:{}", callee.spelling()));
            };
            if analyzer::callee_returns_only_nonconst_this_projection(def_m, body_m) {
                analyzer::note_assumption(format!("scott_meyers_const_cast:{}", callee.spelling()));
                return Ok(Some(true));
            }
            if analyzer::callee_returns_known_const_source(def_m, body_m) {
                return Ok(Some(false));
            }
            return Err(format!("unverified_scott_meyers_const_cast:{}", callee.spelling()));
        }
        if self.const_cast_has_immutable_source(sub) {
            return Ok(Some(false));
        }
        Err("const_cast violates const immutability contract".to_string())
    }

    pub(super) fn expr_projects_from_decl(
        fn_cursor: Cursor<'tu>,
        expr: Cursor<'tu>,
        target_usr: &str,
    ) -> bool {
        fn rec<'tu>(
            fn_cursor: Cursor<'tu>,
            e: Cursor<'tu>,
            target_usr: &str,
            seen: &mut HashSet<String>,
        ) -> bool {
            let e = analyzer::strip_implicit(e);
            match e.kind() {
                K::DECL_REF_EXPR => {
                    let Some(r) = e.referenced() else {
                        return false;
                    };
                    let ru = r.usr();
                    if ru == target_usr {
                        return true;
                    }
                    if r.kind() == K::VAR_DECL
                        && r.storage_class() != StorageClass::STATIC
                        && !r.is_thread_local()
                        && matches!(
                            r.ty().canonical().kind(),
                            TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                        )
                        && seen.insert(ru.clone())
                    {
                        let ok = expr_children(r)
                            .last()
                            .is_some_and(|&init| rec(fn_cursor, init, target_usr, seen));
                        seen.remove(&ru);
                        return ok;
                    }
                    false
                }
                K::UNARY_OPERATOR => {
                    matches!(e.unary_operator_spelling().as_str(), "&" | "*")
                        && e.children()
                            .first()
                            .is_some_and(|&c| rec(fn_cursor, c, target_usr, seen))
                }
                K::PAREN_EXPR
                | K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CXX_CONST_CAST_EXPR
                | K::CSTYLE_CAST_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR => {
                    let ch = expr_children(e);
                    ch.len() == 1 && rec(fn_cursor, ch[0], target_usr, seen)
                }
                K::CONDITIONAL_OPERATOR => {
                    let ch = e.children();
                    ch.len() == 3
                        && (rec(fn_cursor, ch[1], target_usr, seen)
                            || rec(fn_cursor, ch[2], target_usr, seen))
                }
                K::ARRAY_SUBSCRIPT_EXPR | K::MEMBER_REF_EXPR => e
                    .children()
                    .first()
                    .is_some_and(|&base| rec(fn_cursor, base, target_usr, seen)),
                K::BINARY_OPERATOR => {
                    let ch = e.children();
                    analyzer::is_pointer_like(e.ty())
                        && matches!(e.binary_operator_spelling().as_str(), "+" | "-")
                        && ch.len() == 2
                        && (rec(fn_cursor, ch[0], target_usr, seen)
                            || rec(fn_cursor, ch[1], target_usr, seen))
                }
                K::CALL_EXPR => {
                    let Some(callee) = e.referenced() else {
                        return false;
                    };
                    let (recv, args) = analyzer::call_receiver_and_args(e);
                    let qn = analyzer::qualified_name(callee);
                    if callee.kind() == K::CXX_METHOD && !callee.is_static_method() {
                        let is_accessor = (analyzer::decl_has_attr(
                            analyzer::owning_class(callee),
                            "rust::lazy_lock",
                        ) && matches!(
                            callee.spelling().as_str(),
                            "get" | "Get" | "Pointer" | "operator*" | "operator->"
                        )) || ((callee.is_in_system_header()
                            || crate::abseil::is_trusted_library_decl(callee)
                            || qn.starts_with("std::"))
                            && matches!(
                                callee.spelling().as_str(),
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
                                    | "value"
                            ))
                            || crate::chrome::is_projection_accessor(
                                &qn,
                                callee.spelling().as_str(),
                            );
                        return is_accessor
                            && recv.is_some_and(|rv| rec(fn_cursor, rv, target_usr, seen));
                    }
                    if matches!(callee.kind(), K::FUNCTION_DECL | K::FUNCTION_TEMPLATE)
                        && qn.starts_with("std::")
                        && matches!(callee.spelling().as_str(), "move" | "forward")
                    {
                        return args
                            .first()
                            .is_some_and(|&a0| rec(fn_cursor, a0, target_usr, seen));
                    }
                    false
                }
                _ => false,
            }
        }
        let mut seen = HashSet::new();
        rec(fn_cursor, expr, target_usr, &mut seen)
    }

    pub(super) fn fn_returns_projection_from_decl(fn_cursor: Cursor<'tu>, target_usr: &str) -> bool {
        let Some(body) = get_body(fn_cursor) else {
            return false;
        };
        walk_without_lambda_bodies(body).into_iter().any(|n| {
            n.kind() == K::RETURN_STMT
                && n.children()
                    .first()
                    .is_some_and(|&e| Self::expr_projects_from_decl(fn_cursor, e, target_usr))
        })
    }

    pub(super) fn expr_borrows_this_or_local(&self, expr: Cursor<'tu>) -> bool {
        expr.walk().into_iter().any(|n| {
            n.kind() == K::CXX_THIS_EXPR
                || (n.kind() == K::MEMBER_REF_EXPR
                    && analyzer::own_field_ref(n, self.sig.owner).is_some())
                || (n.kind() == K::DECL_REF_EXPR
                    && n.referenced()
                        .and_then(|r| self.env.get(&r.usr()))
                        .is_some_and(|b| {
                            !b.type_info.pointee_ty.is_empty()
                                || matches!(
                                    b.type_info.category,
                                    TypeCategory::Record
                                        | TypeCategory::ScopedRecord
                                        | TypeCategory::Ptr
                                        | TypeCategory::ConstRef
                                        | TypeCategory::MutRef
                                )
                                || analyzer::scalar_decl_ref_is_borrowed(n, &self.parents)
                        }))
        })
    }

    pub(super) fn wrap_with_same_type_aliases(
        &self,
        mutated_rust_name: &str,
        nominal_ty: &str,
        mut primary_expr: RustExpr,
    ) -> RustExpr {
        if self.eval_ctx.return_expr || nominal_ty.is_empty() || nominal_ty == "CppType_void" {
            return primary_expr;
        }
        let mut mutated_noms = BTreeSet::new();
        mutated_noms.insert(nominal_ty.to_string());
        for b in self.env.values() {
            if b.rust_name == mutated_rust_name {
                if !b.type_info.nominal_ty.is_empty() {
                    mutated_noms.insert(b.type_info.nominal_ty.clone());
                }
                mutated_noms.extend(b.type_info.base_nominals.iter().cloned());
            }
        }
        let may_alias = |peer_nom: &str, peer_bases: &BTreeSet<String>| {
            mutated_noms.contains(peer_nom)
                || peer_bases.iter().any(|pb| mutated_noms.contains(pb))
        };
        if self.sig.has_this
            && may_alias(&self.sig.this_nominal, &self.sig.this_base_nominals)
            && mutated_rust_name != "__oxid_this"
            && self.borrowed_source_rust_names.contains("__oxid_this")
        {
            primary_expr = RustExpr::call(
                "alias_mut",
                vec![primary_expr, RustExpr::ident("__oxid_this").ref_mut()],
            );
        }
        for (p_c, p_ti) in &self.sig.param_infos {
            if may_alias(&p_ti.nominal_ty, &p_ti.base_nominals)
                && matches!(
                    p_ti.category,
                    TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                )
            {
                let p_name = self
                    .env
                    .get(&p_c.usr())
                    .map(|b| b.rust_name.clone())
                    .unwrap_or_else(|| sanitize_local_ident(&p_c.spelling()));
                if p_name != mutated_rust_name
                    && self.borrowed_source_rust_names.contains(&p_name)
                {
                    primary_expr = RustExpr::call(
                        "alias_mut",
                        vec![primary_expr, RustExpr::ident(p_name).ref_mut()],
                    );
                }
            }
        }
        primary_expr
    }


    pub(super) fn direct_oxidized_receiver_expr(
        &self,
        node: Cursor<'tu>,
        target_sig: &OxidizedFuncSig<'tu>,
    ) -> Option<(Option<RustExpr>, String)> {
        if !target_sig.has_this {
            return Some((None, String::new()));
        }
        let this_matches = self.sig.has_this
            && (self.sig.this_nominal == target_sig.this_nominal
                || self.sig.this_base_nominals.contains(&target_sig.this_nominal));
        let this_recv_op = if self.eval_ctx.return_expr && self.sig.this_is_mut {
            if target_sig.this_is_mut { "into_mut" } else { "into_const" }
        } else if target_sig.this_is_mut {
            "reborrow"
        } else if self.eval_ctx.local_ref_init && !self.eval_ctx.return_expr {
            "borrow_const"
        } else {
            "as_const"
        };
        let this_expr = || {
            (
                Some(RustExpr::ident("__oxid_this").method(this_recv_op)),
                self.sig.this_nominal.clone(),
            )
        };
        let ch = node.children();
        let Some(&first_raw) = ch.first() else {
            return this_matches.then(this_expr);
        };
        let first = analyzer::strip_implicit(first_raw);
        if first.kind() == K::MEMBER_REF_EXPR {
            let mc = first.children();
            let Some(&mc0_raw) = mc.first() else {
                return this_matches.then(this_expr);
            };
            let mc0 = analyzer::strip_implicit(mc0_raw);
            if mc0.kind() == K::CXX_THIS_EXPR {
                return this_matches.then(this_expr);
            }
            if mc0.kind() == K::DECL_REF_EXPR {
                if let Some(r) = mc0.referenced() {
                    if let Some(b) = self.env.get(&r.usr()) {
                        if b.type_info.nominal_ty == target_sig.this_nominal
                            || b.type_info.base_nominals.contains(&target_sig.this_nominal)
                        {
                            let b_nom = b.type_info.nominal_ty.clone();
                            return match b.type_info.category {
                                TypeCategory::Ptr
                                | TypeCategory::ConstRef
                                | TypeCategory::MutRef => {
                                    let is_mut_binding = b.type_info.category == TypeCategory::MutRef;
                                    let b_recv_op = if self.eval_ctx.return_expr && is_mut_binding {
                                        if target_sig.this_is_mut {
                                            "into_mut"
                                        } else {
                                            "into_const"
                                        }
                                    } else if target_sig.this_is_mut {
                                        "reborrow"
                                    } else if self.eval_ctx.local_ref_init && !self.eval_ctx.return_expr {
                                        "borrow_const"
                                    } else {
                                        "as_const"
                                    };
                                    Some((
                                        Some(RustExpr::ident(b.rust_name.clone()).method(b_recv_op)),
                                        b_nom,
                                    ))
                                }
                                TypeCategory::Record | TypeCategory::ScopedRecord => {
                                    let rec_op =
                                        if target_sig.this_is_mut { "as_mut" } else { "as_ref" };
                                    Some((
                                        Some(RustExpr::ident(b.rust_name.clone()).method(rec_op)),
                                        b_nom,
                                    ))
                                }
                                _ => None,
                            };
                        }
                    }
                }
            }
            return None;
        }
        this_matches.then(this_expr)
    }

    pub(super) fn is_direct_oxidized_call(&self, node: Cursor<'tu>) -> bool {
        if node.kind() != K::CALL_EXPR || analyzer::is_manual_dealloc_expr(node) {
            return false;
        }
        let Some(r) = node.referenced() else {
            return false;
        };
        if matches!(r.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION) && r.is_virtual_method() {
            return false;
        }
        // A constructor call creates the object it runs on (`new T(..)`, a
        // temporary): there is no receiver in this frame to pass, so it goes
        // through a thunk like any allocation.
        if r.kind() == K::CONSTRUCTOR {
            return false;
        }
        let Some(target_sig) = self.sig_by_usr.get(&r.usr()) else {
            return false;
        };
        if !analyzer::callback_slots(r).is_empty()
            || self
                .fx
                .param_escapes
                .get(&r.usr())
                .is_some_and(|flags| flags.iter().any(|&f| f))
            || self
                .fx
                .param_place_escapes
                .get(&r.usr())
                .is_some_and(|flags| flags.iter().any(|&f| f))
        {
            return false;
        }
        if self.direct_oxidized_receiver_expr(node, target_sig).is_none() {
            return false;
        }
        if target_sig.has_local_record_slots
            || matches!(
                target_sig.ret_info.category,
                TypeCategory::Record | TypeCategory::ScopedRecord
            )
            || (matches!(
                target_sig.ret_info.category,
                TypeCategory::ConstRef | TypeCategory::MutRef
            ) && !target_sig.ret_info.pointee_ty.is_empty())
        {
            return false;
        }
        if target_sig.param_infos.iter().any(|(_, p_ti)| {
            matches!(
                p_ti.category,
                TypeCategory::Record | TypeCategory::ScopedRecord | TypeCategory::RvalueRef
            )
        }) {
            return false;
        }
        let raw_args = self.call_arguments(node);
        if raw_args.len() != target_sig.param_infos.len() {
            return false;
        }
        for (arg_node, (_, p_ti)) in raw_args.iter().zip(target_sig.param_infos.iter()) {
            if matches!(p_ti.category, TypeCategory::ConstRef | TypeCategory::MutRef)
                && !p_ti.pointee_ty.is_empty()
            {
                let arg_clean = analyzer::strip_implicit(*arg_node);
                let is_ref_or_record_decl = arg_clean.kind() == K::DECL_REF_EXPR
                    && arg_clean
                        .referenced()
                        .and_then(|rc| self.env.get(&rc.usr()))
                        .is_some_and(|b| {
                            matches!(
                                b.type_info.category,
                                TypeCategory::ConstRef
                                    | TypeCategory::MutRef
                                    | TypeCategory::ScopedRecord
                                    | TypeCategory::Record
                                    | TypeCategory::RvalueRef
                            )
                        });
                if !is_ref_or_record_decl {
                    return false;
                }
            }
        }
        true
    }

    pub(super) fn is_math_builtin_call(&self, node: Cursor<'tu>) -> bool {
        if node.kind() != K::CALL_EXPR {
            return false;
        }
        let Some(r) = node.referenced() else {
            return false;
        };
        if r.kind() != K::FUNCTION_DECL {
            return false;
        }
        if math_builtin_method(&r.spelling()).is_none() {
            return false;
        }
        let ns = analyzer::qualified_namespaces(r);
        if !ns.is_empty() && !ns.iter().all(|x| matches!(x.as_str(), "std" | "__Cr" | "__1")) {
            return false;
        }
        let args = self.call_arguments(node);
        if args.len() != 1 {
            return false;
        }
        let Ok(arg_ti) = classify_type(args[0].ty()) else {
            return false;
        };
        matches!(arg_ti.category, TypeCategory::Float | TypeCategory::Int | TypeCategory::Uint)
    }

    pub(super) fn call_arguments(&self, call_node: Cursor<'tu>) -> Vec<Cursor<'tu>> {
        let ch = call_node.children();
        let Some(&first_raw) = ch.first() else {
            return Vec::new();
        };
        let first = analyzer::strip_implicit(first_raw);
        if matches!(first.kind(), K::MEMBER_REF_EXPR | K::DECL_REF_EXPR) {
            if let Some(r) = first.referenced() {
                if analyzer::is_func_kind(r.kind()) {
                    return ch[1..].to_vec();
                }
            }
        }
        ch
    }

    /// Strips what does not change which value a bind argument captures:
    /// implicit casts, parentheses, `std::move` / `std::forward`, and a
    /// copy or move construction of the same type.

    pub(super) fn translate_expr(&mut self, node: Cursor<'tu>) -> Result<RustExpr, String> {
        let k = node.kind();
        let e_ti = classify_type(node.ty())?;
        self.register_type(&e_ti);

        if k == K::CXX_CONST_CAST_EXPR
            || (!crate::kernel::is_c_mode()
                && ((matches!(k, K::CSTYLE_CAST_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR)
                    && analyzer::cstyle_cast_strips_const(node))
                    || (k == K::CXX_REINTERPRET_CAST_EXPR
                        && analyzer::reinterpret_cast_strips_const(node))))
        {
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::PAREN_EXPR {
            let ch = node.children();
            if ch.len() != 1 {
                return Err("Malformed PAREN_EXPR".to_string());
            }
            return Ok(self.translate_expr(ch[0])?.paren());
        }

        if k == K::UNEXPOSED_EXPR {
            return self.translate_unexposed_expr(node, &e_ti);
        }

        if matches!(
            k,
            K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CSTYLE_CAST_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR
        ) {
            return self.translate_cast_expr(node, &e_ti);
        }

        if k == K::CXX_BOOL_LITERAL_EXPR {
            return self.translate_bool_literal(node, &e_ti);
        }

        if matches!(k, K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR) {
            if e_ti.category == TypeCategory::MutRef {
                return Ok(RustExpr::null_ptr(true, e_ti.nominal_ty));
            }
            if e_ti.category == TypeCategory::Ptr {
                return Ok(RustExpr::null_ptr(false, e_ti.nominal_ty));
            }
            return Ok(RustExpr::literal("0").cast(RustType::scalar(e_ti.rust_scalar_ty)).paren());
        }

        if k == K::INIT_LIST_EXPR {
            return self.translate_init_list_expr(node, &e_ti);
        }

        if k == K::INTEGER_LITERAL {
            return self.translate_integer_literal(node, &e_ti);
        }

        if k == K::FLOATING_LITERAL {
            return self.translate_floating_literal(node, &e_ti);
        }

        if k == K::CXX_THIS_EXPR {
            return self.translate_cxx_this_expr(&e_ti);
        }

        if k == K::DECL_REF_EXPR {
            return self.translate_decl_ref_expr(node, &e_ti);
        }

        if k == K::UNARY_OPERATOR {
            return self.translate_unary_op(node, &e_ti);
        }

        if k == K::BINARY_OPERATOR {
            return self.translate_binary_op(node, &e_ti);
        }

        if k == K::CONDITIONAL_OPERATOR {
            return self.translate_conditional_op(node, &e_ti);
        }

        if k == K::CALL_EXPR {
            return self.translate_call_expr(node, &e_ti);
        }

        if k == K::STRING_LITERAL && e_ti.category == TypeCategory::Ptr {
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::STMT_EXPR && self.stmt_expr_needs_block_lowering(node) {
            return self.translate_stmt_expr_expr(node, &e_ti);
        }

        // A character literal, `sizeof` / `alignof`, and a compound
        // assignment used as a value are scalars the C++ side computes.
        if matches!(
            k,
            K::MEMBER_REF_EXPR
                | K::CXX_NEW_EXPR
                | K::CXX_DELETE_EXPR
                | K::CXX_THROW_EXPR
                | K::ARRAY_SUBSCRIPT_EXPR
                | K::CHARACTER_LITERAL
                | K::UNARY_EXPR
                | K::COMPOUND_ASSIGN_OPERATOR
                | K::COMPOUND_LITERAL_EXPR
                | K::STMT_EXPR
                | K::OBJC_AVAILABILITY_CHECK_EXPR
                | K::LAMBDA_EXPR
                | K::SIZE_OF_PACK_EXPR
                | K::CONCEPT_SPECIALIZATION_EXPR
        ) {
            return self.emit_value_thunk(node, &e_ti);
        }

        Err(format!("Unsupported expression kind: {:?} at line {}", k, node.location().line))
    }

    fn translate_unexposed_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let ch = expr_children(node);
        if ch.is_empty() {
            return match e_ti.category {
                TypeCategory::Bool => Ok(RustExpr::BoolLit(false)),
                TypeCategory::Int | TypeCategory::Uint => {
                    Ok(RustExpr::literal("0").cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren())
                }
                TypeCategory::Float => Ok(RustExpr::literal("0.0")
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren()),
                TypeCategory::Ptr if e_ti.pointee_ty.is_empty() => {
                    Ok(RustExpr::null_ptr(false, e_ti.nominal_ty.clone()))
                }
                TypeCategory::MutRef if e_ti.pointee_ty.is_empty() => {
                    Ok(RustExpr::null_ptr(true, e_ti.nominal_ty.clone()))
                }
                _ => self.emit_value_thunk(node, e_ti),
            };
        }
        if ch.len() == 1 {
            let inner = ch[0];
            let inner_ti = classify_type(inner.ty())?;
            self.register_type(&inner_ti);
            if e_ti.category == TypeCategory::Bool
                && matches!(inner_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                && inner_ti.pointee_ty.is_empty()
            {
                if matches!(inner.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR) {
                    return Ok(RustExpr::BoolLit(false));
                }
                let r_inner = self.translate_expr(inner)?;
                return Ok(r_inner.method("is_null").not().paren());
            }
            // An integer or enumerator in a boolean context (`if (flags &
            // kBit)`, `!count`, `bool b = n;`): C++'s implicit
            // conversion is a comparison with zero.
            if e_ti.category == TypeCategory::Bool
                && matches!(
                    inner_ti.category,
                    TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum
                )
            {
                let r_inner = self.translate_expr(inner)?;
                return Ok(r_inner.binary("!=", RustExpr::literal("0")).paren());
            }
            if e_ti.category == TypeCategory::Bool && inner_ti.category == TypeCategory::Float {
                let r_inner = self.translate_expr(inner)?;
                return Ok(r_inner.binary("!=", RustExpr::literal("0.0")).paren());
            }
            // A derived-to-base conversion of a pointer or reference: the
            // same object under a base's name, with the borrow it had.
            if matches!(
                e_ti.category,
                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
            ) && e_ti.category == inner_ti.category
                && e_ti.pointee_ty.is_empty() == inner_ti.pointee_ty.is_empty()
                && !e_ti.nominal_ty.is_empty()
                && e_ti.nominal_ty != inner_ti.nominal_ty
                && (inner_ti.base_nominals.contains(&e_ti.nominal_ty)
                    || (e_ti.pointee_ty.is_empty()
                        && ((matches!(e_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                            && e_ti.nominal_ty == "CppType_void"
                            && (!inner_ti.points_to_code || crate::kernel::is_c_mode()))
                            || (crate::kernel::is_c_mode()
                                && matches!(
                                    e_ti.category,
                                    TypeCategory::Ptr | TypeCategory::MutRef
                                )
                                && !inner_ti.nominal_ty.is_empty()))))
            {
                let r_inner = self.translate_expr(inner)?;
                if !r_inner.ends_with_upcast(&e_ti.nominal_ty) {
                    self.upcasts
                        .insert((inner_ti.nominal_ty.clone(), e_ti.nominal_ty.clone()));
                    return Ok(r_inner.upcast(e_ti.nominal_ty.clone()));
                }
                return Ok(r_inner);
            }
            if e_ti.category == TypeCategory::Ptr
                && matches!(inner.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR)
            {
                return Ok(RustExpr::null_ptr(false, e_ti.nominal_ty.clone()));
            }
            // A string literal decayed to a pointer: static storage, so
            // the pointer the thunk returns is `'static` (below).
            if e_ti.category == TypeCategory::Ptr && inner.kind() == K::STRING_LITERAL {
                return self.emit_value_thunk(node, e_ti);
            }
            if e_ti.category == TypeCategory::MutRef
                && e_ti.pointee_ty.is_empty()
                && matches!(inner.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR)
            {
                return Ok(RustExpr::null_ptr(true, e_ti.nominal_ty.clone()));
            }
            if !matches!(e_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord)
                && matches!(inner_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord)
            {
                return self.emit_value_thunk(node, e_ti);
            }
            if e_ti.category == TypeCategory::Ptr
                && inner_ti.category == TypeCategory::MutRef
                && inner_ti.pointee_ty.is_empty()
            {
                if inner.kind() == K::UNEXPOSED_EXPR {
                    let ich = expr_children(inner);
                    if ich.len() == 1
                        && classify_type(ich[0].ty()).is_ok_and(|iti| {
                            matches!(
                                iti.category,
                                TypeCategory::Record | TypeCategory::ScopedRecord
                            )
                        })
                    {
                        return self.emit_value_thunk(node, e_ti);
                    }
                }
                let r_inner = self.translate_expr(inner)?;
                let inner_clean = analyzer::strip_implicit(inner);
                let as_const = if let Some(base) = r_inner.strip_no_arg_method("reborrow") {
                    base.clone().method("as_ptr")
                } else if let Some(base) = r_inner.strip_no_arg_method("into_mut") {
                    base.clone().method("into_ptr")
                } else if inner_clean.kind() == K::DECL_REF_EXPR
                    && inner_clean
                        .referenced()
                        .and_then(|rc| self.env.get(&rc.usr()))
                        .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                    && !self.eval_ctx.return_expr
                {
                    r_inner.method("as_ptr")
                } else {
                    r_inner.method("into_ptr")
                };
                // `const Base* p = derived;`: one Clang cast adds the
                // qualifier and names the base.
                if !e_ti.nominal_ty.is_empty()
                    && e_ti.nominal_ty != inner_ti.nominal_ty
                    && !as_const.ends_with_upcast(&e_ti.nominal_ty)
                    && (inner_ti.base_nominals.contains(&e_ti.nominal_ty)
                        || (e_ti.pointee_ty.is_empty()
                            && (e_ti.nominal_ty == "CppType_void" || crate::kernel::is_c_mode())
                            && (!inner_ti.points_to_code || crate::kernel::is_c_mode())))
                {
                    self.upcasts
                        .insert((inner_ti.nominal_ty.clone(), e_ti.nominal_ty.clone()));
                    return Ok(as_const.upcast(e_ti.nominal_ty.clone()));
                }
                return Ok(as_const);
            }
            let e_is_scalar = matches!(
                e_ti.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            );
            let inner_is_scalar = matches!(
                inner_ti.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            );
            if matches!(
                e_ti.category,
                TypeCategory::Int | TypeCategory::Uint | TypeCategory::Float | TypeCategory::Enum
            ) && inner_is_scalar
                && e_ti.rust_scalar_ty != inner_ti.rust_scalar_ty
            {
                let r_inner = self.translate_expr(inner)?;
                return Ok(r_inner.cast_scalar_paren(
                    inner_ti.category == TypeCategory::Bool,
                    e_ti.category,
                    &e_ti.rust_scalar_ty,
                ));
            }
            if e_is_scalar != inner_is_scalar {
                return self.emit_value_thunk(node, e_ti);
            }
            return self.translate_expr(inner);
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_cast_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let ch = expr_children(node);
        if ch.len() == 1 {
            let sub = ch[0];
            let sub_ti = classify_type(sub.ty())?;
            self.register_type(&sub_ti);
            if matches!(
                e_ti.category,
                TypeCategory::Int | TypeCategory::Uint | TypeCategory::Float | TypeCategory::Enum
            ) && matches!(
                sub_ti.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            ) {
                let r_sub = self.translate_expr(sub)?;
                if e_ti.rust_scalar_ty != sub_ti.rust_scalar_ty {
                    return Ok(r_sub.cast_scalar_paren(
                        sub_ti.category == TypeCategory::Bool,
                        e_ti.category,
                        &e_ti.rust_scalar_ty,
                    ));
                }
                return Ok(r_sub);
            }
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_bool_literal(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let toks = self.tu.tokens(node.extent());
        if let Some(first) = toks.first() {
            if first.spelling == "true" {
                return Ok(RustExpr::BoolLit(true));
            }
            if first.spelling == "false" {
                return Ok(RustExpr::BoolLit(false));
            }
        }
        if let Some(val) = node.evaluate() {
            return Ok(RustExpr::BoolLit(match val {
                EvalVal::Int(v) => v != 0,
                EvalVal::Uint(v) => v != 0,
                EvalVal::Float(v) => v != 0.0,
            }));
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_init_list_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let ch = expr_children(node);
        if ch.is_empty() {
            match e_ti.category {
                TypeCategory::Bool => return Ok(RustExpr::BoolLit(false)),
                TypeCategory::Int | TypeCategory::Uint => {
                    return Ok(RustExpr::literal("0")
                        .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                        .paren());
                }
                TypeCategory::Float => {
                    return Ok(RustExpr::literal("0.0")
                        .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                        .paren());
                }
                TypeCategory::Ptr if e_ti.pointee_ty.is_empty() => {
                    return Ok(RustExpr::null_ptr(false, e_ti.nominal_ty.clone()));
                }
                TypeCategory::MutRef if e_ti.pointee_ty.is_empty() => {
                    return Ok(RustExpr::null_ptr(true, e_ti.nominal_ty.clone()));
                }
                _ => {}
            }
        } else if ch.len() == 1
            && matches!(
                e_ti.category,
                TypeCategory::Bool | TypeCategory::Int | TypeCategory::Uint | TypeCategory::Float
            )
        {
            let sub = ch[0];
            let sub_ti = classify_type(sub.ty())?;
            self.register_type(&sub_ti);
            let r_sub = self.translate_expr(sub)?;
            if e_ti.category == TypeCategory::Bool {
                return Ok(r_sub);
            }
            if e_ti.rust_scalar_ty != sub_ti.rust_scalar_ty {
                return Ok(r_sub.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren());
            }
            return Ok(r_sub);
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_integer_literal(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        if !crate::kernel::is_c_mode() {
            let toks = self.tu.tokens(node.extent());
            if let Some(first) = toks.first() {
                // C++14 digit separators become Rust's `_`.
                let raw = first.spelling.trim_end_matches(['u', 'U', 'l', 'L']).replace('\'', "_");
                if raw.starts_with(|c: char| c.is_ascii_digit()) {
                    return Ok(RustExpr::literal(format!("{raw}{}", e_ti.rust_scalar_ty)));
                }
            }
        }
        if let Some(val) = node.evaluate() {
            return match val {
                EvalVal::Int(v) => Ok(RustExpr::literal(v.to_string())
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren()),
                EvalVal::Uint(v) => Ok(RustExpr::literal(format!("{v}u64"))
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren()),
                EvalVal::Float(_) => self.emit_value_thunk(node, e_ti),
            };
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_floating_literal(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let toks = self.tu.tokens(node.extent());
        if let Some(first) = toks.first() {
            let mut raw = first.spelling.trim_end_matches(['f', 'F', 'l', 'L']).replace('\'', "_");
            if raw.starts_with(|c: char| c.is_ascii_digit() || c == '.')
                && !raw.contains(['x', 'X', 'p', 'P'])
            {
                // Rust spells the digits on both sides of the point: `1.f` is
                // `1.0f32` (not a field access), `.5` is `0.5`, `1.e3` is `1.0e3`.
                if raw.starts_with('.') {
                    raw.insert(0, '0');
                }
                if let Some(i) = raw.find('.') {
                    if !raw[i + 1..].starts_with(|c: char| c.is_ascii_digit()) {
                        raw.insert(i + 1, '0');
                    }
                }
                if !raw.contains('.') && !raw.contains('e') && !raw.contains('E') {
                    raw.push_str(".0");
                }
                return Ok(RustExpr::literal(format!("{raw}{}", e_ti.rust_scalar_ty)));
            }
        }
        if let Some(EvalVal::Float(v)) = node.evaluate() {
            if v.is_finite() {
                return Ok(RustExpr::literal(format!("{v:?}"))
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren());
            }
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_cxx_this_expr(&self, e_ti: &TypeInfo) -> Result<RustExpr, String> {
        if !self.env.contains_key("__this__") {
            return Err("CXX_THIS_EXPR in static function".to_string());
        }
        let method = if self.eval_ctx.return_expr {
            if e_ti.category == TypeCategory::MutRef {
                if self.sig.this_is_mut { "into_mut" } else { "reborrow" }
            } else if e_ti.category == TypeCategory::Ptr {
                if self.sig.this_is_mut { "into_ptr" } else { "as_ptr" }
            } else {
                "as_ptr"
            }
        } else if e_ti.category == TypeCategory::MutRef {
            "reborrow"
        } else {
            "as_ptr"
        };
        Ok(RustExpr::ident("__oxid_this").method(method))
    }

    fn translate_decl_ref_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let r = node
            .referenced()
            .ok_or_else(|| format!("Unresolved DECL_REF_EXPR: {}", node.spelling()))?;
        if r.kind() == K::ENUM_CONSTANT_DECL {
            return Ok(RustExpr::literal(format!("{}i64", r.enum_value()))
                .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                .paren());
        }
        let u = r.usr();
        if let Some(b) = self.env.get(&u).cloned() {
            if !b.type_info.pointee_ty.is_empty()
                && matches!(
                    b.type_info.category,
                    TypeCategory::ConstRef | TypeCategory::MutRef | TypeCategory::RvalueRef
                )
                && matches!(
                    e_ti.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                        | TypeCategory::Ptr
                        | TypeCategory::MutRef
                )
            {
                return self.emit_value_thunk(node, e_ti);
            }
            return Ok(RustExpr::ident(b.rust_name));
        }
        if analyzer::is_nonlocal_var_decl(r)
            || matches!(
                r.kind(),
                K::FUNCTION_DECL
                    | K::CXX_METHOD
                    | K::CONVERSION_FUNCTION
                    | K::FUNCTION_TEMPLATE
                    | K::TEMPLATE_NON_TYPE_PARAMETER
            )
        {
            return self.emit_value_thunk(node, e_ti);
        }
        Err(format!("Reference to non-local symbol {} ({:?})", node.spelling(), r.kind()))
    }

    fn translate_unary_op(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let ch = node.children();
        if ch.len() != 1 {
            return Err("Malformed UNARY_OPERATOR".to_string());
        }
        let sub = ch[0];
        let op = node.unary_operator_spelling();
        match op.as_str() {
            "!" => {
                let cond = self.translate_bool_expr(sub)?;
                let neg = cond.not().paren();
                if e_ti.category == TypeCategory::Bool {
                    return Ok(neg);
                }
                Ok(neg.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren())
            }
            "-" => {
                let r_sub = self.translate_expr(sub)?;
                if e_ti.category == TypeCategory::Uint {
                    return Ok(r_sub.paren().method("wrapping_neg"));
                }
                Ok(r_sub.neg().paren())
            }
            "+" => self.translate_expr(sub),
            "~" => {
                let r_sub = self.translate_expr(sub)?;
                if let Ok(sub_ti) = classify_type(sub.ty()) {
                    if sub_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                        return Ok(r_sub
                            .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                            .paren()
                            .not()
                            .paren());
                    }
                }
                Ok(r_sub.not().paren())
            }
            _ => self.emit_value_thunk(node, e_ti),
        }
    }

    fn translate_binary_op(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        let ch = node.children();
        if ch.len() != 2 {
            return Err("Malformed BINARY_OPERATOR".to_string());
        }
        let (lhs, rhs) = (ch[0], ch[1]);
        let op = node.binary_operator_spelling();
        if op.is_empty() {
            return self.emit_value_thunk(node, e_ti);
        }
        if matches!(op.as_str(), "&&" | "||") {
            let r_lhs = self.translate_bool_expr(lhs)?;
            let r_rhs = self.translate_bool_expr(rhs)?;
            let combined = r_lhs.binary(op, r_rhs).paren();
            if e_ti.category == TypeCategory::Bool {
                return Ok(combined);
            }
            return Ok(combined.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren());
        }
        if matches!(
            op.as_str(),
            "+" | "-"
                | "*"
                | "/"
                | "%"
                | "=="
                | "!="
                | "<"
                | "<="
                | ">"
                | ">="
                | "&"
                | "|"
                | "^"
                | "<<"
                | ">>"
        ) {
            let lhs_ti = classify_type(lhs.ty())?;
            let rhs_ti = classify_type(rhs.ty())?;
            let ptr_eq = matches!(op.as_str(), "==" | "!=");
            let lhs_ok = matches!(
                lhs_ti.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            ) || (ptr_eq
                && (lhs_ti.category == TypeCategory::Ptr
                    || (lhs_ti.category == TypeCategory::MutRef && lhs_ti.pointee_ty.is_empty())));
            let rhs_ok = matches!(
                rhs_ti.category,
                TypeCategory::Bool
                    | TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
            ) || (ptr_eq
                && (rhs_ti.category == TypeCategory::Ptr
                    || (rhs_ti.category == TypeCategory::MutRef && rhs_ti.pointee_ty.is_empty())));
            if lhs_ok && rhs_ok {
                let lhs_is_ptr = lhs_ti.category == TypeCategory::Ptr
                    || (lhs_ti.category == TypeCategory::MutRef && lhs_ti.pointee_ty.is_empty());
                let rhs_is_ptr = rhs_ti.category == TypeCategory::Ptr
                    || (rhs_ti.category == TypeCategory::MutRef && rhs_ti.pointee_ty.is_empty());
                if ptr_eq && lhs_is_ptr != rhs_is_ptr {
                    let ptr_expr = if lhs_is_ptr {
                        self.translate_expr(lhs)?
                    } else {
                        self.translate_expr(rhs)?
                    };
                    let cmp_expr = if op == "==" {
                        ptr_expr.method("is_null").paren()
                    } else {
                        ptr_expr.method("is_null").not().paren()
                    };
                    if e_ti.category != TypeCategory::Bool {
                        return Ok(cmp_expr.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren());
                    }
                    return Ok(cmp_expr);
                }
                let mut r_lhs = self.translate_expr(lhs)?;
                let mut r_rhs = self.translate_expr(rhs)?;
                if !lhs_is_ptr
                    && !rhs_is_ptr
                    && (lhs_ti.rust_scalar_ty != rhs_ti.rust_scalar_ty
                        || (!matches!(
                            op.as_str(),
                            "==" | "!=" | "<" | "<=" | ">" | ">=" | "<<" | ">>"
                        ) && lhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty))
                {
                    if matches!(op.as_str(), "<<" | ">>") {
                        if lhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                            r_lhs = r_lhs.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren();
                        }
                        r_rhs = r_rhs.cast(RustType::scalar("u32")).paren();
                    } else if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
                        if rhs_ti.category == TypeCategory::Bool
                            && lhs_ti.category == TypeCategory::Float
                        {
                            r_rhs = r_rhs.cast_scalar_paren(
                                true,
                                lhs_ti.category,
                                &lhs_ti.rust_scalar_ty,
                            );
                        } else if lhs_ti.category == TypeCategory::Bool
                            && rhs_ti.category == TypeCategory::Float
                        {
                            r_lhs = r_lhs.cast_scalar_paren(
                                true,
                                rhs_ti.category,
                                &rhs_ti.rust_scalar_ty,
                            );
                        } else {
                            r_rhs = r_rhs.cast(RustType::scalar(&lhs_ti.rust_scalar_ty)).paren();
                        }
                    } else {
                        if lhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                            r_lhs = r_lhs.cast_scalar_paren(
                                lhs_ti.category == TypeCategory::Bool,
                                e_ti.category,
                                &e_ti.rust_scalar_ty,
                            );
                        }
                        if rhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                            r_rhs = r_rhs.cast_scalar_paren(
                                rhs_ti.category == TypeCategory::Bool,
                                e_ti.category,
                                &e_ti.rust_scalar_ty,
                            );
                        }
                    }
                }
                let combined = if !matches!(op.as_str(), "<<" | ">>")
                    && !r_lhs.is_borrow_free_value()
                    && !r_rhs.is_borrow_free_value()
                    && (Self::expr_may_mutate(lhs, &r_lhs) || Self::expr_may_mutate(rhs, &r_rhs))
                    && !r_lhs.references_ident("__oxid_guard_tmp")
                    && !r_rhs.references_ident("__oxid_guard_tmp")
                {
                    RustExpr::eval_bindings(
                        vec![
                            ("__oxid_lhs".to_string(), r_lhs),
                            ("__oxid_rhs".to_string(), r_rhs),
                        ],
                        RustExpr::ident("__oxid_lhs")
                            .binary(op.clone(), RustExpr::ident("__oxid_rhs"))
                            .paren(),
                        true,
                    )
                } else {
                    r_lhs.binary(op.clone(), r_rhs).paren()
                };
                if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                    && e_ti.category != TypeCategory::Bool
                {
                    return Ok(combined.cast(RustType::scalar(&e_ti.rust_scalar_ty)).paren());
                }
                return Ok(combined);
            }
        }
        self.emit_value_thunk(node, e_ti)
    }

    fn translate_conditional_op(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        if matches!(e_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord) {
            return self.emit_value_thunk(node, e_ti);
        }
        let ch = node.children();
        if ch.len() != 3 {
            return Err("Malformed CONDITIONAL_OPERATOR".to_string());
        }
        let r_cond = self.with_eval_ctx(self.eval_ctx.with_return_expr(false), |this| {
            this.translate_bool_expr(ch[0])
        })?;
        let mut r_then = self.translate_expr(ch[1])?;
        let mut r_else = self.translate_expr(ch[2])?;
        if matches!(
            e_ti.category,
            TypeCategory::Int | TypeCategory::Uint | TypeCategory::Float | TypeCategory::Enum
        ) {
            if let Ok(t1) = classify_type(ch[1].ty()) {
                if matches!(
                    t1.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && t1.rust_scalar_ty != e_ti.rust_scalar_ty
                {
                    r_then = r_then.cast_scalar_paren(
                        t1.category == TypeCategory::Bool,
                        e_ti.category,
                        &e_ti.rust_scalar_ty,
                    );
                }
            }
            if let Ok(t2) = classify_type(ch[2].ty()) {
                if matches!(
                    t2.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && t2.rust_scalar_ty != e_ti.rust_scalar_ty
                {
                    r_else = r_else.cast_scalar_paren(
                        t2.category == TypeCategory::Bool,
                        e_ti.category,
                        &e_ti.rust_scalar_ty,
                    );
                }
            }
        }
        Ok(RustExpr::IfExpr {
            cond: Box::new(r_cond),
            then_expr: Box::new(r_then),
            else_expr: Box::new(r_else),
        }
        .paren())
    }

    fn translate_call_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        if self.is_math_builtin_call(node) {
            let arg = self.call_arguments(node)[0];
            let mut r_arg = self.translate_expr(arg)?;
            let arg_ti = classify_type(arg.ty())?;
            let r = node.referenced().unwrap();
            let m = math_builtin_method(&r.spelling()).unwrap();
            if e_ti.category == TypeCategory::Int && m == "abs" {
                return Ok(r_arg
                    .paren()
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren()
                    .method("wrapping_abs"));
            }
            if e_ti.category == TypeCategory::Uint && m == "abs" {
                return Ok(r_arg
                    .paren()
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren());
            }
            if e_ti.category == TypeCategory::Float {
                if arg_ti.category == TypeCategory::Bool {
                    r_arg = r_arg.cast(RustType::scalar("u8")).paren();
                }
                return Ok(r_arg
                    .paren()
                    .cast(RustType::scalar(&e_ti.rust_scalar_ty))
                    .paren()
                    .method(m));
            }
            return self.emit_value_thunk(node, e_ti);
        }

        if self.is_direct_oxidized_call(node) {
            return self.translate_direct_oxidized_call(node);
        }

        self.emit_value_thunk(node, e_ti)
    }

    fn translate_direct_oxidized_call(&mut self, node: Cursor<'tu>) -> Result<RustExpr, String> {
        if let Some(callee_name) = self.weak_resolution_across_call(node) {
            return Err(format!("reentrancy:weak_resolution_across_call:{callee_name}"));
        }
        let r = node.referenced().unwrap();
        let target_sig = self.sig_by_usr[&r.usr()].clone();
        let mut r_args: Vec<RustExpr> = Vec::new();
        if target_sig.has_this {
            let (recv_opt, recv_nom) = self
                .direct_oxidized_receiver_expr(node, &target_sig)
                .ok_or_else(|| "Invalid direct oxidized receiver".to_string())?;
            let recv_raw = recv_opt.ok_or_else(|| "Invalid direct oxidized receiver".to_string())?;
            let recv_base = recv_raw.receiver_ident().unwrap_or("").to_string();
            if self.eval_ctx.local_ref_init {
                if recv_base == "__oxid_this" {
                    self.has_aliased_local_ref = true;
                    self.borrowed_source_rust_names.insert("__oxid_this".to_string());
                } else if !recv_base.is_empty() {
                    self.borrowed_source_rust_names.insert(recv_base.clone());
                    for b in self.env.values() {
                        if b.rust_name == recv_base && !b.usr.is_empty() {
                            self.aliased_ref_binding_usrs.insert(b.usr.clone());
                        }
                    }
                }
            }
            let mut recv_wrapped = if recv_raw.ends_with_no_arg_method("reborrow") {
                self.wrap_with_same_type_aliases(&recv_base, &recv_nom, recv_raw)
            } else {
                recv_raw
            };
            if !recv_nom.is_empty() && recv_nom != target_sig.this_nominal {
                self.upcasts.insert((recv_nom, target_sig.this_nominal.clone()));
                recv_wrapped = recv_wrapped.upcast(target_sig.this_nominal.clone());
            }
            r_args.push(recv_wrapped);
        }
        let raw_args = self.call_arguments(node);
        if raw_args.len() != target_sig.param_infos.len() {
            return Err(format!("Argument count mismatch calling {}", target_sig.qname));
        }
        if target_sig.const_view_result {
            analyzer::note_assumption(format!("const_view_use:{}", target_sig.qname));
        }
        let mut effective_args: Vec<Cursor<'tu>> = Vec::with_capacity(raw_args.len());
        for (i, (arg_node, (_, param_ti))) in
            raw_args.iter().zip(target_sig.param_infos.iter()).enumerate()
        {
            let (arg_expr, eff) =
                self.translate_direct_call_arg(*arg_node, i, r, &target_sig, param_ti)?;
            r_args.push(arg_expr);
            effective_args.push(eff);
        }
        // A callee that requires a lock held receives the caller's
        // guard of it, for the call's duration. The guard is of a
        // lock member of `this`; a callee on another object needs
        // that object's lock, which no guard here is.
        let val_start = usize::from(target_sig.has_this);
        let num_val_args = raw_args.len();
        for lock in &target_sig.locks_required {
            let same_this = !target_sig.has_this
                || r_args.first().and_then(RustExpr::receiver_ident) == Some("__oxid_this");
            if !same_this {
                return Err(format!(
                    "thread_safety:call_requires_lock_of_other_object:{}:{lock}",
                    target_sig.qname
                ));
            }
            if self.is_lock_untracked(lock) {
                return Err(format!(
                    "thread_safety:lock_state_not_tracked:{}:{lock}",
                    target_sig.qname
                ));
            }
            let Some(guard) = self.active_lock_guard(lock) else {
                return Err(format!(
                    "thread_safety:call_without_required_lock:{}:{lock}",
                    target_sig.qname
                ));
            };
            analyzer::note_assumption(format!("check:lock_passed({}:{lock})", target_sig.qname));
            r_args.push(RustExpr::ident(guard.to_string()).method("held_section"));
        }
        if num_val_args > 0 {
            let val_args = &r_args[val_start..val_start + num_val_args];
            let is_owned_param = |idx: usize| {
                let param_ti = &target_sig.param_infos[idx].1;
                !matches!(
                    param_ti.category,
                    TypeCategory::MutRef
                        | TypeCategory::ConstRef
                        | TypeCategory::Ptr
                        | TypeCategory::ScopedRecord
                ) && param_ti.pointee_ty.is_empty()
                    && !param_ti.is_borrowed_view
            };
            let is_hoistable = |idx: usize, a: &RustExpr| {
                if a.is_borrow_free_value()
                    || a.references_ident("__oxid_guard_tmp")
                    || Self::expr_has_guard_temp(effective_args[idx])
                {
                    return false;
                }
                is_owned_param(idx)
                    || !Self::expr_is_pure_read_projection(effective_args[idx], &HashSet::new())
            };
            let recv_base = if target_sig.has_this && target_sig.this_is_mut {
                r_args[0].receiver_ident().unwrap_or("")
            } else {
                ""
            };
            let hoistable: Vec<(usize, &RustExpr)> = val_args
                .iter()
                .enumerate()
                .filter(|(idx, a)| is_hoistable(*idx, a))
                .collect();
            let needs_recv_hoist = !recv_base.is_empty()
                && hoistable
                    .iter()
                    .any(|(idx, a)| is_owned_param(*idx) && a.references_ident(recv_base));
            let any_mutates = hoistable
                .iter()
                .any(|(idx, a)| Self::expr_may_mutate(effective_args[*idx], a));
            let needs_order_check = hoistable.len() >= 2 && any_mutates;
            if needs_recv_hoist || needs_order_check {
                let mut bindings: Vec<(String, RustExpr)> = Vec::new();
                let mut call_args = r_args[..val_start].to_vec();
                for (idx, a) in val_args.iter().enumerate() {
                    if is_hoistable(idx, a) {
                        let tmp = format!("__oxid_arg_{idx}");
                        bindings.push((tmp.clone(), a.clone()));
                        call_args.push(RustExpr::ident(tmp));
                    } else {
                        call_args.push(a.clone());
                    }
                }
                if !bindings.is_empty() {
                    call_args.extend(r_args[val_start + num_val_args..].iter().cloned());
                    return Ok(RustExpr::eval_bindings(
                        bindings,
                        RustExpr::call(target_sig.rust_symbol, call_args),
                        any_mutates,
                    ));
                }
            }
        }
        Ok(RustExpr::call(target_sig.rust_symbol, r_args))
    }

    fn expr_may_mutate(cpp_expr: Cursor<'tu>, rust_expr: &RustExpr) -> bool {
        rust_expr.has_mut_borrow()
            && !Self::expr_is_pure_read_projection(cpp_expr, &HashSet::new())
    }

    fn expr_has_guard_temp(expr: Cursor<'tu>) -> bool {
        let is_guard_ty = |t| {
            analyzer::is_guard_type(t)
                || analyzer::type_has_attr(t, "rust::lock_guard")
                || analyzer::type_has_attr(t, "rust::lock_release")
        };
        walk_without_lambda_bodies(expr).into_iter().any(|n| {
            if !is_guard_ty(n.ty()) {
                return false;
            }
            match n.kind() {
                K::CALL_EXPR
                | K::CXX_TEMPORARY_OBJECT_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR
                | K::INIT_LIST_EXPR
                | K::COMPOUND_LITERAL_EXPR => true,
                K::UNEXPOSED_EXPR => !is_guard_ty(analyzer::strip_implicit(n).ty()),
                K::CXX_STATIC_CAST_EXPR | K::CSTYLE_CAST_EXPR => {
                    expr_children(n).first().is_some_and(|c| !is_guard_ty(c.ty()))
                }
                _ => false,
            }
        })
    }

    fn translate_direct_call_arg(
        &mut self,
        arg_node: Cursor<'tu>,
        i: usize,
        callee: Cursor<'tu>,
        target_sig: &OxidizedFuncSig<'tu>,
        param_ti: &TypeInfo,
    ) -> Result<(RustExpr, Cursor<'tu>), String> {
        // An argument the caller did not write is the callee
        // declaration's default, an expression of its own.
        let default_arg = (arg_node.kind() == K::UNEXPOSED_EXPR
            && arg_node.children().is_empty()
            && arg_node.extent().start_offset == arg_node.extent().end_offset)
            .then(|| {
                target_sig.cursor.canonical().arguments().get(i).and_then(|p| {
                    p.children()
                        .into_iter()
                        .filter(|c| {
                            !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                                && !c.kind().is_attribute()
                        })
                        .last()
                })
            })
            .flatten();
        let arg_clean = analyzer::strip_implicit(arg_node);
        let direct_ref_binding = (default_arg.is_none()
            && !param_ti.pointee_ty.is_empty()
            && matches!(param_ti.category, TypeCategory::ConstRef | TypeCategory::MutRef)
            && arg_clean.kind() == K::DECL_REF_EXPR)
            .then(|| arg_clean.referenced().and_then(|rc| self.env.get(&rc.usr())))
            .flatten()
            .filter(|b| {
                !b.type_info.pointee_ty.is_empty()
                    && matches!(
                        b.type_info.category,
                        TypeCategory::ConstRef | TypeCategory::MutRef
                    )
                    && (b.type_info.nominal_ty == param_ti.nominal_ty
                        || b.type_info.base_nominals.contains(&param_ti.nominal_ty))
            })
            .map(|b| b.rust_name.clone());
        let r_arg = match (default_arg, direct_ref_binding) {
            (Some(d), _) => self.translate_expr(d)?,
            (None, Some(ref_name)) => RustExpr::ident(ref_name),
            (None, None) => self.translate_expr(arg_node)?,
        };
        let mut out_arg = if param_ti.category == TypeCategory::MutRef {
            let base_arg = r_arg
                .strip_no_arg_method("as_ptr")
                .or_else(|| r_arg.strip_no_arg_method("as_const"))
                .unwrap_or(&r_arg);
            if base_arg.ends_with_no_arg_method("into_mut") {
                base_arg.clone()
            } else if let Some(rb_base) = base_arg.strip_no_arg_method("reborrow") {
                let rb_name = rb_base.to_string();
                self.wrap_with_same_type_aliases(&rb_name, &param_ti.nominal_ty, base_arg.clone())
            } else {
                let already_mut_rval = (self.is_direct_oxidized_call(arg_clean)
                    && arg_clean
                        .referenced()
                        .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                        .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef))
                    || base_arg.is_mut_null()
                    || base_arg.ends_with_no_arg_method("as_mut")
                    || (base_arg.contains_thunk_call()
                        && classify_type(arg_node.ty())
                            .is_ok_and(|t| t.category == TypeCategory::MutRef));
                let is_mut_decl_in_ret = (self.eval_ctx.return_expr
                    || crate::kernel::dealloc_arg_index(&callee.spelling())
                        .is_some_and(|(idx, _)| idx == i))
                    && arg_clean.kind() == K::DECL_REF_EXPR
                    && arg_clean
                        .referenced()
                        .and_then(|rc| self.env.get(&rc.usr()))
                        .is_some_and(|b| b.type_info.category == TypeCategory::MutRef);
                let is_scoped_or_owned_decl = (arg_clean.kind() == K::DECL_REF_EXPR
                    && arg_clean
                        .referenced()
                        .and_then(|rc| self.env.get(&rc.usr()))
                        .is_some_and(|b| {
                            matches!(
                                b.type_info.category,
                                TypeCategory::ScopedRecord
                                    | TypeCategory::Record
                                    | TypeCategory::RvalueRef
                            )
                        }))
                    || (!base_arg.ends_with_no_arg_method("reborrow")
                        && !base_arg.ends_with_no_arg_method("into_mut")
                        && classify_type(arg_node.ty()).is_ok_and(|t| {
                            matches!(
                                t.category,
                                TypeCategory::Record
                                    | TypeCategory::ScopedRecord
                                    | TypeCategory::RvalueRef
                            )
                        }));
                if already_mut_rval {
                    base_arg.clone()
                } else if is_mut_decl_in_ret {
                    base_arg.clone().method("into_mut")
                } else {
                    let base_name = base_arg.to_string();
                    let reborrow_expr = if is_scoped_or_owned_decl {
                        base_arg.clone().method("as_mut")
                    } else {
                        base_arg.clone().method("reborrow")
                    };
                    self.wrap_with_same_type_aliases(&base_name, &param_ti.nominal_ty, reborrow_expr)
                }
            }
        } else if param_ti.category == TypeCategory::ConstRef {
            let base_arg = r_arg
                .strip_no_arg_method("as_ptr")
                .or_else(|| r_arg.strip_no_arg_method("reborrow"))
                .unwrap_or(&r_arg);
            if base_arg.ends_with_no_arg_method("as_const")
                || base_arg.ends_with_no_arg_method("into_const")
                || base_arg.ends_with_no_arg_method("as_ref")
            {
                base_arg.clone()
            } else {
                let decl_cat = (arg_clean.kind() == K::DECL_REF_EXPR)
                    .then(|| arg_clean.referenced())
                    .flatten()
                    .and_then(|rc| self.env.get(&rc.usr()))
                    .map(|b| b.type_info.category);
                if decl_cat == Some(TypeCategory::MutRef) {
                    base_arg.clone().method("as_const")
                } else if matches!(
                    decl_cat,
                    Some(
                        TypeCategory::ScopedRecord | TypeCategory::Record | TypeCategory::RvalueRef
                    )
                ) {
                    base_arg.clone().method("as_ref")
                } else {
                    r_arg
                }
            }
        } else if param_ti.category == TypeCategory::Ptr {
            if r_arg.ends_with_no_arg_method("into_ptr") || r_arg.ends_with_no_arg_method("as_ptr") {
                r_arg
            } else if self.is_direct_oxidized_call(arg_clean)
                && arg_clean
                    .referenced()
                    .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                    .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef)
            {
                r_arg.method("into_ptr")
            } else if arg_clean.kind() == K::DECL_REF_EXPR
                && arg_clean
                    .referenced()
                    .and_then(|rc| self.env.get(&rc.usr()))
                    .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
            {
                if self.eval_ctx.return_expr {
                    r_arg.method("into_ptr")
                } else {
                    r_arg.method("as_ptr")
                }
            } else {
                r_arg
            }
        } else if crate::kernel::is_c_mode()
            && matches!(
                param_ti.category,
                TypeCategory::Int | TypeCategory::Uint | TypeCategory::Float | TypeCategory::Enum
            )
        {
            if let Ok(arg_ti) = classify_type(arg_node.ty()) {
                if matches!(
                    arg_ti.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && arg_ti.rust_scalar_ty != param_ti.rust_scalar_ty
                {
                    r_arg.cast(RustType::scalar(&param_ti.rust_scalar_ty)).paren()
                } else {
                    r_arg
                }
            } else {
                r_arg
            }
        } else {
            r_arg
        };
        if matches!(
            param_ti.category,
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
        ) && !param_ti.nominal_ty.is_empty()
            && default_arg.is_none()
        {
            let arg_nom_bases: Option<(String, BTreeSet<String>, bool)> = if arg_clean.kind()
                == K::DECL_REF_EXPR
                && !out_arg.contains_thunk_call()
            {
                arg_clean
                    .referenced()
                    .and_then(|rc| self.env.get(&rc.usr()))
                    .map(|b| {
                        (
                            b.type_info.nominal_ty.clone(),
                            b.type_info.base_nominals.clone(),
                            b.type_info.points_to_code,
                        )
                    })
                    .or_else(|| {
                        classify_type(arg_node.ty())
                            .ok()
                            .map(|t| (t.nominal_ty, t.base_nominals, t.points_to_code))
                    })
            } else if arg_clean.kind() == K::CXX_THIS_EXPR {
                Some((self.sig.this_nominal.clone(), self.sig.this_base_nominals.clone(), false))
            } else if self.is_direct_oxidized_call(arg_clean) {
                arg_clean.referenced().and_then(|rc| self.sig_by_usr.get(&rc.usr())).map(|s| {
                    (
                        s.ret_info.nominal_ty.clone(),
                        s.ret_info.base_nominals.clone(),
                        s.ret_info.points_to_code,
                    )
                })
            } else {
                classify_type(arg_node.ty())
                    .ok()
                    .map(|t| (t.nominal_ty, t.base_nominals, t.points_to_code))
            };
            if let Some((arg_nom, arg_bases, pts_code)) = arg_nom_bases {
                if !arg_nom.is_empty()
                    && arg_nom != param_ti.nominal_ty
                    && !out_arg.ends_with_upcast(&param_ti.nominal_ty)
                    && (arg_bases.contains(&param_ti.nominal_ty)
                        || (param_ti.pointee_ty.is_empty()
                            && ((matches!(
                                param_ti.category,
                                TypeCategory::Ptr | TypeCategory::MutRef
                            ) && param_ti.nominal_ty == "CppType_void"
                                && (!pts_code || crate::kernel::is_c_mode()))
                                || (crate::kernel::is_c_mode()
                                    && matches!(
                                        param_ti.category,
                                        TypeCategory::Ptr | TypeCategory::MutRef
                                    )))))
                {
                    self.upcasts.insert((arg_nom, param_ti.nominal_ty.clone()));
                    out_arg = out_arg.upcast(param_ti.nominal_ty.clone());
                }
            }
        }
        Ok((out_arg, default_arg.unwrap_or(arg_node)))
    }

    pub(super) fn is_do_while_zero(&self, stmt: Cursor<'tu>) -> bool {
        if stmt.kind() != K::DO_STMT {
            return false;
        }
        let ch = stmt.children();
        let Some(&raw_cond) = ch.get(1) else {
            return false;
        };
        matches!(
            raw_cond.evaluate(),
            Some(crate::clang_sys::EvalVal::Int(0) | crate::clang_sys::EvalVal::Uint(0))
        )
    }

    pub(super) fn stmt_expr_needs_block_lowering(&self, node: Cursor<'tu>) -> bool {
        if Self::has_unscoped_break_or_continue(node) {
            return true;
        }
        let nodes = walk_without_lambda_bodies(node);
        let mut internal_label_keys: HashMap<CursorKey, usize> = HashMap::new();
        let mut internal_label_names: HashMap<String, usize> = HashMap::new();
        for (idx, c) in nodes.iter().enumerate() {
            if c.kind() == K::LABEL_STMT {
                internal_label_keys.insert(c.key(), idx);
                let mut sp = sanitize_ident(&c.spelling());
                if sp.is_empty() {
                    if let Some(t0) = self.tu.tokens(c.extent()).first() {
                        sp = sanitize_ident(&t0.spelling);
                    }
                }
                if !sp.is_empty() {
                    internal_label_names.insert(sp, idx);
                }
            }
        }
        let nk = node.key();
        for (idx, &c) in nodes.iter().enumerate() {
            if c.key() == nk {
                continue;
            }
            match c.kind() {
                K::RETURN_STMT
                | K::INDIRECT_GOTO_STMT
                | K::WHILE_STMT
                | K::CXX_FOR_RANGE_STMT => return true,
                K::FOR_STMT => {
                    let fch = c.children();
                    let is_sp = fch.split_last().is_some_and(|(&b, ps)| {
                        ps.last()
                            .is_some_and(|&inc| self.is_single_pass_for_inc_goto(inc, b))
                    });
                    if !is_sp {
                        return true;
                    }
                }
                K::DO_STMT if !self.is_do_while_zero(c) => return true,
                K::GOTO_STMT => {
                    let ref_target = c.referenced().or_else(|| {
                        c.children().into_iter().find_map(|ch| ch.referenced())
                    });
                    let is_internal_fwd = ref_target
                        .and_then(|r| internal_label_keys.get(&r.key()).copied())
                        .or_else(|| {
                            self.goto_target_label(c)
                                .and_then(|lbl| internal_label_names.get(&lbl).copied())
                        })
                        .is_some_and(|lbl_idx| idx < lbl_idx);
                    if !is_internal_fwd {
                        return true;
                    }
                }
                K::VAR_DECL
                    if analyzer::type_has_attr(c.ty(), "rust::lock_guard")
                        || analyzer::type_has_attr(c.ty(), "rust::lock_release")
                        || analyzer::type_has_attr(c.ty(), "rust::join_on_drop") =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    pub(super) fn translate_stmt_expr_stmt(
        &mut self,
        node: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let Some(comp) = node.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) else {
            return Err("Malformed STMT_EXPR".to_string());
        };
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let prev_goto_targets = std::mem::take(&mut self.goto_targets);
        let prev_bwd_flags = std::mem::take(&mut self.bwd_jump_flags);
        let prev_hoisted = std::mem::take(&mut self.hoisted_vars);
        let prev_labeled_depth = std::mem::replace(&mut self.labeled_block_depth, 0);
        let body_res = self.translate_compound(comp);
        self.labeled_block_depth = prev_labeled_depth;
        self.hoisted_vars = prev_hoisted;
        self.bwd_jump_flags = prev_bwd_flags;
        self.goto_targets = prev_goto_targets;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        Ok(vec![RustStmt::Block(body_res?)])
    }

    pub(super) fn translate_stmt_expr_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<RustExpr, String> {
        if e_ti.category == TypeCategory::Void {
            let stmts = self.translate_stmt_expr_stmt(node)?;
            return Ok(RustExpr::BlockExpr { prefix: stmts, tail: None, base_indent: 1 });
        }
        if matches!(e_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord) {
            return Err("Record value statement expression with control flow".to_string());
        }
        let Some(comp) = node.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) else {
            return Err("Malformed STMT_EXPR".to_string());
        };
        if walk_without_lambda_bodies(comp)
            .into_iter()
            .any(|c| matches!(c.kind(), K::GOTO_STMT | K::LABEL_STMT | K::INDIRECT_GOTO_STMT))
        {
            return Err("goto inside value statement expression".to_string());
        }
        let stmts = comp.children();
        let Some((&last_stmt, prefix_stmts)) = stmts.split_last() else {
            return Err("Empty value STMT_EXPR".to_string());
        };
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let prev_goto_targets = std::mem::take(&mut self.goto_targets);
        let prev_labeled_depth = std::mem::replace(&mut self.labeled_block_depth, 0);
        let res: Result<RustExpr, String> = (|| {
            let mut prefix = Vec::new();
            for &s in prefix_stmts {
                prefix.extend(self.translate_stmt(s)?);
            }
            let tail = if e_ti.category == TypeCategory::Bool {
                self.translate_bool_expr(last_stmt)?
            } else {
                self.translate_expr(last_stmt)?
            };
            Ok(RustExpr::BlockExpr { prefix, tail: Some(Box::new(tail)), base_indent: 1 })
        })();
        self.labeled_block_depth = prev_labeled_depth;
        self.goto_targets = prev_goto_targets;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        res
    }

    pub(super) fn refs_stmt_expr_local(&self, root: Cursor<'tu>, sub: Cursor<'tu>) -> bool {
        let mut stmt_expr_usrs: HashSet<String> = HashSet::new();
        for c in walk_without_lambda_bodies(root) {
            if c.kind() == K::STMT_EXPR {
                for inner in walk_without_lambda_bodies(c) {
                    if inner.kind() == K::VAR_DECL {
                        let u = inner.usr();
                        if !u.is_empty() && !self.env.contains_key(&u) {
                            stmt_expr_usrs.insert(u);
                        }
                    }
                }
            }
        }
        if stmt_expr_usrs.is_empty() {
            return false;
        }
        sub.walk().into_iter().any(|c| {
            c.kind() == K::DECL_REF_EXPR
                && c.referenced()
                    .is_some_and(|r| stmt_expr_usrs.contains(&r.usr()))
        })
    }

    pub(super) fn has_external_call_outside(
        &self,
        root: Cursor<'tu>,
        sub_keys: &HashSet<CursorKey>,
    ) -> bool {
        root.walk().into_iter().any(|c| {
            !sub_keys.contains(&c.key())
                && c.kind() == K::CALL_EXPR
                && analyzer::classify_call(c, self.sig.owner, self.fx).is_some()
        })
    }

    pub(super) fn proper_subtree_has_external_call(&self, node: Cursor<'tu>) -> bool {
        let nk = node.key();
        node.walk().into_iter().any(|c| {
            c.key() != nk
                && c.kind() == K::CALL_EXPR
                && analyzer::classify_call(c, self.sig.owner, self.fx).is_some()
        })
    }

}
