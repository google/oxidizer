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


//! Statement, control-flow, declaration, structured-binding, and range-for
//! lowering into safe Rust.

use super::*;

enum CompoundItem<'t> {
    None,
    Stmt(Cursor<'t>),
    UncondJump(String),
    IfCondJump {
        cond: Cursor<'t>,
        negate: bool,
        else_stmt: Option<Cursor<'t>>,
        target_label: String,
    },
}

#[derive(Clone)]
struct GotoInterval {
    label: String,
    is_bwd: bool,
    start: usize,
    end: usize,
    is_mixed_outer: bool,
}

struct ActiveGotoBlock {
    label: String,
    is_bwd: bool,
    end: usize,
    is_mixed_outer: bool,
}

fn direct_block_declares_local_var(s: Cursor<'_>) -> bool {
    let stmts = if s.kind() == K::COMPOUND_STMT { s.children() } else { vec![s] };
    stmts.into_iter().any(|ch| {
        if ch.kind() == K::DECL_STMT {
            ch.children().into_iter().any(|d| {
                d.kind() == K::VAR_DECL
                    && d.storage_class() != StorageClass::STATIC
                    && !d.is_thread_local()
            })
        } else {
            ch.kind() == K::VAR_DECL
                && ch.storage_class() != StorageClass::STATIC
                && !ch.is_thread_local()
        }
    })
}

fn push_stmt_children<'tu>(
    stmt: Cursor<'tu>,
    out: &mut Vec<(Vec<(String, u32)>, CompoundItem<'tu>)>,
) {
    if stmt.kind() == K::COMPOUND_STMT {
        for sub_c in stmt.children() {
            out.push((Vec::new(), CompoundItem::Stmt(sub_c)));
        }
    } else {
        out.push((Vec::new(), CompoundItem::Stmt(stmt)));
    }
}

fn widen_goto_intervals(ivs: &mut Vec<GotoInterval>, mixed: &mut BTreeSet<String>) {
    loop {
        let mut changed = false;
        let mut newly_promoted = Vec::new();
        for i in 0..ivs.len() {
            let GotoInterval {
                label: lbl_i,
                is_bwd: is_bwd_i,
                start: mut s1,
                end: e1,
                is_mixed_outer: is_mixed_i,
            } = ivs[i].clone();
            let mut min_s2 = s1;
            for j in 0..ivs.len() {
                if i == j {
                    continue;
                }
                let (s2, e2) = (ivs[j].start, ivs[j].end);
                if s2 < min_s2 && s1 < e2 && e2 <= e1 {
                    min_s2 = s2;
                }
            }
            if min_s2 < s1 {
                if is_bwd_i && !is_mixed_i {
                    mixed.insert(lbl_i.clone());
                    ivs[i].start = min_s2;
                    ivs[i].is_mixed_outer = true;
                    newly_promoted.push(GotoInterval {
                        label: lbl_i,
                        is_bwd: false,
                        start: min_s2,
                        end: s1,
                        is_mixed_outer: false,
                    });
                    changed = true;
                } else {
                    s1 = min_s2;
                    ivs[i].start = s1;
                    changed = true;
                    for iv in ivs.iter_mut() {
                        if iv.label == lbl_i && iv.start > s1 {
                            iv.start = s1;
                            changed = true;
                        }
                    }
                }
            }
        }
        ivs.extend(newly_promoted);
        if !changed {
            break;
        }
    }
}

impl<'a, 'tu> FunctionTranslator<'a, 'tu> {
    pub(super) fn unique_local_name(&self, raw_spelling: &str, usr: &str) -> String {
        if !usr.is_empty() {
            if let Some(existing) = self.env.get(usr) {
                return existing.rust_name.clone();
            }
        }
        let base = sanitize_local_ident(raw_spelling);
        if !self.env.values().any(|b| b.rust_name == base && (usr.is_empty() || b.usr != usr)) {
            return base;
        }
        let mut idx = 2usize;
        loop {
            let cand = format!("{base}__{idx}");
            if !self.env.values().any(|b| b.rust_name == cand && (usr.is_empty() || b.usr != usr)) {
                return cand;
            }
            idx += 1;
        }
    }

    pub(super) fn alloc_loop_label(&mut self) -> String {
        let id = self.next_loop_id;
        self.next_loop_id += 1;
        format!("__oxid_lp_{id}")
    }

    pub(super) fn needs_loop_label(&self, stmt: Cursor<'tu>) -> bool {
        self.labeled_block_depth > 0
            || walk_stmt_without_expr_blocks(stmt)
                .into_iter()
                .any(|n| matches!(n.kind(), K::LABEL_STMT | K::GOTO_STMT))
    }

    pub(super) fn emit_goto_jump(&self, lbl: &str, jump_offset: u32) -> Result<Vec<RustStmt>, String> {
        let Some(&(is_backward, lbl_offset)) = self.goto_targets.get(lbl) else {
            return Err(format!("Unsupported goto target {lbl}"));
        };
        if self.bwd_jump_flags.contains(lbl) {
            if jump_offset >= lbl_offset && is_backward {
                return Ok(vec![RustStmt::InlineBlock(vec![
                    InlineStmt::AssignBool { lhs: format!("__oxid_jmp_{lbl}"), value: true },
                    InlineStmt::Continue { label: Some(format!("__oxid_bwd_{lbl}")) },
                ])]);
            }
            return Ok(vec![RustStmt::Break { label: Some(format!("__oxid_lbl_{lbl}")) }]);
        }
        let label = Some(format!("__oxid_lbl_{lbl}"));
        Ok(vec![if is_backward {
            RustStmt::Continue { label }
        } else {
            RustStmt::Break { label }
        }])
    }

    pub(super) fn translate(mut self) -> Result<TranslatedFunction, String> {
        let body = get_body(self.fn_cursor).ok_or_else(|| "Missing function body".to_string())?;
        for n in walk_without_lambda_bodies(body) {
            if n.kind() != K::CALL_EXPR {
                continue;
            }
            if let Some(callee) = n.referenced() {
                analyzer::check_requires_placement(callee)
                    .map_err(|e| format!("contract_error:{e}"))?;
                // A `rust::returns` on a callee is checked for its placement
                // at every call, used or not.
                analyzer::without_notes(|| analyzer::returns_contract(callee))
                    .map_err(|e| format!("contract_error:{e}"))?;
            }
        }
        // Walk lambda bodies too so synchronous lambdas (`[&]() { mu_.Release(); }()`)
        // and lambda init-captures cannot bypass lock-state tracking.
        let mut lock_visited = HashSet::new();
        for n in body.walk() {
            if n.kind() == K::LAMBDA_EXPR {
                if analyzer::lambda_has_nontrivial_init_capture(n) {
                    self.all_locks_untracked = true;
                }
                continue;
            }
            if matches!(n.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR) {
                for transition in analyzer::init_list_passes_non_const_lock(n, self.sig.owner) {
                    match transition {
                        analyzer::ManualLockTransition::Field(lock) => {
                            self.lock_untracked.insert(lock);
                        }
                        analyzer::ManualLockTransition::Unresolved => {
                            self.all_locks_untracked = true;
                        }
                    }
                }
            }
            if !self.all_locks_untracked
                && analyzer::without_notes(|| {
                    analyzer::node_type_has_manual_lock_transition(
                        n,
                        &self.parents,
                        &self.fx.manual_lock_fns,
                        &self.fx.clean_lock_keys,
                        &mut lock_visited,
                        0,
                    )
                })
            {
                self.all_locks_untracked = true;
            }
            if !self.all_locks_untracked
                && n.kind() == K::DECL_REF_EXPR
                && n.referenced().is_some_and(|c| {
                    analyzer::without_notes(|| {
                        analyzer::decl_ref_is_manual_lock_fn(
                            c,
                            &self.fx.manual_lock_fns,
                            &self.fx.local_fns,
                            &self.fx.clean_lock_keys,
                            &mut lock_visited,
                        )
                    })
                })
            {
                self.all_locks_untracked = true;
            }
            if !matches!(
                n.kind(),
                K::CALL_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::CXX_TEMPORARY_OBJECT_EXPR
            ) {
                continue;
            }
            let transitions =
                analyzer::manual_lock_transitions(n, self.sig.owner, &self.parents);
            for transition in transitions {
                match transition {
                    analyzer::ManualLockTransition::Field(lock) => {
                        self.lock_untracked.insert(lock);
                    }
                    analyzer::ManualLockTransition::Unresolved => {
                        self.all_locks_untracked = true;
                    }
                }
            }
            if analyzer::is_guard_over_acquired_lock(n) {
                if let Some(lock) = self.lock_field_named_by(n) {
                    self.lock_untracked.insert(lock);
                } else {
                    self.all_locks_untracked = true;
                }
            }
            if !self.all_locks_untracked
                && n.referenced().is_some_and(|c| {
                    analyzer::without_notes(|| {
                        analyzer::decl_ref_is_manual_lock_fn(
                            c,
                            &self.fx.manual_lock_fns,
                            &self.fx.local_fns,
                            &self.fx.clean_lock_keys,
                            &mut lock_visited,
                        )
                    })
                })
            {
                self.all_locks_untracked = true;
            }
        }
        analyzer::check_requires_placement(self.fn_cursor).map_err(|e| format!("contract_error:{e}"))?;
        if self.sig.const_view_result {
            analyzer::note_assumption("const_view_result");
        }
        // A lock the caller holds for the call is held throughout the body.
        // At the FFI entry that is the declaration's promise, checked by
        // Clang's analysis where it runs; at a direct call from this TU it
        // is the caller's guard (`check:lock_passed`).
        for lock in &self.sig.locks_required {
            analyzer::note_assumption(format!("contract:EXCLUSIVE_LOCKS_REQUIRED({lock})"));
            analyzer::note_assumption(format!("ffi_entry_lock_held:{lock}"));
            self.lock_guards.push((lock.clone(), format!("__oxid_held_{lock}")));
        }
        // A `rust::returns` declaration is checked for shape and against the
        // bases' whether or not the body returns a bind.
        analyzer::returns_contract(self.fn_cursor).map_err(|e| format!("contract_error:{e}"))?;
        let is_virtual = self.fn_cursor.is_virtual_method();
        let slots = analyzer::callback_slots(self.fn_cursor);
        for (i, (p_cursor, _)) in self.sig.param_infos.iter().enumerate() {
            let usr = p_cursor.usr();
            let derived = self.fx.callback_param_reqs.get(&usr).cloned();
            let own = analyzer::param_requires(*p_cursor).map_err(|e| format!("contract_error:{e}"))?;
            let name = p_cursor.spelling();
            // Callers through a base check the base's contract, so an
            // override may require no more than any base allows; one
            // without a declaration is held to what its bases allow, and a
            // virtual root without one to the unannotated default.
            let is_slot = slots.contains(&i);
            let bases = if is_virtual && is_slot {
                analyzer::base_contracts(self.fn_cursor, i).map_err(|e| format!("contract_error:{e}"))?
            } else {
                Vec::new()
            };
            if let Some(d) = own {
                for b in &bases {
                    if !d.subset_of(b.bounds) {
                        return Err(format!(
                            "contract_error:override `{}` requires `{}` of `{name}`, more than `{}` allows (`{}`)",
                            self.sig.qname,
                            d.normalized(),
                            b.qname,
                            b.bounds.normalized()
                        ));
                    }
                }
            }
            let (declared, decl_basis, origin) = match own {
                Some(d) => (Some(d), "declaration", String::new()),
                None if !bases.is_empty() => (
                    Some(bases.iter().fold(Bounds { send: true, sync: true, static_: true }, |acc, b| {
                        acc.intersection(b.bounds)
                    })),
                    "inherited",
                    bases.iter().map(|b| b.qname.clone()).collect::<Vec<_>>().join(", "),
                ),
                None if is_virtual && is_slot => (Some(Bounds::DEFAULT), "default", String::new()),
                None => (None, "", String::new()),
            };
            let (effective, basis) = match (declared, &derived) {
                (Some(d), Some(body)) => {
                    // The declaration is the contract; the body must hold
                    // under it, not the other way round.
                    if !body.within(d) {
                        analyzer::note_record(analyzer::requirement_record(
                            "parameter", &name, &usr, Some(i), body, "body", "mismatch",
                        ));
                        for b in &bases {
                            analyzer::note_record(analyzer::requirement_record(
                                "override", &b.qname, &b.usr, Some(i), body,
                                if b.declared { "declaration" } else { "default" }, "mismatch",
                            ));
                        }
                        return Err(match decl_basis {
                            "inherited" => format!(
                                "contract_mismatch:{}:{name}: inherits `{}` from {origin}, body needs `{}`",
                                self.sig.qname,
                                d.normalized(),
                                body.describe()
                            ),
                            "default" => format!(
                                "contract_mismatch:{}:{name}: virtual without a declaration allows `{}`, body needs `{}`",
                                self.sig.qname,
                                d.normalized(),
                                body.describe()
                            ),
                            _ => format!(
                                "contract_mismatch:{}:{name}: declared `{}`, body needs `{}`",
                                self.sig.qname,
                                d.normalized(),
                                body.describe()
                            ),
                        });
                    }
                    analyzer::note_record(analyzer::requirement_record(
                        "parameter", &name, &usr, Some(i), body, "body", "holds",
                    ));
                    (Requirement::of(&analyzer::HandOff::Declared { consumer: String::new(), bounds: d }), decl_basis)
                }
                (Some(d), None) => (
                    Requirement::of(&analyzer::HandOff::Declared { consumer: String::new(), bounds: d }),
                    decl_basis,
                ),
                (None, Some(body)) => (body.clone(), "body"),
                (None, None) => continue,
            };
            for b in &bases {
                analyzer::note_record(analyzer::requirement_record(
                    "override", &b.qname, &b.usr, Some(i), &effective,
                    if b.declared { "declaration" } else { "default" }, "holds",
                ));
            }
            if effective.bounds.static_ {
                analyzer::note_assumption(format!("caller_obligation:callback_capture({name})"));
            } else if effective.bounds.send || effective.bounds.sync || !effective.call_bounded {
                analyzer::note_assumption(format!("caller_obligation:callback_capture_send({name})"));
            }
            let mut admits: Vec<&str> = Vec::new();
            if analyzer::decl_has_attr(Some(*p_cursor), "rust::runs_on_target_sequence") {
                admits.push("origin_post");
            }
            if analyzer::decl_has_attr(Some(*p_cursor), "rust::reply_on_origin") {
                admits.push("origin_reply");
            }
            analyzer::note_record(analyzer::requirement_record_admitting(
                "parameter", &name, &usr, Some(i), &effective, basis, "obligation", &admits,
            ));
            if derived.is_some() {
                for dep in self.fx.callback_param_deps.get(&usr).into_iter().flatten() {
                    analyzer::note_record(dep.record(&format!("param {name}")));
                }
            }
        }
        // A callback value produced by a call that is not a bind (the
        // callback type's own constructors and methods only forward) has
        // captures this function cannot see; a hand-off of it is verified
        // under the producer's guarantee.
        for n in body.walk() {
            if n.kind() != K::CALL_EXPR
                || analyzer::is_bind_call(n)
                || !analyzer::type_has_attr(analyzer::strip_ref(n.ty()), "rust::fn_mut")
            {
                continue;
            }
            let Some(callee) = n.referenced() else { continue };
            if callee.kind() == K::CONSTRUCTOR
                || analyzer::decl_has_attr(analyzer::owning_class(callee), "rust::fn_mut")
            {
                continue;
            }
            let qname = analyzer::qualified_name(callee);
            if qname.starts_with("std::") {
                continue;
            }
            let report = analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                n,
                self.sig.owner,
                self.fx,
            );
            if let Some(e) = report.contract_error {
                return Err(format!("contract_error:{e}"));
            }
            for dep in &report.deps {
                analyzer::note_record(dep.record("producer"));
            }
            if let Some(r) = report.requirement {
                // A producer that declares what its result provides
                // (`rust::returns(..)`) discharges a hand-off that needs no
                // more than that; one that needs more keeps its obligation.
                let provided = analyzer::returns_contract(callee).map_err(|e| format!("contract_error:{e}"))?;
                if let Some(p) = provided.filter(|p| r.bounds.subset_of(*p)) {
                    analyzer::note_record(analyzer::requirement_record(
                        "producer", &qname, &callee.usr(), None, &r, "declaration", "checked",
                    ));
                    analyzer::note_record(
                        analyzer::ContractDep {
                            callee_usr: callee.usr(),
                            callee_qname: qname.clone(),
                            slot: analyzer::ContractSlot::Return,
                            basis: "declaration",
                            bounds: p.normalized(),
                        }
                        .record("producer"),
                    );
                    continue;
                }
                if r.bounds.static_ {
                    analyzer::note_assumption(format!("producer_obligation:callback_capture({qname})"));
                } else {
                    analyzer::note_assumption(format!("producer_obligation:callback_capture_send({qname})"));
                }
                analyzer::note_record(analyzer::requirement_record(
                    "producer", &qname, &callee.usr(), None, &r, "body", "obligation",
                ));
            }
        }
        let mut rust_stmts = Vec::new();
        if self.fn_cursor.kind() == K::CONSTRUCTOR {
            let void_ti = TypeInfo::void();
            for ch in self.fn_cursor.children() {
                if ch.kind() == K::COMPOUND_STMT {
                    break;
                }
                if matches!(
                    ch.kind(),
                    K::PARM_DECL
                        | K::MEMBER_REF
                        | K::TYPE_REF
                        | K::TEMPLATE_REF
                        | K::NAMESPACE_REF
                ) || ch.kind().is_attribute()
                {
                    continue;
                }
                let r_expr = self.emit_value_thunk(ch, &void_ti)?;
                rust_stmts.push(RustStmt::LineMarker(ch.extent().start_line));
                rust_stmts.push(RustStmt::Expr(r_expr));
            }
        }
        rust_stmts.extend(self.translate_compound(body)?);
        let mut rust_params: Vec<FnParam> = Vec::new();
        let mut ffi_extern_params: Vec<FnParam> = Vec::new();
        let mut ffi_call_args = Vec::new();
        if self.sig.has_this {
            let (this_ty, wrapper) = if self.sig.this_is_mut {
                (
                    RustType::cpp_mut(Lifetime::Scope, self.sig.this_nominal.clone()),
                    "CppMut",
                )
            } else {
                (
                    RustType::cpp_ref(Lifetime::Scope, self.sig.this_nominal.clone()),
                    "CppRef",
                )
            };
            rust_params.push(FnParam::mutable("__oxid_this", this_ty));
            ffi_extern_params.push(FnParam::immutable("__oxid_this", RustType::usize_ty()));
            ffi_call_args.push(format!("unsafe {{ {wrapper}::from_raw(__oxid_this) }}"));
        }
        for (idx, (p_cursor, p_ti)) in self.sig.param_infos.iter().enumerate() {
            let sp = if p_cursor.spelling().is_empty() {
                format!("__oxid_unused_param_{idx}")
            } else {
                self.env
                    .get(&format!("{}__pack_{idx}", p_cursor.usr()))
                    .or_else(|| self.env.get(&p_cursor.usr()))
                    .map(|b| b.rust_name.clone())
                    .unwrap_or_else(|| format!("__oxid_unused_param_{idx}"))
            };
            rust_params.push(FnParam::mutable(
                sp.clone(),
                RustType::from_type_info(p_ti, Lifetime::Scope),
            ));
            ffi_extern_params.push(FnParam::immutable(
                sp.clone(),
                RustType::scalar(p_ti.rust_scalar_ty.clone()),
            ));
            let wrap_arg = match p_ti.category {
                TypeCategory::Ptr => format!("unsafe {{ CppPtr::from_raw({sp}) }}"),
                TypeCategory::ConstRef => format!("unsafe {{ CppRef::from_raw({sp}) }}"),
                TypeCategory::MutRef => format!("unsafe {{ CppMut::from_raw({sp}) }}"),
                TypeCategory::RvalueRef | TypeCategory::Record => {
                    format!("unsafe {{ CppOwned::from_raw({sp}) }}")
                }
                TypeCategory::ScopedRecord => {
                    format!("unsafe {{ CppScopedRecord::from_raw({sp}) }}")
                }
                _ => sp,
            };
            ffi_call_args.push(wrap_arg);
        }
        for (slot_name, slot_nom) in &self.local_record_slots {
            rust_params.push(FnParam::mutable(
                slot_name.clone(),
                RustType::cpp_local_slot(Lifetime::Scope, slot_nom.clone()),
            ));
            ffi_extern_params.push(FnParam::immutable(slot_name.clone(), RustType::usize_ty()));
            ffi_call_args.push(format!("unsafe {{ CppLocalSlot::from_raw({slot_name}) }}"));
        }
        for lock in &self.sig.locks_required {
            let param_name = format!("__oxid_held_{lock}");
            rust_params.push(FnParam::mutable(
                param_name.clone(),
                RustType::cpp_scoped_record(Lifetime::Scope, "CppLockHeld"),
            ));
            ffi_extern_params.push(FnParam::immutable(param_name.clone(), RustType::usize_ty()));
            ffi_call_args.push(format!("unsafe {{ CppScopedRecord::from_raw({param_name}) }}"));
        }
        let (ret_ty, ffi_ret_ty, unwrap_ret) = match self.sig.ret_info.category {
            TypeCategory::Record => {
                let nom = self.sig.ret_info.nominal_ty.clone();
                rust_params.push(FnParam::immutable(
                    "__oxid_out",
                    RustType::cpp_uninit_slot(Lifetime::Scope, nom),
                ));
                ffi_extern_params.push(FnParam::immutable("__oxid_out", RustType::usize_ty()));
                ffi_call_args
                    .push("unsafe { CppUninitSlot::from_raw(__oxid_out) }".to_string());
                (None, None, false)
            }
            TypeCategory::Void => (None, None, false),
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef => (
                Some(RustType::from_type_info(&self.sig.ret_info, Lifetime::Scope)),
                Some(RustType::usize_ty()),
                true,
            ),
            _ => {
                let scalar = RustType::scalar(self.sig.ret_info.rust_scalar_ty.clone());
                (Some(scalar.clone()), Some(scalar), false)
            }
        };

        let needs_tail_diverge = !matches!(
            self.sig.ret_info.category,
            TypeCategory::Void | TypeCategory::Record
        ) && !matches!(
            rust_stmts.last(),
            Some(RustStmt::Return(Some(_)) | RustStmt::Unreachable)
        );
        if needs_tail_diverge {
            rust_stmts.push(RustStmt::Unreachable);
        }
        let mut rust_fns = vec![RustFn {
            is_pub: !self.is_companion,
            name: self.sig.rust_symbol.clone(),
            params: rust_params,
            ret: ret_ty,
            body: rust_stmts,
        }];
        rust_fns.extend(self.companion_rust_fns);

        let ffi_export = if self.is_companion {
            None
        } else {
            Some(FfiExportFn {
                symbol: self.sig.rust_symbol.clone(),
                module_name: self.module_name.to_string(),
                params: ffi_extern_params,
                ret: ffi_ret_ty,
                call_args: ffi_call_args,
                unwrap_ret,
            })
        };
        Ok(TranslatedFunction {
            rust_fns,
            extern_decls: self.extern_decls,
            safe_wrappers: self.safe_wrappers,
            ffi_export,
            nominal_types: self.nominal_types,
            nominal_markers: self.nominal_markers,
            upcasts: self.upcasts,
        })
    }

    pub(super) fn goto_target_label(&self, stmt: Cursor<'tu>) -> Option<String> {
        for c in stmt.children() {
            let sp = sanitize_ident(&c.spelling());
            if !sp.is_empty() {
                return Some(sp);
            }
        }
        if let Some(r) = stmt.referenced() {
            let sp = sanitize_ident(&r.spelling());
            if !sp.is_empty() {
                return Some(sp);
            }
        }
        let toks = self.tu.tokens(stmt.extent());
        if toks.len() >= 2 && toks[0].spelling == "goto" {
            let sp = sanitize_ident(&toks[1].spelling);
            if !sp.is_empty() {
                return Some(sp);
            }
        }
        None
    }

    pub(super) fn has_unscoped_break_or_continue(stmt: Cursor<'_>) -> bool {
        fn rec(s: Cursor<'_>, in_switch: bool) -> bool {
            let k = s.kind();
            if k == K::BREAK_STMT {
                return !in_switch;
            }
            if k == K::CONTINUE_STMT {
                return true;
            }
            if matches!(
                k,
                K::WHILE_STMT
                    | K::DO_STMT
                    | K::FOR_STMT
                    | K::CXX_FOR_RANGE_STMT
                    | K::LAMBDA_EXPR
            ) {
                return false;
            }
            let next_sw = in_switch || k == K::SWITCH_STMT;
            s.children().into_iter().any(|c| rec(c, next_sw))
        }
        rec(stmt, false)
    }

    pub(super) fn has_unscoped_continue(stmt: Cursor<'_>) -> bool {
        let k = stmt.kind();
        if k == K::CONTINUE_STMT {
            return true;
        }
        if matches!(
            k,
            K::WHILE_STMT
                | K::DO_STMT
                | K::FOR_STMT
                | K::CXX_FOR_RANGE_STMT
                | K::LAMBDA_EXPR
        ) {
            return false;
        }
        stmt.children().into_iter().any(Self::has_unscoped_continue)
    }

    pub(super) fn is_single_pass_for_inc_goto(&self, inc: Cursor<'tu>, body: Cursor<'tu>) -> bool {
        let mut cur = analyzer::strip_implicit(inc);
        while matches!(cur.kind(), K::UNEXPOSED_EXPR | K::PAREN_EXPR) {
            let ch = cur.children();
            if ch.len() == 1 {
                cur = ch[0];
            } else {
                break;
            }
        }
        if cur.kind() != K::STMT_EXPR {
            return false;
        }
        let Some(comp) = cur.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) else {
            return false;
        };
        let comp_ch = comp.children();
        if comp_ch.len() != 1 || comp_ch[0].kind() != K::GOTO_STMT {
            return false;
        }
        let Some(target) = self.goto_target_label(comp_ch[0]) else {
            return false;
        };
        if Self::has_unscoped_continue(body) {
            return false;
        }
        let extract_lbl = |c: Cursor<'tu>| -> String {
            let mut sp = sanitize_ident(&c.spelling());
            if sp.is_empty() {
                if let Some(t0) = self.tu.tokens(c.extent()).first() {
                    sp = sanitize_ident(&t0.spelling);
                }
            }
            sp
        };
        for n in walk_without_lambda_bodies(body) {
            if n.kind() == K::GOTO_STMT
                && self.goto_target_label(n).as_deref() == Some(target.as_str())
            {
                return false;
            }
        }
        let mut found_break_label = 0usize;
        let mut invalid_target_label = false;
        fn walk_top<'t>(
            s: Cursor<'t>,
            target: &str,
            extract_lbl: &dyn Fn(Cursor<'t>) -> String,
            in_nested_breakable: bool,
            found: &mut usize,
            invalid: &mut bool,
        ) {
            let k = s.kind();
            if k == K::COMPOUND_STMT {
                for ch in s.children() {
                    walk_top(ch, target, extract_lbl, in_nested_breakable, found, invalid);
                }
                return;
            }
            if k == K::LABEL_STMT && extract_lbl(s) == target {
                let lch = s.children();
                if !in_nested_breakable
                    && lch.last().is_some_and(|last| last.kind() == K::BREAK_STMT)
                {
                    *found += 1;
                } else {
                    *invalid = true;
                }
            }
            if k == K::LAMBDA_EXPR {
                return;
            }
            let nested = in_nested_breakable
                || matches!(
                    k,
                    K::WHILE_STMT
                        | K::DO_STMT
                        | K::FOR_STMT
                        | K::CXX_FOR_RANGE_STMT
                        | K::SWITCH_STMT
                );
            for ch in s.children() {
                walk_top(ch, target, extract_lbl, nested, found, invalid);
            }
        }
        walk_top(
            body,
            &target,
            &extract_lbl,
            false,
            &mut found_break_label,
            &mut invalid_target_label,
        );
        found_break_label == 1 && !invalid_target_label
    }

    fn extract_label_name(&self, c: Cursor<'tu>) -> String {
        let mut sp = sanitize_ident(&c.spelling());
        if sp.is_empty() {
            if let Some(t0) = self.tu.tokens(c.extent()).first() {
                sp = sanitize_ident(&t0.spelling);
            }
        }
        sp
    }

    fn has_target_label_in(&self, s: Cursor<'tu>, targets: &HashSet<String>) -> bool {
        walk_stmt_without_expr_blocks(s).into_iter().any(|n| {
            n.kind() == K::LABEL_STMT
                && (targets.contains(&self.extract_label_name(n)) || s.kind() == K::LABEL_STMT)
        })
    }

    pub(super) fn translate_compound(
        &mut self,
        comp: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let mut stmts = Vec::new();
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let loop_stack_at_entry = self.loop_stack.len();
        let labeled_depth_at_entry = self.labeled_block_depth;
        let prev_goto_targets = self.goto_targets.clone();
        let prev_bwd_jump_flags = self.bwd_jump_flags.clone();
        let prev_hoisted_vars = self.hoisted_vars.clone();
        let children = comp.children();

        let mut local_goto_targets: HashSet<String> = HashSet::new();
        for n in walk_stmt_without_expr_blocks(comp) {
            if n.kind() == K::GOTO_STMT {
                if let Some(lbl) = self.goto_target_label(n) {
                    if !self.goto_targets.contains_key(&lbl) {
                        local_goto_targets.insert(lbl);
                    }
                }
            }
        }
        let has_any_labels = children.iter().any(|c| c.kind() == K::LABEL_STMT)
            || (!local_goto_targets.is_empty()
                && walk_stmt_without_expr_blocks(comp).into_iter().any(|n| {
                    n.kind() == K::LABEL_STMT
                        && local_goto_targets.contains(&self.extract_label_name(n))
                }));

        let res: Result<(), String> = (|| {
            if !has_any_labels {
                for stmt in children {
                    let stmt_ir = self.translate_stmt(stmt)?;
                    if !stmt_ir.is_empty() {
                        stmts.push(RustStmt::LineMarker(stmt.extent().start_line));
                    }
                    stmts.extend(stmt_ir);
                }
                return Ok(());
            }

            let items =
                self.flatten_labeled_compound_items(comp, children, &mut local_goto_targets);
            let (label_pos, intervals, mixed_labels) = self.build_goto_intervals(&items)?;
            self.hoist_goto_spanning_vars(&items, &intervals, &mut stmts)?;

            for lbl in &mixed_labels {
                stmts.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(format!("__oxid_jmp_{lbl}")),
                    ty: Some(RustType::bool_ty()),
                    init: Some(RustExpr::BoolLit(false)),
                });
                self.bwd_jump_flags.insert(lbl.clone());
            }

            for iv in &intervals {
                let off = label_pos.get(&iv.label).map(|&(_, o)| o).unwrap_or(0);
                let prev_bwd = self.goto_targets.get(&iv.label).map(|&(b, _)| b).unwrap_or(false);
                self.goto_targets.insert(iv.label.clone(), (prev_bwd || iv.is_bwd, off));
            }

            self.emit_goto_structured_items(
                &items,
                &intervals,
                &mixed_labels,
                labeled_depth_at_entry,
                &mut stmts,
            )
        })();
        self.labeled_block_depth = labeled_depth_at_entry;
        self.loop_stack.truncate(loop_stack_at_entry);
        self.goto_targets = prev_goto_targets;
        self.bwd_jump_flags = prev_bwd_jump_flags;
        self.hoisted_vars = prev_hoisted_vars;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        res?;
        Ok(stmts)
    }

    fn flatten_labeled_compound_items(
        &self,
        comp: Cursor<'tu>,
        children: Vec<Cursor<'tu>>,
        local_goto_targets: &mut HashSet<String>,
    ) -> Vec<(Vec<(String, u32)>, CompoundItem<'tu>)> {
        let mut items: Vec<(Vec<(String, u32)>, CompoundItem<'tu>)> =
            children.into_iter().map(|c| (Vec::new(), CompoundItem::Stmt(c))).collect();

        let mut synth_counter = 0usize;
        for _ in 0..16 {
            let mut next_items = Vec::with_capacity(items.len());
            let mut changed = false;
            for (mut lbls, item) in items {
                let CompoundItem::Stmt(raw_stmt) = item else {
                    next_items.push((lbls, item));
                    continue;
                };
                let mut cur = Some(raw_stmt);
                while let Some(c) = cur {
                    if c.kind() == K::LABEL_STMT {
                        let sp = self.extract_label_name(c);
                        if !sp.is_empty() && !self.goto_targets.contains_key(&sp) {
                            lbls.push((sp, c.extent().start_offset));
                        }
                        cur = c.children().last().copied();
                    } else {
                        break;
                    }
                }
                let Some(s) = cur else {
                    next_items.push((lbls, CompoundItem::None));
                    continue;
                };
                if s.kind() == K::COMPOUND_STMT
                    && self.has_target_label_in(s, local_goto_targets)
                    && !direct_block_declares_local_var(s)
                {
                    let sub = s.children();
                    if sub.is_empty() {
                        next_items.push((lbls, CompoundItem::None));
                    } else {
                        for (i, ch) in sub.into_iter().enumerate() {
                            let l = if i == 0 { std::mem::take(&mut lbls) } else { Vec::new() };
                            next_items.push((l, CompoundItem::Stmt(ch)));
                        }
                    }
                    changed = true;
                    continue;
                }
                if s.kind() == K::IF_STMT && self.find_header_init_semi(s).is_none() {
                    let ch = s.children();
                    if (ch.len() == 2 || ch.len() == 3) && ch[0].kind() != K::VAR_DECL {
                        let then_has = self.has_target_label_in(ch[1], local_goto_targets);
                        let else_has =
                            ch.len() == 3 && self.has_target_label_in(ch[2], local_goto_targets);
                        if then_has && !else_has && !direct_block_declares_local_var(ch[1]) {
                            let endif_lbl =
                                format!("__oxid_endif_{}_{}", comp.location().line, synth_counter);
                            synth_counter += 1;
                            local_goto_targets.insert(endif_lbl.clone());
                            next_items.push((
                                lbls,
                                CompoundItem::IfCondJump {
                                    cond: ch[0],
                                    negate: true,
                                    else_stmt: ch.get(2).copied(),
                                    target_label: endif_lbl.clone(),
                                },
                            ));
                            push_stmt_children(ch[1], &mut next_items);
                            next_items.push((
                                vec![(endif_lbl, s.extent().end_offset)],
                                CompoundItem::None,
                            ));
                            changed = true;
                            continue;
                        } else if else_has
                            && !then_has
                            && !direct_block_declares_local_var(ch[2])
                        {
                            let endif_lbl =
                                format!("__oxid_endif_{}_{}", comp.location().line, synth_counter);
                            synth_counter += 1;
                            local_goto_targets.insert(endif_lbl.clone());
                            next_items.push((
                                lbls,
                                CompoundItem::IfCondJump {
                                    cond: ch[0],
                                    negate: false,
                                    else_stmt: Some(ch[1]),
                                    target_label: endif_lbl.clone(),
                                },
                            ));
                            push_stmt_children(ch[2], &mut next_items);
                            next_items.push((
                                vec![(endif_lbl, s.extent().end_offset)],
                                CompoundItem::None,
                            ));
                            changed = true;
                            continue;
                        } else if then_has
                            && else_has
                            && !direct_block_declares_local_var(ch[1])
                            && !direct_block_declares_local_var(ch[2])
                        {
                            let else_lbl =
                                format!("__oxid_else_{}_{}", comp.location().line, synth_counter);
                            synth_counter += 1;
                            let endif_lbl =
                                format!("__oxid_endif_{}_{}", comp.location().line, synth_counter);
                            synth_counter += 1;
                            local_goto_targets.insert(else_lbl.clone());
                            local_goto_targets.insert(endif_lbl.clone());
                            next_items.push((
                                lbls,
                                CompoundItem::IfCondJump {
                                    cond: ch[0],
                                    negate: true,
                                    else_stmt: None,
                                    target_label: else_lbl.clone(),
                                },
                            ));
                            push_stmt_children(ch[1], &mut next_items);
                            next_items.push((Vec::new(), CompoundItem::UncondJump(endif_lbl.clone())));
                            next_items.push((
                                vec![(else_lbl, ch[2].extent().start_offset)],
                                CompoundItem::None,
                            ));
                            push_stmt_children(ch[2], &mut next_items);
                            next_items.push((
                                vec![(endif_lbl, s.extent().end_offset)],
                                CompoundItem::None,
                            ));
                            changed = true;
                            continue;
                        }
                    }
                }
                next_items.push((lbls, CompoundItem::Stmt(s)));
            }
            items = next_items;
            if !changed {
                break;
            }
        }
        items
    }

    #[allow(clippy::type_complexity)]
    fn build_goto_intervals(
        &self,
        items: &[(Vec<(String, u32)>, CompoundItem<'tu>)],
    ) -> Result<(BTreeMap<String, (usize, u32)>, Vec<GotoInterval>, BTreeSet<String>), String> {
        let mut label_pos: BTreeMap<String, (usize, u32)> = BTreeMap::new();
        for (idx, (lbls, _)) in items.iter().enumerate() {
            for (l, off) in lbls {
                if label_pos.insert(l.clone(), (idx, *off)).is_some() {
                    return Err(format!("Duplicate label {l} in compound statement"));
                }
            }
        }

        let mut gotos_for_label: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, (_, item)) in items.iter().enumerate() {
            match item {
                CompoundItem::None => {}
                CompoundItem::UncondJump(target_label) => {
                    if label_pos.contains_key(target_label) {
                        gotos_for_label.entry(target_label.clone()).or_default().push(idx);
                    }
                }
                CompoundItem::IfCondJump { else_stmt, target_label, .. } => {
                    if label_pos.contains_key(target_label) {
                        gotos_for_label.entry(target_label.clone()).or_default().push(idx);
                    }
                    if let Some(el) = else_stmt {
                        for n in walk_stmt_without_expr_blocks(*el) {
                            if n.kind() == K::GOTO_STMT {
                                if let Some(lbl) = self.goto_target_label(n) {
                                    if label_pos.contains_key(&lbl) {
                                        gotos_for_label.entry(lbl).or_default().push(idx);
                                    }
                                }
                            }
                        }
                    }
                }
                CompoundItem::Stmt(s) => {
                    for n in walk_stmt_without_expr_blocks(*s) {
                        if n.kind() == K::GOTO_STMT {
                            let Some(lbl) = self.goto_target_label(n) else {
                                return Err(format!(
                                    "Unresolved GOTO_STMT at line {}",
                                    n.location().line
                                ));
                            };
                            if label_pos.contains_key(&lbl) {
                                gotos_for_label.entry(lbl).or_default().push(idx);
                            }
                        }
                    }
                }
            }
        }

        let mut fwd_labels: Vec<(String, usize, usize)> = Vec::new();
        let mut bwd_labels: Vec<(String, usize, usize, bool)> = Vec::new();
        let mut mixed_labels: BTreeSet<String> = BTreeSet::new();
        for (lbl, &(l_pos, _)) in &label_pos {
            let Some(g_idxs) = gotos_for_label.get(lbl) else {
                continue;
            };
            let min_g = *g_idxs.iter().min().unwrap();
            let max_g = *g_idxs.iter().max().unwrap();
            if max_g < l_pos {
                fwd_labels.push((lbl.clone(), min_g, l_pos));
            } else if min_g >= l_pos {
                bwd_labels.push((lbl.clone(), l_pos, max_g + 1, false));
            } else {
                mixed_labels.insert(lbl.clone());
                fwd_labels.push((lbl.clone(), min_g, l_pos));
                bwd_labels.push((lbl.clone(), min_g, max_g + 1, true));
            }
        }

        fwd_labels.sort_by_key(|(lbl, raw_start, end)| (*end, *raw_start, lbl.clone()));
        let mut intervals: Vec<GotoInterval> = Vec::new();
        for i in 0..fwd_labels.len() {
            let open_pos = (0..=i).map(|m| fwd_labels[m].1).min().unwrap();
            intervals.push(GotoInterval {
                label: fwd_labels[i].0.clone(),
                is_bwd: false,
                start: open_pos,
                end: fwd_labels[i].2,
                is_mixed_outer: false,
            });
        }
        for (lbl, start, end, is_mixed_outer) in bwd_labels {
            intervals.push(GotoInterval { label: lbl, is_bwd: true, start, end, is_mixed_outer });
        }

        widen_goto_intervals(&mut intervals, &mut mixed_labels);

        let item_has_unscoped_bc = |item: &CompoundItem<'tu>| -> bool {
            match item {
                CompoundItem::None | CompoundItem::UncondJump(_) => false,
                CompoundItem::IfCondJump { else_stmt, .. } => {
                    else_stmt.is_some_and(Self::has_unscoped_break_or_continue)
                }
                CompoundItem::Stmt(s) => Self::has_unscoped_break_or_continue(*s),
            }
        };

        let outer_loop_is_labeled = self.loop_stack.last().is_some_and(|t| t.break_lbl.is_some());
        for i in 0..intervals.len() {
            let iv1 = &intervals[i];
            if iv1.is_bwd
                && !outer_loop_is_labeled
                && items[iv1.start..iv1.end].iter().any(|(_, it)| item_has_unscoped_bc(it))
            {
                return Err(format!("Backward goto label {} spans break or continue", iv1.label));
            }
            for iv2 in &intervals[(i + 1)..] {
                let disjoint = iv1.end <= iv2.start || iv2.end <= iv1.start;
                let nested = (iv1.start <= iv2.start && iv2.end <= iv1.end)
                    || (iv2.start <= iv1.start && iv1.end <= iv2.end);
                if !disjoint && !nested {
                    return Err("Overlapping goto intervals".to_string());
                }
            }
        }

        Ok((label_pos, intervals, mixed_labels))
    }

    fn hoist_goto_spanning_vars(
        &mut self,
        items: &[(Vec<(String, u32)>, CompoundItem<'tu>)],
        intervals: &[GotoInterval],
        stmts: &mut Vec<RustStmt>,
    ) -> Result<(), String> {
        let mut vars_to_hoist: Vec<Cursor<'tu>> = Vec::new();
        let mut seen_hoist_usrs: HashSet<String> = HashSet::new();
        for iv in intervals {
            let mut declared_in_span: Vec<Cursor<'tu>> = Vec::new();
            for (_, item) in &items[iv.start..iv.end] {
                if let CompoundItem::Stmt(s) = item {
                    if s.kind() == K::DECL_STMT {
                        for d in s.children() {
                            if d.kind() == K::VAR_DECL
                                && d.storage_class() != StorageClass::STATIC
                                && !d.is_thread_local()
                            {
                                declared_in_span.push(d);
                            }
                        }
                    } else if s.kind() == K::VAR_DECL
                        && s.storage_class() != StorageClass::STATIC
                        && !s.is_thread_local()
                    {
                        declared_in_span.push(*s);
                    }
                }
            }
            if declared_in_span.iter().any(|d| {
                let dt = d.ty();
                analyzer::type_has_attr(dt, "rust::lock_guard")
                    || analyzer::type_has_attr(dt, "rust::lock_release")
                    || analyzer::type_has_attr(dt, "rust::join_on_drop")
            }) {
                return Err(format!("Goto interval for {} spans guard declaration", iv.label));
            }
            if !declared_in_span.is_empty() {
                let decl_map: HashMap<String, Cursor<'tu>> =
                    declared_in_span.into_iter().map(|d| (d.usr(), d)).collect();
                for (_, item) in &items[iv.end..] {
                    let walk_nodes = match item {
                        CompoundItem::None | CompoundItem::UncondJump(_) => Vec::new(),
                        CompoundItem::IfCondJump { cond, else_stmt, .. } => {
                            let mut v = walk_without_lambda_bodies(*cond);
                            if let Some(el) = else_stmt {
                                v.extend(walk_without_lambda_bodies(*el));
                            }
                            v
                        }
                        CompoundItem::Stmt(s) => walk_without_lambda_bodies(*s),
                    };
                    for n in walk_nodes {
                        if n.kind() == K::DECL_REF_EXPR {
                            if let Some(r) = n.referenced() {
                                let u = r.usr();
                                if let Some(&d_cur) = decl_map.get(&u) {
                                    if seen_hoist_usrs.insert(u) {
                                        vars_to_hoist.push(d_cur);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        for d_cur in vars_to_hoist {
            let mut v_ti = classify_type(d_cur.ty())?;
            if v_ti.category == TypeCategory::Void {
                v_ti = TypeInfo::scalar(TypeCategory::Uint, "u8");
            }
            if v_ti.category == TypeCategory::Ptr
                && v_ti.pointee_ty.is_empty()
                && crate::kernel::fn_deallocates_usr(self.fn_cursor, &d_cur.usr())
            {
                v_ti.category = TypeCategory::MutRef;
            }
            self.register_type(&v_ti);
            let u = d_cur.usr();
            let v_name = self.unique_local_name(&d_cur.spelling(), &u);
            if v_ti.category == TypeCategory::Record {
                v_ti.category = TypeCategory::ScopedRecord;
                stmts.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(format!("_hoisted_dg_{v_name}")),
                    ty: None,
                    init: Some(RustExpr::ident("None")),
                });
                stmts.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(v_name.clone()),
                    ty: Some(RustType::cpp_scoped_record(
                        Lifetime::Elided,
                        v_ti.nominal_ty.clone(),
                    )),
                    init: None,
                });
            } else {
                stmts.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(v_name.clone()),
                    ty: Some(v_ti.rust_type(Lifetime::Elided)),
                    init: None,
                });
            }
            self.hoisted_vars.insert(u.clone());
            self.env.insert(
                u.clone(),
                LocalBinding {
                    rust_name: v_name,
                    type_info: v_ti,
                    is_this: false,
                    usr: u,
                },
            );
        }
        Ok(())
    }

    fn emit_goto_structured_items(
        &mut self,
        items: &[(Vec<(String, u32)>, CompoundItem<'tu>)],
        intervals: &[GotoInterval],
        mixed_labels: &BTreeSet<String>,
        labeled_depth_at_entry: usize,
        root_stmts: &mut Vec<RustStmt>,
    ) -> Result<(), String> {
        struct GotoFrame {
            block: ActiveGotoBlock,
            stmts: Vec<RustStmt>,
        }
        let mut active_stack: Vec<GotoFrame> = Vec::new();
        for idx in 0..=items.len() {
            while active_stack.last().is_some_and(|f| f.block.end == idx) {
                let mut frame = active_stack.pop().unwrap();
                let blk = frame.block;
                let stmt = if blk.is_mixed_outer {
                    let bwd_lbl = format!("__oxid_bwd_{}", blk.label);
                    frame.stmts.push(RustStmt::Break { label: Some(bwd_lbl.clone()) });
                    self.goto_targets.remove(&blk.label);
                    self.bwd_jump_flags.remove(&blk.label);
                    RustStmt::Loop { label: Some(bwd_lbl), body: frame.stmts }
                } else if blk.is_bwd {
                    let lbl = format!("__oxid_lbl_{}", blk.label);
                    frame.stmts.push(RustStmt::Break { label: Some(lbl.clone()) });
                    self.goto_targets.remove(&blk.label);
                    RustStmt::Loop { label: Some(lbl), body: frame.stmts }
                } else {
                    if !mixed_labels.contains(&blk.label) {
                        self.goto_targets.remove(&blk.label);
                    }
                    RustStmt::LabeledBlock {
                        label: format!("__oxid_lbl_{}", blk.label),
                        body: frame.stmts,
                    }
                };
                match active_stack.last_mut() {
                    Some(parent) => parent.stmts.push(stmt),
                    None => root_stmts.push(stmt),
                }
            }
            if idx == items.len() {
                break;
            }
            let mut to_open: Vec<ActiveGotoBlock> = intervals
                .iter()
                .filter(|iv| iv.start == idx)
                .map(|iv| ActiveGotoBlock {
                    label: iv.label.clone(),
                    is_bwd: iv.is_bwd,
                    end: iv.end,
                    is_mixed_outer: iv.is_mixed_outer,
                })
                .collect();
            to_open.sort_by_key(|b| {
                (
                    std::cmp::Reverse(b.end),
                    std::cmp::Reverse(b.is_mixed_outer),
                    b.is_bwd,
                    b.label.clone(),
                )
            });
            for blk in to_open {
                let mut stmts = Vec::new();
                if !blk.is_mixed_outer && !blk.is_bwd && mixed_labels.contains(&blk.label) {
                    let jmp_var = format!("__oxid_jmp_{}", blk.label);
                    stmts.push(RustStmt::InlineIf {
                        cond: RustExpr::ident(jmp_var.clone()),
                        body: vec![
                            InlineStmt::AssignBool { lhs: jmp_var, value: false },
                            InlineStmt::Break { label: Some(format!("__oxid_lbl_{}", blk.label)) },
                        ],
                    });
                }
                active_stack.push(GotoFrame { block: blk, stmts });
            }
            self.labeled_block_depth = labeled_depth_at_entry + active_stack.len();
            let emitted = match &items[idx].1 {
                CompoundItem::None => Vec::new(),
                CompoundItem::UncondJump(target_label) => self.emit_goto_jump(target_label, 0)?,
                CompoundItem::IfCondJump { cond, negate, else_stmt, target_label } => {
                    let cond_rust = self.translate_bool_expr(*cond)?;
                    let test_expr = if *negate { cond_rust.paren().not() } else { cond_rust };
                    let mut then_body = Vec::new();
                    if let Some(el) = else_stmt {
                        then_body.extend(self.translate_scoped_branch(*el)?);
                    }
                    then_body
                        .extend(self.emit_goto_jump(target_label, cond.extent().start_offset)?);
                    vec![
                        RustStmt::LineMarker(cond.extent().start_line),
                        RustStmt::If { cond: test_expr, then_body, else_body: None },
                    ]
                }
                CompoundItem::Stmt(stmt) => {
                    let stmt_ir = self.translate_stmt(*stmt)?;
                    let mut out = Vec::new();
                    if !stmt_ir.is_empty() {
                        out.push(RustStmt::LineMarker(stmt.extent().start_line));
                    }
                    out.extend(stmt_ir);
                    out
                }
            };
            match active_stack.last_mut() {
                Some(cur) => cur.stmts.extend(emitted),
                None => root_stmts.extend(emitted),
            }
        }
        Ok(())
    }

    pub(super) fn translate_scoped_branch(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        if stmt.kind() == K::COMPOUND_STMT {
            return self.translate_compound(stmt);
        }
        self.with_lexical_scope(|this| this.translate_stmt(stmt))
    }

    pub(super) fn find_header_init_semi(&self, stmt: Cursor<'tu>) -> Option<u32> {
        let toks = self.tu.tokens(stmt.extent());
        if !toks
            .first()
            .is_some_and(|t| matches!(t.spelling.as_str(), "if" | "switch"))
        {
            return None;
        }
        let mut depth = 0i32;
        for t in &toks {
            match t.spelling.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth -= 1;
                    if depth == 0 {
                        return None;
                    }
                }
                ";" if depth == 1 => return Some(t.start_offset),
                _ => {}
            }
        }
        None
    }

    pub(super) fn translate_stmt(&mut self, stmt: Cursor<'tu>) -> Result<Vec<RustStmt>, String> {
        let k = stmt.kind();
        if k == K::COMPOUND_STMT {
            let outer: HashSet<String> = self.env.keys().cloned().collect();
            let body = self.translate_compound(stmt)?;
            self.env.retain(|u, _| outer.contains(u));
            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
            return Ok(vec![RustStmt::Block(body)]);
        }

        if k == K::NULL_STMT {
            return Ok(Vec::new());
        }

        if k == K::UNEXPOSED_STMT {
            let mut out = Vec::new();
            for c in stmt.children() {
                if !c.kind().is_attribute() {
                    out.extend(self.translate_stmt(c)?);
                }
            }
            return Ok(out);
        }

        if k == K::BREAK_STMT {
            if let Some(target) = self.loop_stack.last() {
                if let Some(ref brk_lbl) = target.break_lbl {
                    if self.goto_targets.contains_key(brk_lbl) {
                        return self.emit_goto_jump(brk_lbl, stmt.extent().start_offset);
                    }
                    return Ok(vec![RustStmt::Break { label: Some(brk_lbl.clone()) }]);
                }
            }
            return Ok(vec![RustStmt::Break { label: None }]);
        }

        if k == K::CONTINUE_STMT {
            if let Some(target) = self.loop_stack.last() {
                if let Some(ref cont_lbl) = target.continue_lbl {
                    if self.goto_targets.contains_key(cont_lbl) {
                        return self.emit_goto_jump(cont_lbl, stmt.extent().start_offset);
                    }
                    let label = Some(cont_lbl.clone());
                    return Ok(vec![if target.continue_uses_break {
                        RustStmt::Break { label }
                    } else {
                        RustStmt::Continue { label }
                    }]);
                }
            }
            return Ok(vec![RustStmt::Continue { label: None }]);
        }

        if k == K::GOTO_STMT {
            let Some(lbl) = self.goto_target_label(stmt) else {
                return Err(format!("Unresolved GOTO_STMT at line {}", stmt.location().line));
            };
            return self.emit_goto_jump(&lbl, stmt.extent().start_offset);
        }

        if matches!(k, K::LABEL_STMT | K::CASE_STMT | K::DEFAULT_STMT) {
            let Some(sub) = stmt.children().last().copied() else {
                return Ok(Vec::new());
            };
            return self.translate_stmt(sub);
        }

        if k == K::VAR_DECL {
            return self.translate_var_decl(stmt);
        }

        if k == K::RETURN_STMT {
            return self.translate_return_stmt(stmt);
        }

        if k == K::IF_STMT {
            return self.translate_if_stmt(stmt);
        }

        if k == K::WHILE_STMT {
            return self.translate_while_stmt(stmt);
        }

        if k == K::DO_STMT {
            return self.translate_do_stmt(stmt);
        }

        if k == K::FOR_STMT {
            return self.translate_for_stmt(stmt);
        }

        if k == K::CXX_FOR_RANGE_STMT {
            return self.translate_for_range_stmt(stmt);
        }

        if k == K::DECL_STMT {
            return self.translate_decl_stmt(stmt);
        }

        if is_check_switch(stmt) {
            if let Ok(cond_node) = extract_check_condition(stmt) {
                let cond_rust = self.translate_bool_expr(cond_node)?;
                return Ok(vec![RustStmt::Assert(cond_rust)]);
            }
            let void_ti = TypeInfo::void();
            let r_expr = self.emit_value_thunk(stmt, &void_ti)?;
            return Ok(vec![RustStmt::Expr(r_expr)]);
        }

        if k == K::SWITCH_STMT {
            return self.translate_switch_stmt(stmt);
        }

        if matches!(
            k,
            K::CXX_DELETE_EXPR | K::CXX_NEW_EXPR | K::CXX_THROW_EXPR | K::ASM_STMT
        ) {
            let void_ti = TypeInfo::void();
            let r_expr = self.emit_value_thunk(stmt, &void_ti)?;
            return Ok(vec![RustStmt::Expr(r_expr)]);
        }

        if k == K::PAREN_EXPR
            || (matches!(k, K::CSTYLE_CAST_EXPR | K::CXX_STATIC_CAST_EXPR)
                && stmt.ty().canonical().kind() == TK::VOID)
        {
            let ch = expr_children(stmt);
            if ch.len() == 1 {
                return self.translate_stmt(ch[0]);
            }
        }

        if k == K::STMT_EXPR && self.stmt_expr_needs_block_lowering(stmt) {
            return self.translate_stmt_expr_stmt(stmt);
        }

        if matches!(
            k,
            K::INTEGER_LITERAL
                | K::FLOATING_LITERAL
                | K::STRING_LITERAL
                | K::CHARACTER_LITERAL
                | K::CXX_BOOL_LITERAL_EXPR
                | K::CXX_NULL_PTR_LITERAL_EXPR
                | K::GNU_NULL_EXPR
        ) {
            return Ok(Vec::new());
        }

        if matches!(
            k,
            K::CALL_EXPR
                | K::UNEXPOSED_EXPR
                | K::BINARY_OPERATOR
                | K::COMPOUND_ASSIGN_OPERATOR
                | K::UNARY_OPERATOR
                | K::UNARY_EXPR
                | K::PAREN_EXPR
                | K::CSTYLE_CAST_EXPR
                | K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CXX_CONST_CAST_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR
                | K::CXX_TEMPORARY_OBJECT_EXPR
                | K::COMPOUND_LITERAL_EXPR
                | K::CONDITIONAL_OPERATOR
                | K::STMT_EXPR
                | K::DECL_REF_EXPR
        ) {
            return self.translate_expr_stmt(stmt);
        }

        Err(format!("Unsupported statement kind: {:?} at line {}", k, stmt.location().line))
    }

    fn translate_return_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        let Some(&expr) = ch.first() else {
            return Ok(vec![RustStmt::Return(None)]);
        };
        if self.sig.ret_info.category == TypeCategory::Record {
            let call_rust = self.emit_record_out_thunk(expr, "__oxid_out")?;
            return Ok(vec![RustStmt::Expr(call_rust), RustStmt::Return(None)]);
        }
        let e_clean = analyzer::strip_implicit(expr);
        let next_ctx = if matches!(
            self.sig.ret_info.category,
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
        ) && !crate::kernel::is_independent_ptr_load(expr)
        {
            self.eval_ctx.with_return_expr(true)
        } else {
            self.eval_ctx
        };
        let r_expr = self.with_eval_ctx(next_ctx, |this| {
            if matches!(
                this.sig.ret_info.category,
                TypeCategory::ConstRef | TypeCategory::MutRef
            ) {
                if this.sig.ret_info.pointee_ty.is_empty() {
                    if matches!(
                        e_clean.kind(),
                        K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR
                    ) {
                        Ok(RustExpr::null_ptr(true, this.sig.ret_info.nominal_ty.clone()))
                    } else if e_clean.kind() == K::DECL_REF_EXPR
                        && e_clean
                            .referenced()
                            .and_then(|rc| this.env.get(&rc.usr()))
                            .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                    {
                        let r = this.translate_expr(expr)?;
                        if r.ends_with_no_arg_method("into_mut")
                            || r.ends_with_no_arg_method("reborrow")
                        {
                            Ok(r)
                        } else {
                            Ok(r.method("into_mut"))
                        }
                    } else if this.is_direct_oxidized_call(e_clean) {
                        let r = this.translate_expr(e_clean)?;
                        let tsig_opt = e_clean
                            .referenced()
                            .and_then(|rc| this.sig_by_usr.get(&rc.usr()))
                            .cloned();
                        let target_is_mut = tsig_opt
                            .as_ref()
                            .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef);
                        let mut out = if target_is_mut { r } else { r.method("reborrow") };
                        if let Some(tsig) = tsig_opt {
                            let ret_nom = &this.sig.ret_info.nominal_ty;
                            if !ret_nom.is_empty()
                                && tsig.ret_info.nominal_ty != *ret_nom
                                && !out.ends_with_upcast(ret_nom)
                                && (tsig.ret_info.base_nominals.contains(ret_nom)
                                    || (this.sig.ret_info.pointee_ty.is_empty()
                                        && (ret_nom == "CppType_void"
                                            || (crate::kernel::is_c_mode()
                                                && tsig.ret_info.nominal_ty == "CppType_void"))
                                        && (!tsig.ret_info.points_to_code
                                            || crate::kernel::is_c_mode())))
                            {
                                this.upcasts
                                    .insert((tsig.ret_info.nominal_ty.clone(), ret_nom.clone()));
                                out = out.upcast(ret_nom.clone());
                            }
                        }
                        Ok(out)
                    } else {
                        this.emit_value_thunk(expr, &this.sig.ret_info)
                    }
                } else {
                    this.emit_value_thunk(expr, &this.sig.ret_info)
                }
            } else {
                // A const method's `T*` result (`const_view_result`) is
                // produced by a thunk typed as the view, which borrows
                // `this` shared; the expression's own `T*` type would ask
                // for an exclusive `this` the method does not have.
                let view_thunk = this.sig.const_view_result
                    && !this.is_direct_oxidized_call(e_clean)
                    && !matches!(e_clean.kind(), K::DECL_REF_EXPR | K::CXX_NULL_PTR_LITERAL_EXPR)
                    && classify_type(expr.ty()).is_ok_and(|t| t.category == TypeCategory::MutRef);
                let mut r = if view_thunk {
                    this.emit_value_thunk(expr, &this.sig.ret_info)?
                } else if this.sig.ret_info.category == TypeCategory::Ptr
                    && e_clean.kind() == K::CXX_NULL_PTR_LITERAL_EXPR
                {
                    RustExpr::null_ptr(false, this.sig.ret_info.nominal_ty.clone())
                } else {
                    this.translate_expr(expr)?
                };
                if this.sig.ret_info.category == TypeCategory::Ptr {
                    if !r.contains_no_arg_method("into_ptr") && !r.contains_no_arg_method("as_ptr") {
                        if this.is_direct_oxidized_call(e_clean) {
                            if let Some(tsig) = e_clean
                                .referenced()
                                .and_then(|rc| this.sig_by_usr.get(&rc.usr()))
                                .cloned()
                            {
                                if tsig.ret_info.category == TypeCategory::MutRef {
                                    r = r.method("into_ptr");
                                }
                                let ret_nom = &this.sig.ret_info.nominal_ty;
                                if !ret_nom.is_empty()
                                    && tsig.ret_info.nominal_ty != *ret_nom
                                    && !r.ends_with_upcast(ret_nom)
                                    && (tsig.ret_info.base_nominals.contains(ret_nom)
                                        || (this.sig.ret_info.pointee_ty.is_empty()
                                            && (ret_nom == "CppType_void"
                                                || crate::kernel::is_c_mode())
                                            && (!tsig.ret_info.points_to_code
                                                || crate::kernel::is_c_mode())))
                                {
                                    this.upcasts
                                        .insert((tsig.ret_info.nominal_ty.clone(), ret_nom.clone()));
                                    r = r.upcast(ret_nom.clone());
                                }
                            }
                        } else if e_clean.kind() == K::DECL_REF_EXPR {
                            if e_clean
                                .referenced()
                                .and_then(|rc| this.env.get(&rc.usr()))
                                .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                            {
                                r = r.method("into_ptr");
                            }
                        }
                    }
                }
                if crate::kernel::is_c_mode() {
                    if let Ok(e_ti) = classify_type(expr.ty()) {
                        let ret_ti = &this.sig.ret_info;
                        if matches!(ret_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                            && ret_ti.pointee_ty.is_empty()
                            && matches!(e_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                            && !ret_ti.nominal_ty.is_empty()
                            && !e_ti.nominal_ty.is_empty()
                            && e_ti.nominal_ty != ret_ti.nominal_ty
                            && !r.ends_with_upcast(&ret_ti.nominal_ty)
                        {
                            this.upcasts.insert((e_ti.nominal_ty, ret_ti.nominal_ty.clone()));
                            r = r.upcast(ret_ti.nominal_ty.clone());
                        } else if matches!(
                            ret_ti.category,
                            TypeCategory::Int
                                | TypeCategory::Uint
                                | TypeCategory::Float
                                | TypeCategory::Enum
                        ) && matches!(
                            e_ti.category,
                            TypeCategory::Bool
                                | TypeCategory::Int
                                | TypeCategory::Uint
                                | TypeCategory::Float
                                | TypeCategory::Enum
                        ) && e_ti.rust_scalar_ty != ret_ti.rust_scalar_ty
                        {
                            r = r.cast(RustType::scalar(&ret_ti.rust_scalar_ty)).paren();
                        }
                    }
                }
                Ok(r)
            }
        })?;
        Ok(vec![RustStmt::Return(Some(r_expr))])
    }

    fn translate_if_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        if ch.len() < 2 {
            return Err("Malformed IF_STMT".to_string());
        }
        let init_semi = self.find_header_init_semi(stmt);
        let has_init = ch[0].kind() != K::VAR_DECL
            && (ch.len() >= 4
                || matches!(ch[0].kind(), K::DECL_STMT | K::NULL_STMT)
                || ch.get(1).is_some_and(|c| c.kind() == K::VAR_DECL)
                || init_semi.is_some_and(|so| ch[0].extent().start_offset < so));
        if has_init || ch[0].kind() == K::VAR_DECL {
            return self.with_lexical_scope(|this| {
                let mut block = Vec::new();
                let rest = if has_init {
                    block.extend(this.translate_stmt(ch[0])?);
                    &ch[1..]
                } else {
                    &ch[..]
                };
                if rest.len() < 2 {
                    return Err("Malformed IF_STMT after init".to_string());
                }
                // libclang emits both the condition `VAR_DECL` and the
                // synthesized boolean conversion expression before the
                // branch statements.
                let (cond_rust, branches) = if rest[0].kind() == K::VAR_DECL {
                    if rest.len() < 3 {
                        return Err("Malformed IF_STMT condition decl".to_string());
                    }
                    block.extend(this.translate_var_decl(rest[0])?);
                    let b = this
                        .env
                        .get(&rest[0].usr())
                        .cloned()
                        .ok_or_else(|| "Missing condition var in env".to_string())?;
                    let cond = this
                        .cond_var_bool_expr(rest[0], &b)
                        .or_else(|_| this.translate_bool_expr(rest[1]))?;
                    (cond, &rest[2..])
                } else {
                    (this.translate_bool_expr(rest[0])?, &rest[1..])
                };
                let then_body = this.translate_scoped_branch(branches[0])?;
                let else_body = if branches.len() >= 2 {
                    Some(this.translate_scoped_branch(branches[1])?)
                } else {
                    None
                };
                block.push(RustStmt::If { cond: cond_rust, then_body, else_body });
                Ok(vec![RustStmt::Block(block)])
            });
        }
        let cond_rust = self.translate_bool_expr(ch[0])?;
        let then_body = self.translate_scoped_branch(ch[1])?;
        let else_body = if ch.len() >= 3 {
            Some(self.translate_scoped_branch(ch[2])?)
        } else {
            None
        };
        Ok(vec![RustStmt::If { cond: cond_rust, then_body, else_body }])
    }

    fn translate_while_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        if ch.len() < 2 {
            return Err("Malformed WHILE_STMT".to_string());
        }
        let lp_lbl = self.needs_loop_label(stmt).then(|| self.alloc_loop_label());
        if ch[0].kind() == K::VAR_DECL {
            if ch.len() < 3 {
                return Err("Malformed WHILE_STMT condition decl".to_string());
            }
            let target = LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: lp_lbl.clone(),
                continue_uses_break: false,
            };
            return self.with_lexical_scope(|this| {
                this.with_loop_target(target, |this| {
                    let mut body = this.translate_var_decl(ch[0])?;
                    let b = this
                        .env
                        .get(&ch[0].usr())
                        .cloned()
                        .ok_or_else(|| "Missing condition var in env".to_string())?;
                    let cond_rust = this
                        .cond_var_bool_expr(ch[0], &b)
                        .or_else(|_| this.translate_bool_expr(ch[1]))?;
                    body.push(RustStmt::InlineIf {
                        cond: cond_rust.paren().not(),
                        body: vec![InlineStmt::Break { label: None }],
                    });
                    body.extend(this.translate_scoped_branch(ch[2])?);
                    Ok(vec![RustStmt::Loop { label: lp_lbl, body }])
                })
            });
        }
        let cond_rust = self.translate_bool_expr(ch[0])?;
        let body = self.with_loop_target(
            LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: lp_lbl.clone(),
                continue_uses_break: false,
            },
            |this| this.translate_scoped_branch(ch[1]),
        )?;
        Ok(vec![RustStmt::While { label: lp_lbl, cond: cond_rust, body }])
    }

    fn translate_do_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        if ch.len() < 2 {
            return Err("Malformed DO_STMT".to_string());
        }
        let lp_lbl = self.needs_loop_label(stmt).then(|| self.alloc_loop_label());
        let wrap_body = Self::has_unscoped_continue(ch[0]);
        let body_lbl = wrap_body.then(|| self.alloc_loop_label());
        let inner_body = self.with_loop_target(
            LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: if wrap_body { body_lbl.clone() } else { lp_lbl.clone() },
                continue_uses_break: wrap_body,
            },
            |this| this.translate_scoped_branch(ch[0]),
        )?;
        let cond_rust = self.translate_bool_expr(ch[1])?;
        let mut body = match body_lbl {
            Some(bl) => vec![RustStmt::LabeledBlock { label: bl, body: inner_body }],
            None => inner_body,
        };
        body.push(RustStmt::InlineIf {
            cond: cond_rust.paren().not(),
            body: vec![InlineStmt::Break { label: None }],
        });
        Ok(vec![RustStmt::Loop { label: lp_lbl, body }])
    }

    /// libclang omits an absent init, condition or increment from `FOR_STMT`
    /// children; when fewer than three parts are present, the two `;` of the
    /// header say which is which.
    fn parse_for_header(
        &self,
        stmt: Cursor<'tu>,
        parts: &[Cursor<'tu>],
    ) -> (Option<Cursor<'tu>>, Option<Cursor<'tu>>, Option<Cursor<'tu>>, Option<Cursor<'tu>>) {
        let (mut init, mut cond_decl, mut cond, mut inc) = (None, None, None, None);
        if parts.len() == 3 && !parts.iter().any(|p| p.kind() == K::VAR_DECL) {
            return (Some(parts[0]), None, Some(parts[1]), Some(parts[2]));
        }
        let toks = self.tu.tokens(stmt.extent());
        let mut semis = Vec::new();
        if toks.first().is_some_and(|t| t.spelling == "for") {
            let mut depth = 0i32;
            for t in &toks {
                match t.spelling.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    ";" if depth == 1 => semis.push(t.start_offset),
                    _ => {}
                }
                if semis.len() == 2 {
                    break;
                }
            }
        }
        if semis.len() == 2 {
            for &c in parts {
                let at = c.extent().start_offset;
                if at < semis[0] {
                    init = Some(c);
                } else if at < semis[1] {
                    if c.kind() == K::VAR_DECL {
                        cond_decl = Some(c);
                    } else {
                        cond = Some(c);
                    }
                } else {
                    inc = Some(c);
                }
            }
        } else {
            match parts.len() {
                0 => {}
                1 => {
                    if parts[0].kind() == K::DECL_STMT
                        || parts[0].ty().canonical().kind() == TK::VOID
                    {
                        init = Some(parts[0]);
                    } else {
                        cond = Some(parts[0]);
                    }
                }
                2 => {
                    let p0_is_init = parts[0].kind() == K::DECL_STMT
                        || parts[0].ty().canonical().kind() == TK::VOID
                        || (parts[0].kind() == K::BINARY_OPERATOR
                            && parts[0].binary_operator_spelling() == "="
                            && (parts[1].kind() != K::BINARY_OPERATOR
                                || parts[1].binary_operator_spelling() != "="));
                    if p0_is_init {
                        init = Some(parts[0]);
                        if parts[1].ty().canonical().kind() == TK::VOID {
                            inc = Some(parts[1]);
                        } else {
                            cond = Some(parts[1]);
                        }
                    } else {
                        cond = Some(parts[0]);
                        inc = Some(parts[1]);
                    }
                }
                _ => {}
            }
        }
        (init, cond_decl, cond, inc)
    }

    fn translate_for_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        let Some((&body, parts)) = ch.split_last() else {
            return Err("Malformed FOR_STMT".to_string());
        };
        let (init, cond_decl, cond, inc) = self.parse_for_header(stmt, parts);
        // The init declaration's scope ends with the loop.
        self.with_lexical_scope(|this| {
            let mut block = Vec::new();
            if let Some(init) = init {
                block.extend(this.translate_stmt(init)?);
            }
            let single_pass_inc = inc.is_some_and(|i| this.is_single_pass_for_inc_goto(i, body));
            let lp_lbl = (single_pass_inc || this.needs_loop_label(stmt))
                .then(|| this.alloc_loop_label());
            let mut cond_decl_stmts = Vec::new();
            if let Some(cd) = cond_decl {
                cond_decl_stmts.extend(this.translate_var_decl(cd)?);
                let b = this
                    .env
                    .get(&cd.usr())
                    .cloned()
                    .ok_or_else(|| "Missing for-condition var in env".to_string())?;
                let cond_rust = this
                    .cond_var_bool_expr(cd, &b)
                    .or_else(|_| {
                        cond.map_or(Err("no cond".to_string()), |c| this.translate_bool_expr(c))
                    })?;
                cond_decl_stmts.push(RustStmt::InlineIf {
                    cond: cond_rust.paren().not(),
                    body: vec![InlineStmt::Break { label: None }],
                });
            }
            // `loop` rather than `while true`: rustc knows the former
            // never completes, so a body that only returns typechecks.
            let while_cond = if cond_decl.is_some() {
                None
            } else {
                match cond {
                    Some(c) => Some(this.translate_bool_expr(c)?),
                    None => None,
                }
            };
            let wrap_body =
                !single_pass_inc && inc.is_some() && Self::has_unscoped_continue(body);
            let body_lbl = wrap_body.then(|| this.alloc_loop_label());
            let inner_body = this.with_loop_target(
                LoopTarget {
                    break_lbl: lp_lbl.clone(),
                    continue_lbl: if wrap_body { body_lbl.clone() } else { lp_lbl.clone() },
                    continue_uses_break: wrap_body,
                },
                |this| {
                    if body.kind() == K::COMPOUND_STMT {
                        this.translate_compound(body)
                    } else {
                        this.translate_stmt(body)
                    }
                },
            )?;
            let inc_stmts = if single_pass_inc {
                vec![RustStmt::Break { label: lp_lbl.clone() }]
            } else {
                match inc {
                    Some(i) => this.translate_stmt(i)?,
                    None => Vec::new(),
                }
            };
            let mut loop_body = cond_decl_stmts;
            match body_lbl {
                Some(bl) => loop_body.push(RustStmt::LabeledBlock { label: bl, body: inner_body }),
                None => loop_body.extend(inner_body),
            }
            loop_body.extend(inc_stmts);
            let loop_stmt = match while_cond {
                Some(cond) => RustStmt::While { label: lp_lbl, cond, body: loop_body },
                None => RustStmt::Loop { label: lp_lbl, body: loop_body },
            };
            block.push(loop_stmt);
            Ok(vec![RustStmt::Block(block)])
        })
    }

    fn translate_decl_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let mut out = Vec::new();
        for decl in stmt.children() {
            // A type, alias or namespace introduced in the body (the
            // local `struct` of `TRACE_EVENT`, a `using`, a
            // `static_assert`) declares and runs nothing; a later use of
            // the type is translated where it occurs.
            if matches!(
                decl.kind(),
                K::STRUCT_DECL
                    | K::CLASS_DECL
                    | K::UNION_DECL
                    | K::ENUM_DECL
                    | K::TYPEDEF_DECL
                    | K::TYPE_ALIAS_DECL
                    | K::NAMESPACE_ALIAS
                    | K::USING_DIRECTIVE
                    | K::USING_DECLARATION
                    | K::STATIC_ASSERT
                    | K::FUNCTION_DECL
            ) {
                continue;
            }
            if decl.kind() == K::UNEXPOSED_DECL {
                if self.tu.tokens(decl.extent()).iter().any(|t| t.spelling == "[") {
                    out.extend(self.translate_decomposition_decl(decl)?);
                }
                continue;
            }
            if decl.kind() != K::VAR_DECL {
                return Err(format!("Unsupported decl in DECL_STMT: {:?}", decl.kind()));
            }
            out.extend(self.translate_var_decl(decl)?);
        }
        Ok(out)
    }

    fn translate_switch_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        if ch.len() < 2 {
            return Err("Malformed SWITCH_STMT".to_string());
        }
        let init_semi = self.find_header_init_semi(stmt);
        let has_init = ch[0].kind() != K::VAR_DECL
            && (ch.len() >= 3
                || matches!(ch[0].kind(), K::DECL_STMT | K::NULL_STMT)
                || ch.get(1).is_some_and(|c| c.kind() == K::VAR_DECL)
                || init_semi.is_some_and(|so| ch[0].extent().start_offset < so));
        // LLVM 21 libclang omits `SwitchStmt::getInit()` from `children()`;
        // recover any init `VAR_DECL` declared before `init_semi` via its
        // references in the condition or body.
        let mut recovered_inits: Vec<Cursor<'tu>> = Vec::new();
        if !has_init {
            if let Some(semi_off) = init_semi {
                let sw_start = stmt.extent().start_offset;
                let mut seen_init_usrs = HashSet::new();
                for n in stmt.walk() {
                    if n.kind() == K::DECL_REF_EXPR {
                        if let Some(r) = n.referenced() {
                            if r.kind() == K::VAR_DECL
                                && !self.env.contains_key(&r.usr())
                                && r.extent().start_offset >= sw_start
                                && r.extent().end_offset <= semi_off
                                && seen_init_usrs.insert(r.usr())
                            {
                                recovered_inits.push(r);
                            }
                        }
                    }
                }
                recovered_inits.sort_by_key(|v| v.extent().start_offset);
            }
        }
        let has_init_scope = has_init || !recovered_inits.is_empty();
        self.with_lexical_scope(|this| {
            let mut out = Vec::new();
            if has_init_scope {
                if has_init {
                    out.extend(this.translate_stmt(ch[0])?);
                } else {
                    for init_v in &recovered_inits {
                        out.extend(this.translate_var_decl(*init_v)?);
                    }
                }
            }
            let rest = if has_init { &ch[1..] } else { &ch[..] };
            if rest.len() < 2 {
                return Err("Malformed SWITCH_STMT after init".to_string());
            }
            let (cond_rust, body_stmt) = if rest[0].kind() == K::VAR_DECL {
                if rest.len() < 3 {
                    return Err("Malformed SWITCH_STMT condition decl".to_string());
                }
                out.extend(this.translate_var_decl(rest[0])?);
                let b = this
                    .env
                    .get(&rest[0].usr())
                    .cloned()
                    .ok_or_else(|| "Missing switch condition var in env".to_string())?;
                (RustExpr::ident(b.rust_name), rest[2])
            } else {
                (this.translate_expr(rest[0])?, rest[1])
            };
            let mut pre_arm_decls: Vec<Cursor<'tu>> = Vec::new();
            let mut arms: Vec<Vec<Cursor<'tu>>> = Vec::new();
            for mut item in body_stmt.children() {
                if matches!(item.kind(), K::CASE_STMT | K::DEFAULT_STMT) {
                    while matches!(item.kind(), K::CASE_STMT | K::DEFAULT_STMT) {
                        let sub = item.children();
                        let Some(&last) = sub.last() else {
                            break;
                        };
                        item = last;
                    }
                    arms.push(vec![item]);
                } else if arms.is_empty() && item.kind() == K::DECL_STMT {
                    pre_arm_decls.push(item);
                } else {
                    if arms.is_empty() {
                        arms.push(Vec::new());
                    }
                    arms.last_mut().unwrap().push(item);
                }
            }
            // Lower `switch` to a labeled block (never a `loop`) so an
            // enclosing loop's `continue;` cannot accidentally target the
            // switch and borrowck sees single-pass execution.
            let sw_lbl = this.alloc_loop_label();
            let (prev_cont, prev_uses_break) = this
                .loop_stack
                .last()
                .map(|t| (t.continue_lbl.clone(), t.continue_uses_break))
                .unwrap_or((None, false));
            let sw_body = this.with_loop_target(
                LoopTarget {
                    break_lbl: Some(sw_lbl.clone()),
                    continue_lbl: prev_cont,
                    continue_uses_break: prev_uses_break,
                },
                |this| -> Result<Vec<RustStmt>, String> {
                    let mut sw_body = Vec::new();
                    for d_stmt in pre_arm_decls {
                        sw_body.extend(this.translate_stmt(d_stmt)?);
                    }
                    sw_body.push(RustStmt::Let {
                        pattern: LetPattern::mut_ident("__oxid_sw"),
                        ty: None,
                        init: Some(cond_rust.paren().cast(RustType::scalar("i64"))),
                    });
                    for (arm_idx, arm_stmts) in arms.iter().enumerate() {
                        let mut arm_body = Vec::new();
                        for &s in arm_stmts {
                            if s.kind() == K::COMPOUND_STMT {
                                arm_body.push(RustStmt::Block(this.translate_compound(s)?));
                            } else {
                                arm_body.extend(this.translate_stmt(s)?);
                            }
                        }
                        arm_body.push(RustStmt::assign(
                            "__oxid_sw",
                            "=",
                            RustExpr::literal(format!("{}i64", arm_idx + 1)),
                        ));
                        sw_body.push(RustStmt::If {
                            cond: RustExpr::ident("__oxid_sw")
                                .binary("==", RustExpr::literal(format!("{arm_idx}i64"))),
                            then_body: arm_body,
                            else_body: None,
                        });
                    }
                    Ok(sw_body)
                },
            )?;
            out.push(RustStmt::LabeledBlock { label: sw_lbl, body: sw_body });
            if has_init_scope {
                Ok(vec![RustStmt::Block(out)])
            } else {
                Ok(out)
            }
        })
    }

    fn try_translate_local_assign_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Option<Vec<RustStmt>>, String> {
        let ch = stmt.children();
        if ch.len() != 2 {
            return Ok(None);
        }
        let (lhs, rhs) = (ch[0], ch[1]);
        let op = stmt.binary_operator_spelling();
        if op.is_empty()
            || !matches!(
                op.as_str(),
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
            )
            || lhs.kind() != K::DECL_REF_EXPR
        {
            return Ok(None);
        }
        let Some(r) = lhs.referenced() else {
            return Ok(None);
        };
        let Some(b) = self.env.get(&r.usr()).cloned() else {
            return Ok(None);
        };
        let is_ptr_var = b.type_info.pointee_ty.is_empty()
            && matches!(b.type_info.category, TypeCategory::Ptr | TypeCategory::MutRef);
        if !(matches!(
            b.type_info.category,
            TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float
                | TypeCategory::Enum
        ) || (op == "=" && is_ptr_var))
        {
            return Ok(None);
        }
        if b.type_info.category == TypeCategory::Bool && op != "=" {
            let r_bool = self.translate_bool_expr(rhs)?;
            if matches!(op.as_str(), "|=" | "&=" | "^=") {
                return Ok(Some(vec![RustStmt::assign(b.rust_name, op, r_bool)]));
            }
            let bin_op = &op[..op.len() - 1];
            let lhs_i64 = RustExpr::ident(b.rust_name.clone())
                .cast(RustType::scalar("i64"))
                .paren();
            let rhs_i64 = r_bool.cast(RustType::scalar("i64")).paren();
            return Ok(Some(vec![RustStmt::assign(
                b.rust_name,
                "=",
                lhs_i64.binary(bin_op, rhs_i64).paren().binary("!=", RustExpr::literal("0")),
            )]));
        }
        let next_ctx = if is_ptr_var && self.expr_borrows_this_or_local(rhs) {
            self.eval_ctx.with_local_ref_init(true)
        } else {
            self.eval_ctx
        };
        let mut r_rhs = self.with_eval_ctx(next_ctx, |this| this.translate_expr(rhs))?;
        if b.type_info.category == TypeCategory::MutRef {
            let rhs_clean = analyzer::strip_implicit(rhs);
            if rhs_clean.kind() == K::DECL_REF_EXPR
                && rhs_clean
                    .referenced()
                    .and_then(|rc| self.env.get(&rc.usr()))
                    .is_some_and(|rb| rb.type_info.category == TypeCategory::MutRef)
                && !r_rhs.ends_with_no_arg_method("reborrow")
                && !r_rhs.ends_with_no_arg_method("into_mut")
            {
                r_rhs = r_rhs.method("reborrow");
            }
        }
        if op != "=" {
            let lhs_ty = &b.type_info.rust_scalar_ty;
            let rhs_cat = classify_type(rhs.ty())
                .map(|t| t.category)
                .unwrap_or(TypeCategory::Int);
            if matches!(
                b.type_info.category,
                TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum
            ) {
                let bin_op = &op[..op.len() - 1];
                if rhs_cat == TypeCategory::Float && matches!(bin_op, "+" | "-" | "*" | "/" | "%") {
                    let lhs_f64 = RustExpr::ident(b.rust_name.clone())
                        .cast(RustType::scalar("f64"))
                        .paren();
                    let rhs_f64 = r_rhs.cast(RustType::scalar("f64")).paren();
                    return Ok(Some(vec![RustStmt::assign(
                        b.rust_name,
                        "=",
                        lhs_f64
                            .binary(bin_op, rhs_f64)
                            .paren()
                            .cast(RustType::scalar(lhs_ty)),
                    )]));
                }
                if matches!(op.as_str(), "<<=" | ">>=") {
                    return Ok(Some(vec![RustStmt::assign(
                        b.rust_name,
                        op,
                        r_rhs.paren().cast(RustType::scalar("u32")),
                    )]));
                }
                return Ok(Some(vec![RustStmt::assign(
                    b.rust_name,
                    op,
                    r_rhs.paren().cast(RustType::scalar(lhs_ty)),
                )]));
            }
            if b.type_info.category == TypeCategory::Float {
                let cast_src = if rhs_cat == TypeCategory::Bool {
                    r_rhs.cast(RustType::scalar("u8")).paren()
                } else {
                    r_rhs.paren()
                };
                return Ok(Some(vec![RustStmt::assign(
                    b.rust_name,
                    op,
                    cast_src.cast(RustType::scalar(lhs_ty)),
                )]));
            }
        }
        if op == "=" && crate::kernel::is_c_mode() {
            if let Ok(rhs_ti) = classify_type(rhs.ty()) {
                if is_ptr_var
                    && matches!(rhs_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                    && !b.type_info.nominal_ty.is_empty()
                    && !rhs_ti.nominal_ty.is_empty()
                    && rhs_ti.nominal_ty != b.type_info.nominal_ty
                    && !r_rhs.ends_with_upcast(&b.type_info.nominal_ty)
                {
                    self.upcasts
                        .insert((rhs_ti.nominal_ty, b.type_info.nominal_ty.clone()));
                    r_rhs = r_rhs.upcast(b.type_info.nominal_ty.clone());
                } else if matches!(
                    b.type_info.category,
                    TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && matches!(
                    rhs_ti.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && rhs_ti.rust_scalar_ty != b.type_info.rust_scalar_ty
                {
                    r_rhs = r_rhs.cast(RustType::scalar(&b.type_info.rust_scalar_ty)).paren();
                }
            }
        }
        Ok(Some(vec![RustStmt::assign(b.rust_name, op, r_rhs)]))
    }

    fn translate_expr_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let k = stmt.kind();
        if matches!(k, K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR) {
            if let Some(stmts) = self.try_translate_local_assign_stmt(stmt)? {
                return Ok(stmts);
            }
        }
        let stmt_ti = classify_type(stmt.ty()).unwrap_or_else(|_| TypeInfo::void());
        if (matches!(
            stmt_ti.category,
            TypeCategory::Record
                | TypeCategory::ScopedRecord
                | TypeCategory::MutRef
                | TypeCategory::ConstRef
                | TypeCategory::Ptr
        ) && !self.is_direct_oxidized_call(analyzer::strip_implicit(stmt)))
            || matches!(
                k,
                K::BINARY_OPERATOR
                    | K::COMPOUND_ASSIGN_OPERATOR
                    | K::UNARY_OPERATOR
                    | K::UNARY_EXPR
                    | K::PAREN_EXPR
                    | K::CSTYLE_CAST_EXPR
                    | K::CXX_STATIC_CAST_EXPR
                    | K::CXX_REINTERPRET_CAST_EXPR
                    | K::CXX_CONST_CAST_EXPR
                    | K::CXX_FUNCTIONAL_CAST_EXPR
                    | K::CXX_TEMPORARY_OBJECT_EXPR
                    | K::COMPOUND_LITERAL_EXPR
                    | K::STMT_EXPR
                    | K::DECL_REF_EXPR
            )
        {
            let void_ti = TypeInfo::void();
            let r_expr = self.emit_value_thunk(stmt, &void_ti)?;
            return Ok(vec![RustStmt::Expr(r_expr)]);
        }
        let r_expr = self.translate_expr(stmt)?;
        Ok(vec![RustStmt::Expr(r_expr)])
    }

    pub(super) fn translate_var_decl(
        &mut self,
        decl: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let mut out = Vec::new();
        if decl.is_thread_local() {
            let mentions_local = decl.walk().into_iter().any(|n| {
                n.kind() == K::CXX_THIS_EXPR
                    || (n.kind() == K::DECL_REF_EXPR
                        && n.referenced()
                            .is_some_and(|r| self.env.contains_key(&r.usr())))
            });
            if mentions_local {
                let void_ti = TypeInfo::void();
                let init_call = self.emit_value_thunk(decl, &void_ti)?;
                out.push(RustStmt::Expr(init_call));
            }
            return Ok(out);
        }
        if decl.storage_class() == StorageClass::STATIC {
            let mentions_local = decl.walk().into_iter().any(|n| {
                n.kind() == K::CXX_THIS_EXPR
                    || (n.kind() == K::DECL_REF_EXPR
                        && n.referenced()
                            .is_some_and(|r| self.env.contains_key(&r.usr())))
            });
            let decl_usr = decl.usr();
            let acc = analyzer::var_static_access_in_scope(
                self.fn_cursor,
                Some(self.fn_cursor),
                decl,
            );
            self.local_static_info.insert(decl_usr.clone(), (mentions_local, acc));
            if mentions_local {
                let void_ti = TypeInfo::void();
                let init_call = self.emit_value_thunk(decl, &void_ti)?;
                out.push(RustStmt::Expr(init_call));
            }
            if !analyzer::is_safe_static_var(decl) {
                let has_ref = self.fn_cursor.walk().into_iter().any(|n| {
                    n.kind() == K::DECL_REF_EXPR
                        && n.referenced().is_some_and(|r| r.usr() == decl_usr)
                });
                if !has_ref {
                    let sr = analyzer::strip_ref(decl.ty());
                    let inner_ty = if analyzer::type_has_attr(sr, "rust::lazy_lock")
                        && sr.canonical().num_template_arguments() > 0
                    {
                        sr.canonical().template_argument_type(0).unwrap_or(sr)
                    } else {
                        sr
                    };
                    match analyzer::decide_lazy_lock_sync(inner_ty, mentions_local, false) {
                        analyzer::StaticSyncCheck::Sync => {}
                        analyzer::StaticSyncCheck::NotSync => {
                            out.push(RustStmt::Expr(RustExpr::call_turbofish(
                                "require_sync_value",
                                vec!["*mut ()".to_string()],
                                Vec::new(),
                            )));
                        }
                        analyzer::StaticSyncCheck::Undecided => {
                            return Err(format!("unverified_sync_static:{}", decl.spelling()));
                        }
                    }
                }
            }
            return Ok(out);
        }
        let mut v_ti = classify_type(decl.ty())?;
        if v_ti.category == TypeCategory::Void {
            v_ti = TypeInfo::scalar(TypeCategory::Uint, "u8");
        }
        if v_ti.category == TypeCategory::Ptr
            && v_ti.pointee_ty.is_empty()
            && crate::kernel::fn_deallocates_usr(self.fn_cursor, &decl.usr())
        {
            v_ti.category = TypeCategory::MutRef;
        }
        self.register_type(&v_ti);
        let u = decl.usr();
        let v_name = self.unique_local_name(&decl.spelling(), &u);
        if v_ti.category == TypeCategory::Record {
            let init_is_lifetimebound = expr_children(decl).into_iter().any(|e| {
                let c = analyzer::strip_implicit(e);
                c.kind() == K::CALL_EXPR && analyzer::call_is_lifetimebound(c)
            });
            let init_borrows_lambda = expr_children(decl).into_iter().any(|e| {
                e.walk().into_iter().any(|n| {
                    n.kind() == K::LAMBDA_EXPR
                        && n.ty()
                            .fields()
                            .into_iter()
                            .any(|f| analyzer::is_non_owning_type(f.ty()))
                })
            });
            let is_lock_guard = analyzer::type_has_attr(decl.ty(), "rust::lock_guard");
            let is_lock_release = analyzer::type_has_attr(decl.ty(), "rust::lock_release");
            let resolved_lock = if is_lock_guard || is_lock_release {
                self.lock_field_named_by(decl)
            } else {
                None
            };
            // A lock guard/release models its critical-section lifetime via
            // `CppLockHeld` (`lock_held()`/`held_section()`/`lock_released()`),
            // not by holding a live borrow of `this` through its reference field.
            // Suppress that borrow only when the guard is strictly scoped to this
            // frame (never moved/returned) and locks a resolved field whose owner
            // handle cannot be reset/destroyed while the guard is alive.
            let guard_used_outside_init = (is_lock_guard || is_lock_release)
                && analyzer::var_is_referenced_outside_init(self.fn_cursor, decl);
            let suppress_lock_borrow = (is_lock_guard || is_lock_release)
                && resolved_lock.is_some()
                && self.lock_guard_base_is_stable(decl)
                && !guard_used_outside_init;
            let is_erased_fn_mut = analyzer::type_contains_fn_mut(decl.ty())
                && !(analyzer::type_has_attr(decl.ty(), "rust::fn_mut")
                    && expr_children(decl)
                        .into_iter()
                        .any(|e| analyzer::is_bind_call(analyzer::strip_implicit(e))));
            let arg_may_pass_borrow = |arg: Cursor<'tu>, param_is_ref: bool| -> bool {
                let mut stack = vec![arg];
                while let Some(cur) = stack.pop() {
                    let s = analyzer::strip_implicit(cur);
                    match s.kind() {
                        K::INTEGER_LITERAL
                        | K::FLOATING_LITERAL
                        | K::CXX_BOOL_LITERAL_EXPR
                        | K::CHARACTER_LITERAL
                        | K::STRING_LITERAL
                        | K::CXX_NULL_PTR_LITERAL_EXPR => continue,
                        K::DECL_REF_EXPR
                            if s.referenced()
                                .is_some_and(|r| r.storage_class() == StorageClass::STATIC) =>
                        {
                            continue;
                        }
                        K::CONDITIONAL_OPERATOR => {
                            let ch = s.children();
                            if ch.len() == 3 {
                                stack.push(ch[1]);
                                stack.push(ch[2]);
                            }
                        }
                        _ if s.ty().canonical().kind() == TK::POINTER
                            || analyzer::is_non_owning_type(s.ty()) =>
                        {
                            return true;
                        }
                        _ if param_is_ref && !analyzer::value_is_stateless(s.ty()) => return true,
                        _ => {}
                    }
                }
                false
            };
            let init_is_ptr_dtor_agg = analyzer::record_has_raw_ptr_and_custom_dtor(decl.ty())
                && expr_children(decl).into_iter().any(|e| {
                    e.walk().into_iter().any(|n| {
                        matches!(n.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR)
                            || (n.kind() == K::CALL_EXPR && {
                                let params =
                                    n.referenced().map(|c| c.arguments()).unwrap_or_default();
                                analyzer::call_args(n)
                                    .into_iter()
                                    .enumerate()
                                    .any(|(i, arg)| {
                                        let param_is_ref = params.get(i).is_none_or(|p| {
                                            matches!(
                                                p.ty().canonical().kind(),
                                                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                                            )
                                        });
                                        arg_may_pass_borrow(arg, param_is_ref)
                                    })
                            })
                    })
                });
            let is_non_owning_record = !suppress_lock_borrow
                && (analyzer::is_non_owning_type(decl.ty())
                    || is_erased_fn_mut
                    || init_is_lifetimebound
                    || init_borrows_lambda
                    || init_is_ptr_dtor_agg);
            v_ti.category = TypeCategory::ScopedRecord;
            let slot_idx = self.local_record_slots.len();
            let slot_name = format!("__oxid_local_slot_{slot_idx}");
            self.local_record_slots.push((
                slot_name.clone(),
                v_ti.nominal_ty.clone(),
            ));
            let mut next_ctx = self.eval_ctx;
            if is_non_owning_record {
                next_ctx = next_ctx
                    .with_local_ref_init(true)
                    .with_interior_ref_init(true)
                    .with_guard_local_init(analyzer::is_guard_type(decl.ty()));
            }
            let active_locks_to_suspend: Vec<(String, String)> = if is_lock_release {
                if let Some(ref lock) = resolved_lock {
                    self.active_lock_guard(lock)
                        .map(|g| vec![(lock.clone(), g.to_string())])
                        .unwrap_or_default()
                } else {
                    // Fail closed: an unresolved release (e.g. ternary or
                    // indirect mutex pointer) could release any held lock.
                    let mut seen = HashSet::new();
                    let mut out = Vec::new();
                    for (lock, _) in self.lock_guards.iter().rev() {
                        if seen.insert(lock.clone()) {
                            if let Some(g) = self.active_lock_guard(lock) {
                                out.push((lock.clone(), g.to_string()));
                            }
                        }
                    }
                    out
                }
            } else {
                Vec::new()
            };
            if is_lock_release {
                self.releasing_lock_guards =
                    active_locks_to_suspend.iter().map(|(_, g)| g.clone()).collect();
            }
            next_ctx = next_ctx.with_lock_guard_init(is_lock_guard || is_lock_release);
            let init_res = self.with_eval_ctx(next_ctx, |this| {
                this.emit_local_record_init_thunk(decl, &v_ti, &slot_name, is_non_owning_record)
            });
            self.releasing_lock_guards.clear();
            let init_call = init_res?;
            if is_lock_guard {
                if let Some(lock) = resolved_lock {
                    if guard_used_outside_init {
                        self.lock_untracked.insert(lock);
                    } else {
                        self.lock_guards.push((lock, v_name.clone()));
                    }
                }
            } else if is_lock_release {
                if let Some(lock) = resolved_lock {
                    if guard_used_outside_init {
                        self.lock_untracked.insert(lock);
                    } else {
                        self.lock_guards.push((lock, String::new()));
                    }
                } else {
                    if guard_used_outside_init {
                        self.all_locks_untracked = true;
                    }
                    for (lock, _) in active_locks_to_suspend {
                        self.lock_guards.push((lock, String::new()));
                    }
                    for lock in self.lock_fields_referenced_by(decl) {
                        self.lock_untracked.insert(lock);
                    }
                }
            }
            let drop_guard_name = format!("_drop_guard_{v_name}_{slot_idx}");
            let pair_ty = RustType::Tuple {
                elems: vec![
                    RustType::cpp_slot_drop_guard(Lifetime::Elided, v_ti.nominal_ty.clone()),
                    v_ti.rust_type(Lifetime::Elided),
                ],
                trailing_comma: false,
            };
            if self.hoisted_vars.contains(&u) {
                let tmp_name = format!("__hoisted_tmp_{v_name}");
                out.push(RustStmt::Let {
                    pattern: LetPattern::pair((false, drop_guard_name.clone()), (false, tmp_name.clone())),
                    ty: Some(pair_ty),
                    init: Some(init_call),
                });
                out.push(RustStmt::assign(
                    format!("_hoisted_dg_{v_name}"),
                    "=",
                    RustExpr::call("Some", vec![RustExpr::ident(drop_guard_name)]),
                ));
                out.push(RustStmt::assign(v_name.clone(), "=", RustExpr::ident(tmp_name)));
            } else {
                out.push(RustStmt::Let {
                    pattern: LetPattern::pair((false, drop_guard_name), (true, v_name.clone())),
                    ty: Some(pair_ty),
                    init: Some(init_call),
                });
            }
        } else {
            let decl_ext = decl.extent();
            let decl_name_off = decl.location().offset;
            let decl_toks = self.tu.tokens(decl_ext);
            let mut top_eq_off = None;
            let mut bracket_spans: Vec<(u32, u32)> = Vec::new();
            let mut cur_bracket_start: Option<u32> = None;
            let mut depth = 0i32;
            for t in &decl_toks {
                match t.spelling.as_str() {
                    "[" => {
                        if depth == 0 && t.start_offset >= decl_name_off {
                            cur_bracket_start = Some(t.start_offset);
                        }
                        depth += 1;
                    }
                    "]" => {
                        depth = (depth - 1).max(0);
                        if depth == 0 {
                            if let Some(bs) = cur_bracket_start.take() {
                                bracket_spans.push((bs, t.end_offset));
                            }
                        }
                    }
                    "(" | "{" => depth += 1,
                    ")" | "}" => depth = (depth - 1).max(0),
                    "=" if depth == 0 && t.start_offset >= decl_name_off && top_eq_off.is_none() => {
                        top_eq_off = Some(t.start_offset);
                    }
                    _ => {}
                }
            }
            let inits: Vec<Cursor<'tu>> = expr_children(decl)
                .into_iter()
                .filter(|c| {
                    let cs = c.extent().start_offset;
                    let ce = c.extent().end_offset;
                    if decl_name_off <= decl_ext.start_offset || cs == decl_ext.start_offset {
                        return true;
                    }
                    if let Some(eo) = top_eq_off {
                        cs > eo
                    } else {
                        ce > decl_name_off
                            && !bracket_spans.iter().any(|&(bs, be)| cs >= bs && ce <= be)
                    }
                })
                .collect();
            let r_init = if inits.is_empty() {
                match v_ti.category {
                    TypeCategory::Bool => RustExpr::BoolLit(false),
                    TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                        RustExpr::literal(format!("0{}", v_ti.rust_scalar_ty))
                    }
                    TypeCategory::Float => RustExpr::literal(format!("0.0{}", v_ti.rust_scalar_ty)),
                    TypeCategory::Ptr => RustExpr::null_ptr(false, v_ti.nominal_ty.clone()),
                    TypeCategory::MutRef if v_ti.pointee_ty.is_empty() => {
                        RustExpr::null_ptr(true, v_ti.nominal_ty.clone())
                    }
                    _ => {
                        return Err(format!(
                            "Missing initializer for local {}",
                            decl.spelling()
                        ))
                    }
                }
            } else if inits.len() == 1 {
                let init_clean = analyzer::strip_implicit(inits[0]);
                let is_ref_local = !v_ti.pointee_ty.is_empty()
                    && matches!(
                        v_ti.category,
                        TypeCategory::ConstRef | TypeCategory::MutRef
                    );
                let is_mut_ptr_local =
                    v_ti.pointee_ty.is_empty() && v_ti.category == TypeCategory::MutRef;
                let init_borrows = self.expr_borrows_this_or_local(inits[0]);
                let is_borrowed_local = is_ref_local
                    || (v_ti.pointee_ty.is_empty()
                        && matches!(
                            v_ti.category,
                            TypeCategory::Ptr | TypeCategory::MutRef
                        )
                        && init_borrows);
                let mut next_ctx = self.eval_ctx;
                if is_borrowed_local {
                    next_ctx = next_ctx.with_local_ref_init(true);
                }
                if is_ref_local {
                    next_ctx = next_ctx.with_interior_ref_init(true);
                }
                if is_mut_ptr_local
                    && matches!(
                        self.sig.ret_info.category,
                        TypeCategory::Ptr
                            | TypeCategory::ConstRef
                            | TypeCategory::MutRef
                            | TypeCategory::ScopedRecord
                    )
                    && self.return_flowing_usrs.contains(&u)
                    && !crate::kernel::is_independent_ptr_load(inits[0])
                {
                    next_ctx = next_ctx.with_return_expr(true);
                }
                self.with_eval_ctx(next_ctx, |this| {
                    if is_ref_local {
                        this.emit_value_thunk(inits[0], &v_ti)
                    } else if is_mut_ptr_local {
                        if matches!(
                            init_clean.kind(),
                            K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR
                        ) {
                            Ok(RustExpr::null_ptr(true, v_ti.nominal_ty.clone()))
                        } else if init_clean.kind() == K::DECL_REF_EXPR
                            && init_clean
                                .referenced()
                                .and_then(|rc| this.env.get(&rc.usr()))
                                .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                        {
                            this.translate_expr(inits[0]).map(|r| {
                                if r.ends_with_no_arg_method("into_mut")
                                    || r.ends_with_no_arg_method("reborrow")
                                {
                                    r
                                } else if this.eval_ctx.return_expr {
                                    r.method("into_mut")
                                } else {
                                    r.method("reborrow")
                                }
                            })
                        } else if this.is_direct_oxidized_call(init_clean) {
                            let tsig_opt = init_clean
                                .referenced()
                                .and_then(|rc| this.sig_by_usr.get(&rc.usr()))
                                .cloned();
                            let target_is_mut = tsig_opt
                                .as_ref()
                                .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef);
                            let r = this.translate_expr(init_clean)?;
                            let mut out = if target_is_mut { r } else { r.method("reborrow") };
                            if let Some(tsig) = tsig_opt {
                                if !v_ti.nominal_ty.is_empty()
                                    && tsig.ret_info.nominal_ty != v_ti.nominal_ty
                                    && !out.ends_with_upcast(&v_ti.nominal_ty)
                                    && (tsig.ret_info.base_nominals.contains(&v_ti.nominal_ty)
                                        || (v_ti.pointee_ty.is_empty()
                                            && (v_ti.nominal_ty == "CppType_void"
                                                || (crate::kernel::is_c_mode()
                                                    && tsig.ret_info.nominal_ty == "CppType_void"))
                                            && (!tsig.ret_info.points_to_code
                                                || crate::kernel::is_c_mode())))
                                {
                                    this.upcasts.insert((
                                        tsig.ret_info.nominal_ty.clone(),
                                        v_ti.nominal_ty.clone(),
                                    ));
                                    out = out.upcast(v_ti.nominal_ty.clone());
                                }
                            }
                            Ok(out)
                        } else {
                            this.emit_value_thunk(inits[0], &v_ti)
                        }
                    } else {
                        let mut r = this.translate_expr(inits[0])?;
                        if v_ti.category == TypeCategory::Ptr
                            && !r.contains_no_arg_method("into_ptr")
                            && !r.contains_no_arg_method("as_ptr")
                        {
                            if this.is_direct_oxidized_call(init_clean) {
                                if let Some(tsig) = init_clean
                                    .referenced()
                                    .and_then(|rc| this.sig_by_usr.get(&rc.usr()))
                                    .cloned()
                                {
                                    if tsig.ret_info.category == TypeCategory::MutRef {
                                        r = r.method("into_ptr");
                                    }
                                    if !v_ti.nominal_ty.is_empty()
                                        && tsig.ret_info.nominal_ty != v_ti.nominal_ty
                                        && !r.ends_with_upcast(&v_ti.nominal_ty)
                                        && (tsig.ret_info.base_nominals.contains(&v_ti.nominal_ty)
                                            || (v_ti.pointee_ty.is_empty()
                                                && v_ti.nominal_ty == "CppType_void"
                                                && (!tsig.ret_info.points_to_code
                                                    || crate::kernel::is_c_mode())))
                                    {
                                        this.upcasts.insert((
                                            tsig.ret_info.nominal_ty.clone(),
                                            v_ti.nominal_ty.clone(),
                                        ));
                                        r = r.upcast(v_ti.nominal_ty.clone());
                                    }
                                }
                            } else if init_clean.kind() == K::DECL_REF_EXPR {
                                if init_clean
                                    .referenced()
                                    .and_then(|rc| this.env.get(&rc.usr()))
                                    .is_some_and(|b| {
                                        b.type_info.category == TypeCategory::MutRef
                                    })
                                {
                                    r = r.method("as_ptr");
                                }
                            }
                        }
                        if crate::kernel::is_c_mode() {
                            if let Ok(init_ti) = classify_type(inits[0].ty()) {
                                if matches!(v_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                                    && v_ti.pointee_ty.is_empty()
                                    && matches!(init_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                                    && !v_ti.nominal_ty.is_empty()
                                    && !init_ti.nominal_ty.is_empty()
                                    && init_ti.nominal_ty != v_ti.nominal_ty
                                    && !r.ends_with_upcast(&v_ti.nominal_ty)
                                {
                                    this.upcasts.insert((init_ti.nominal_ty, v_ti.nominal_ty.clone()));
                                    r = r.upcast(v_ti.nominal_ty.clone());
                                } else if matches!(
                                    v_ti.category,
                                    TypeCategory::Int
                                        | TypeCategory::Uint
                                        | TypeCategory::Float
                                        | TypeCategory::Enum
                                ) && matches!(
                                    init_ti.category,
                                    TypeCategory::Bool
                                        | TypeCategory::Int
                                        | TypeCategory::Uint
                                        | TypeCategory::Float
                                        | TypeCategory::Enum
                                ) && init_ti.rust_scalar_ty != v_ti.rust_scalar_ty
                                {
                                    r = r.cast(RustType::scalar(&v_ti.rust_scalar_ty)).paren();
                                }
                            }
                        }
                        Ok(r)
                    }
                })?
            } else {
                self.emit_value_thunk(decl, &v_ti)?
            };
            if self.hoisted_vars.contains(&u) {
                out.push(RustStmt::assign(v_name.clone(), "=", r_init));
            } else {
                out.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(v_name.clone()),
                    ty: Some(v_ti.rust_type(Lifetime::Elided)),
                    init: Some(r_init),
                });
            }
        }
        self.env.insert(
            u.clone(),
            LocalBinding {
                rust_name: v_name,
                type_info: v_ti,
                is_this: false,
                usr: u,
            },
        );
        Ok(out)
    }

    pub(super) fn translate_decomposition_decl(
        &mut self,
        decl: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let mut bindings = Vec::new();
        let mut inits = Vec::new();
        for c in decl.children() {
            if c.kind() == K::UNEXPOSED_DECL && !c.spelling().is_empty() {
                bindings.push(c);
            } else if !matches!(
                c.kind(),
                K::UNEXPOSED_DECL | K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF
            ) && !c.kind().is_attribute()
            {
                inits.push(c);
            }
        }
        if bindings.is_empty() || inits.is_empty() {
            return Err("Malformed structured binding declaration".to_string());
        }
        let init_node = inits[0];
        let mut decomp_ti = classify_type(decl.ty())?;
        self.register_type(&decomp_ti);
        let decomp_idx = self.next_thunk_idx();
        let decomp_name = format!("__oxid_decomp_{decomp_idx}");
        let mut out = Vec::new();

        let (proj_arg_expr, decomp_nominal, decomp_is_const, decomp_by_ref) = match decomp_ti.category {
            TypeCategory::Record | TypeCategory::RvalueRef => {
                let raw_ty = analyzer::strip_ref(decl.ty());
                let is_const = analyzer::is_const_type(raw_ty);
                let is_non_owning = analyzer::is_non_owning_type(raw_ty);
                decomp_ti.category = TypeCategory::ScopedRecord;
                decomp_ti.pointee_ty.clear();
                let slot_idx = self.local_record_slots.len();
                let slot_name = format!("__oxid_local_slot_{slot_idx}");
                self.local_record_slots
                    .push((slot_name.clone(), decomp_ti.nominal_ty.clone()));
                let next_ctx = if is_non_owning {
                    self.eval_ctx
                        .with_local_ref_init(true)
                        .with_interior_ref_init(true)
                        .with_guard_local_init(analyzer::is_guard_type(raw_ty))
                } else {
                    self.eval_ctx
                };
                let init_call = self.with_eval_ctx(next_ctx, |this| {
                    this.emit_record_slot_init_from_expr(
                        init_node,
                        &decomp_ti,
                        &slot_name,
                        is_non_owning,
                    )
                })?;
                out.push(RustStmt::Let {
                    pattern: LetPattern::pair(
                        (false, format!("_drop_guard_decomp_{slot_idx}")),
                        (true, decomp_name.clone()),
                    ),
                    ty: Some(RustType::Tuple {
                        elems: vec![
                            RustType::cpp_slot_drop_guard(
                                Lifetime::Elided,
                                decomp_ti.nominal_ty.clone(),
                            ),
                            decomp_ti.rust_type(Lifetime::Elided),
                        ],
                        trailing_comma: false,
                    }),
                    init: Some(init_call),
                });
                let arg_expr = if is_const {
                    RustExpr::ident(decomp_name).method("as_ref")
                } else {
                    RustExpr::ident(decomp_name).method("as_mut")
                };
                (arg_expr, decomp_ti.nominal_ty.clone(), is_const, false)
            }
            TypeCategory::ConstRef | TypeCategory::MutRef if !decomp_ti.pointee_ty.is_empty() => {
                let is_const = decomp_ti.category == TypeCategory::ConstRef;
                let next_ctx = self
                    .eval_ctx
                    .with_local_ref_init(true)
                    .with_interior_ref_init(true);
                let r_init = self
                    .with_eval_ctx(next_ctx, |this| this.emit_value_thunk(init_node, &decomp_ti))?;
                out.push(RustStmt::Let {
                    pattern: LetPattern::mut_ident(decomp_name.clone()),
                    ty: Some(decomp_ti.rust_type(Lifetime::Elided)),
                    init: Some(r_init),
                });
                let arg_expr = if is_const {
                    RustExpr::ident(decomp_name)
                } else {
                    RustExpr::ident(decomp_name).method("reborrow")
                };
                (arg_expr, decomp_ti.nominal_ty.clone(), is_const, true)
            }
            other => {
                return Err(format!(
                    "Unsupported structured binding category: {other:?}"
                ));
            }
        };

        let proj_stmt = self.emit_decomposition_projection(
            proj_arg_expr,
            &decomp_nominal,
            decomp_is_const,
            decomp_by_ref,
            &bindings,
        )?;
        out.push(proj_stmt);
        Ok(out)
    }

    pub(super) fn emit_decomposition_projection(
        &mut self,
        proj_arg_expr: RustExpr,
        decomp_nominal: &str,
        decomp_is_const: bool,
        decomp_by_ref: bool,
        bindings: &[Cursor<'tu>],
    ) -> Result<RustStmt, String> {
        let proj_idx = self.next_thunk_idx();
        let proj_name = format!("__oxid_thunk_{}_{proj_idx}_proj", self.mod_prefix);
        let p0_ty = if decomp_is_const {
            RustType::cpp_ref(Lifetime::Param(0), decomp_nominal)
        } else {
            RustType::cpp_mut(Lifetime::Param(0), decomp_nominal)
        };

        let mut pat_elems = Vec::new();
        let mut let_tys = Vec::new();
        let mut wrap_ret_tys = Vec::new();
        let mut proj_elems = Vec::new();

        for (k, &b_decl) in bindings.iter().enumerate() {
            let b_name = self.unique_local_name(&b_decl.spelling(), &b_decl.usr());
            let raw_b_ti = classify_type(b_decl.ty())?;
            self.register_type(&raw_b_ti);
            let b_ti = if raw_b_ti.category == TypeCategory::ConstRef {
                raw_b_ti
            } else if matches!(
                raw_b_ti.category,
                TypeCategory::MutRef | TypeCategory::RvalueRef
            ) && !raw_b_ti.pointee_ty.is_empty()
            {
                let mut ti = raw_b_ti;
                ti.category = if decomp_is_const {
                    TypeCategory::ConstRef
                } else {
                    TypeCategory::MutRef
                };
                ti.is_cpp_const_ref = decomp_is_const;
                ti
            } else if decomp_by_ref || raw_b_ti.category == TypeCategory::Record {
                let b_pt = analyzer::strip_ref(b_decl.ty()).canonical();
                let nom = nominal_type_name(b_pt);
                let bases = collect_base_nominals(b_pt);
                let is_c = decomp_is_const || b_pt.is_const_qualified();
                let ti = TypeInfo {
                    category: if is_c {
                        TypeCategory::ConstRef
                    } else {
                        TypeCategory::MutRef
                    },
                    rust_scalar_ty: "usize".to_string(),
                    nominal_ty: nom.clone(),
                    pointee_ty: nom,
                    is_cpp_const_ref: is_c,
                    points_to_code: false,
                    base_nominals: bases,
                    bound_captures: None,
                    is_borrowed_view: false,
                };
                self.register_type(&ti);
                ti
            } else {
                raw_b_ti
            };

            let sub_fn = format!("{proj_name}_{k}");
            self.extern_decls.push(ExternFnDecl {
                name: sub_fn.clone(),
                params: vec![FnParam::immutable("p0", RustType::usize_ty())],
                ret: Some(RustType::scalar(b_ti.rust_scalar_ty.clone())),
            });
            let (w_ret, wrapper_ty) = match b_ti.category {
                TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float => (RustType::scalar(b_ti.rust_scalar_ty.clone()), None),
                TypeCategory::Enum => (RustType::i32_ty(), None),
                TypeCategory::Ptr => (
                    RustType::cpp_ptr(Lifetime::Param(0), b_ti.nominal_ty.clone()),
                    Some("CppPtr"),
                ),
                TypeCategory::ConstRef => (
                    RustType::cpp_ref(Lifetime::Param(0), b_ti.nominal_ty.clone()),
                    Some("CppRef"),
                ),
                TypeCategory::MutRef => (
                    RustType::cpp_mut(Lifetime::Param(0), b_ti.nominal_ty.clone()),
                    Some("CppMut"),
                ),
                other => {
                    return Err(format!(
                        "Unsupported structured binding element category: {other:?}"
                    ));
                }
            };
            pat_elems.push((true, b_name.clone()));
            let_tys.push(b_ti.rust_type(Lifetime::Elided));
            wrap_ret_tys.push(w_ret);
            proj_elems.push(ProjectionElem { wrapper_ty, callee: sub_fn });

            let b_usr = b_decl.usr();
            if !b_usr.is_empty() {
                self.env.insert(
                    b_usr.clone(),
                    LocalBinding {
                        rust_name: b_name,
                        type_info: b_ti,
                        is_this: false,
                        usr: b_usr,
                    },
                );
            }
        }

        self.safe_wrappers.push(SafeWrapperFn {
            name: format!("call_{proj_name}"),
            lifetimes: vec![Lifetime::Param(0)],
            params: vec![FnParam::immutable("p0", p0_ty)],
            ret: Some(RustType::Tuple {
                elems: wrap_ret_tys,
                trailing_comma: true,
            }),
            where_outlives: None,
            body: WrapperBody::ProjectionTuple {
                raw_param: "p0".to_string(),
                elems: proj_elems,
            },
        });
        Ok(RustStmt::Let {
            pattern: LetPattern::Tuple { elems: pat_elems, trailing_comma: true },
            ty: Some(RustType::Tuple { elems: let_tys, trailing_comma: true }),
            init: Some(RustExpr::call(
                format!("super::{}_ffi::call_{proj_name}", self.module_name),
                vec![proj_arg_expr],
            )),
        })
    }

    pub(super) fn translate_for_range_stmt(
        &mut self,
        stmt: Cursor<'tu>,
    ) -> Result<Vec<RustStmt>, String> {
        let ch = stmt.children();
        let Some((&body_stmt, prefix)) = ch.split_last() else {
            return Err("Malformed CXX_FOR_RANGE_STMT".to_string());
        };
        let mut loop_var = None;
        let mut range_expr = None;
        let mut synth_range_var = None;
        for &c in prefix {
            if c.kind() == K::VAR_DECL && c.spelling().starts_with("__range") {
                synth_range_var = Some(c);
            } else if c.kind() == K::DECL_STMT {
                for dc in c.children() {
                    if dc.kind() == K::VAR_DECL && dc.spelling().starts_with("__range") {
                        synth_range_var = Some(dc);
                    }
                }
            }
            if (c.kind() == K::VAR_DECL || c.kind() == K::UNEXPOSED_DECL)
                && !c.spelling().starts_with("__")
            {
                loop_var = Some(c);
            } else if c.kind() != K::VAR_DECL
                && c.kind() != K::UNEXPOSED_DECL
                && c.kind() != K::DECL_STMT
                && range_expr.is_none()
            {
                range_expr = Some(c);
            }
        }
        let loop_var = loop_var.ok_or_else(|| "Missing loop variable in range-for".to_string())?;
        let range_expr =
            range_expr.ok_or_else(|| "Missing range expression in range-for".to_string())?;

        let clean_range = analyzer::strip_implicit(range_expr);
        let call_returns_ref_or_ptr = |n: Cursor<'tu>| {
            n.referenced().is_some_and(|r| {
                matches!(
                    r.result_type().canonical().kind(),
                    TK::LVALUEREFERENCE | TK::POINTER
                )
            })
        };
        let is_simple_lvalue = (matches!(clean_range.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR)
            || (clean_range.kind() == K::CALL_EXPR && call_returns_ref_or_ptr(clean_range)))
            && !range_expr.walk().into_iter().any(|n| {
                n.kind() == K::CXX_FUNCTIONAL_CAST_EXPR
                    || (n.kind() == K::CALL_EXPR && !call_returns_ref_or_ptr(n))
            });

        let mut var_ti = classify_type(loop_var.ty())?;
        self.register_type(&var_ti);
        let elem_is_record = matches!(
            var_ti.category,
            TypeCategory::Record | TypeCategory::RvalueRef
        );
        let elem_slot_info = if elem_is_record {
            let raw_elem_ty = analyzer::strip_ref(loop_var.ty());
            let is_non_owning_elem = analyzer::is_non_owning_type(raw_elem_ty);
            var_ti.category = TypeCategory::ScopedRecord;
            var_ti.pointee_ty.clear();
            let slot_idx = self.local_record_slots.len();
            let slot_name = format!("__oxid_local_slot_{slot_idx}");
            self.local_record_slots
                .push((slot_name.clone(), var_ti.nominal_ty.clone()));
            Some((slot_name, is_non_owning_elem, slot_idx))
        } else {
            None
        };

        let raw_var_sp = loop_var.spelling();
        let var_name = if raw_var_sp.is_empty() {
            "__oxid_decomp_elem".to_string()
        } else {
            self.unique_local_name(&raw_var_sp, &loop_var.usr())
        };

        let rooted_field = analyzer::mentions_rooted_field(range_expr, self.sig.owner);
        let is_snapshot_iter = rooted_field
            .is_some_and(|f| analyzer::type_has_attr(f.ty(), "rust::snapshot_iter"))
            || analyzer::type_has_attr(range_expr.ty(), "rust::snapshot_iter");

        let saved_borrowed = self.borrowed_source_rust_names.clone();
        let mut pre_loop_stmts = Vec::new();
        let hoisted_range_nom = if !is_simple_lvalue {
            let range_is_lval = synth_range_var.map_or_else(
                || {
                    matches!(
                        clean_range.kind(),
                        K::DECL_REF_EXPR | K::MEMBER_REF_EXPR | K::ARRAY_SUBSCRIPT_EXPR
                    ) || (clean_range.kind() == K::UNARY_OPERATOR
                        && clean_range.unary_operator_spelling() == "*")
                        || Self::call_ref_return_type_info(clean_range).is_some()
                },
                |rv| rv.ty().canonical().kind() == TK::LVALUEREFERENCE,
            );
            let raw_range_ty = synth_range_var
                .map(|rv| analyzer::strip_ref(rv.ty()))
                .unwrap_or_else(|| analyzer::strip_ref(range_expr.ty()));
            let range_nom = nominal_type_name(raw_range_ty);
            let range_bases = collect_base_nominals(raw_range_ty);
            if range_is_lval {
                let ref_ti = TypeInfo {
                    category: TypeCategory::ConstRef,
                    rust_scalar_ty: "usize".to_string(),
                    nominal_ty: range_nom.clone(),
                    pointee_ty: range_nom.clone(),
                    is_cpp_const_ref: true,
                    points_to_code: false,
                    base_nominals: range_bases,
                    bound_captures: None,
                    is_borrowed_view: false,
                };
                self.register_type(&ref_ti);
                let next_ctx = if !is_snapshot_iter {
                    self.eval_ctx
                        .with_local_ref_init(true)
                        .with_interior_ref_init(true)
                } else {
                    self.eval_ctx
                };
                let r_range = self
                    .with_eval_ctx(next_ctx, |this| this.emit_value_thunk(range_expr, &ref_ti))?;
                pre_loop_stmts.push(RustStmt::Let {
                    pattern: LetPattern::ident("__oxid_range_borrow"),
                    ty: Some(RustType::cpp_ref(Lifetime::Elided, range_nom.clone())),
                    init: Some(r_range),
                });
                Some(range_nom)
            } else {
                let mut range_ti = classify_type(raw_range_ty)?;
                self.register_type(&range_ti);
                if range_ti.category == TypeCategory::Ptr
                    || (range_ti.category == TypeCategory::MutRef
                        && range_ti.pointee_ty.is_empty())
                {
                    let ptr_nom = range_ti.nominal_ty.clone();
                    let next_ctx = if !is_snapshot_iter {
                        self.eval_ctx.with_local_ref_init(true)
                    } else {
                        self.eval_ctx
                    };
                    let r_range = self
                        .with_eval_ctx(next_ctx, |this| this.emit_value_thunk(range_expr, &range_ti))?;
                    let as_const_method = if range_ti.category == TypeCategory::MutRef {
                        "into_const"
                    } else {
                        "as_const"
                    };
                    pre_loop_stmts.push(RustStmt::Let {
                        pattern: LetPattern::ident("__oxid_range_borrow"),
                        ty: Some(RustType::cpp_ref(Lifetime::Elided, ptr_nom.clone())),
                        init: Some(r_range.paren().method(as_const_method)),
                    });
                    Some(ptr_nom)
                } else {
                    let is_non_owning_range = analyzer::is_non_owning_type(raw_range_ty);
                    range_ti.category = TypeCategory::ScopedRecord;
                    range_ti.pointee_ty.clear();
                    let r_slot_idx = self.local_record_slots.len();
                    let r_slot_name = format!("__oxid_local_slot_{r_slot_idx}");
                    self.local_record_slots
                        .push((r_slot_name.clone(), range_ti.nominal_ty.clone()));
                    let next_ctx = if is_non_owning_range && !is_snapshot_iter {
                        self.eval_ctx
                            .with_local_ref_init(true)
                            .with_interior_ref_init(true)
                            .with_guard_local_init(analyzer::is_guard_type(raw_range_ty))
                    } else {
                        self.eval_ctx
                    };
                    let init_call = self.with_eval_ctx(next_ctx, |this| {
                        this.emit_record_slot_init_from_expr(
                            range_expr,
                            &range_ti,
                            &r_slot_name,
                            is_non_owning_range && !is_snapshot_iter,
                        )
                    })?;
                    pre_loop_stmts.push(RustStmt::Let {
                        pattern: LetPattern::pair(
                            (false, format!("_drop_guard_range_{r_slot_idx}")),
                            (false, "__oxid_range_rec"),
                        ),
                        ty: Some(RustType::Tuple {
                            elems: vec![
                                RustType::cpp_slot_drop_guard(Lifetime::Elided, range_nom.clone()),
                                RustType::cpp_scoped_record(Lifetime::Elided, range_nom.clone()),
                            ],
                            trailing_comma: false,
                        }),
                        init: Some(init_call),
                    });
                    pre_loop_stmts.push(RustStmt::Let {
                        pattern: LetPattern::ident("__oxid_range_borrow"),
                        ty: Some(RustType::cpp_ref(Lifetime::Elided, range_nom.clone())),
                        init: Some(RustExpr::ident("__oxid_range_rec").method("as_ref")),
                    });
                    Some(range_nom)
                }
            }
        } else {
            None
        };

        let elem_slot_ref = elem_slot_info
            .as_ref()
            .map(|(sn, non_own, _)| (sn.as_str(), *non_own));
        let (has_next_call, get_elem_call, range_borrow_init) = self.emit_range_for_thunks(
            range_expr,
            hoisted_range_nom.as_deref(),
            &var_ti,
            elem_slot_ref,
            !is_snapshot_iter,
        )?;
        let has_range_borrow = range_borrow_init.is_some() || hoisted_range_nom.is_some();

        // The element binding's scope is the loop: a later statement must
        // not see it as a live local of its type (the same-type alias
        // arguments of a thunk would name it).
        let (decomp_proj_stmt, lp_lbl, body_stmts) = self.with_lexical_scope(|this| {
            let var_usr = loop_var.usr();
            if !var_usr.is_empty() {
                this.env.insert(
                    var_usr.clone(),
                    LocalBinding {
                        rust_name: var_name.clone(),
                        type_info: var_ti.clone(),
                        is_this: false,
                        usr: var_usr,
                    },
                );
            }

            let mut decomp_proj_stmt = None;
            if loop_var.kind() == K::UNEXPOSED_DECL {
                let mut bindings = Vec::new();
                for b_decl in loop_var.children() {
                    if b_decl.kind() == K::UNEXPOSED_DECL && !b_decl.spelling().is_empty() {
                        bindings.push(b_decl);
                    }
                }
                if !bindings.is_empty() {
                    let raw_lv_ty = analyzer::strip_ref(loop_var.ty());
                    let lv_is_const = var_ti.category == TypeCategory::ConstRef
                        || analyzer::is_const_type(raw_lv_ty);
                    let lv_by_ref = matches!(
                        var_ti.category,
                        TypeCategory::ConstRef | TypeCategory::MutRef
                    ) && !var_ti.pointee_ty.is_empty();
                    let proj_arg = match var_ti.category {
                        TypeCategory::ScopedRecord => {
                            if lv_is_const {
                                RustExpr::ident(var_name.clone()).method("as_ref")
                            } else {
                                RustExpr::ident(var_name.clone()).method("as_mut")
                            }
                        }
                        TypeCategory::ConstRef => RustExpr::ident(var_name.clone()),
                        TypeCategory::MutRef => RustExpr::ident(var_name.clone()).method("reborrow"),
                        _ => RustExpr::ident(var_name.clone()),
                    };
                    decomp_proj_stmt = Some(this.emit_decomposition_projection(
                        proj_arg,
                        &var_ti.nominal_ty,
                        lv_is_const,
                        lv_by_ref,
                        &bindings,
                    )?);
                }
            }

            let lp_lbl = this.needs_loop_label(stmt).then(|| this.alloc_loop_label());
            let body_stmts = this.with_loop_target(
                LoopTarget {
                    break_lbl: lp_lbl.clone(),
                    continue_lbl: lp_lbl.clone(),
                    continue_uses_break: false,
                },
                |this| this.translate_scoped_branch(body_stmt),
            );
            this.borrowed_source_rust_names = saved_borrowed;
            Ok::<_, String>((decomp_proj_stmt, lp_lbl, body_stmts?))
        })?;

        let mut block = pre_loop_stmts;
        if let Some(rb_init) = range_borrow_init {
            block.push(rb_init);
        }
        block.push(RustStmt::Let {
            pattern: LetPattern::mut_ident("__oxid_iter_idx"),
            ty: Some(RustType::usize_ty()),
            init: Some(RustExpr::literal("0")),
        });
        let mut loop_body = Vec::new();
        if let Some((_, _, slot_idx)) = elem_slot_info {
            loop_body.push(RustStmt::Let {
                pattern: LetPattern::pair(
                    (false, format!("_drop_guard_elem_{slot_idx}")),
                    (true, var_name),
                ),
                ty: Some(RustType::Tuple {
                    elems: vec![
                        RustType::cpp_slot_drop_guard(Lifetime::Elided, var_ti.nominal_ty.clone()),
                        var_ti.rust_type(Lifetime::Elided),
                    ],
                    trailing_comma: false,
                }),
                init: Some(get_elem_call),
            });
        } else {
            loop_body.push(RustStmt::Let {
                pattern: LetPattern::mut_ident(var_name),
                ty: Some(var_ti.rust_type(Lifetime::Elided)),
                init: Some(get_elem_call),
            });
        }
        if let Some(proj) = decomp_proj_stmt {
            loop_body.push(proj);
        }
        loop_body.push(RustStmt::assign("__oxid_iter_idx", "+=", RustExpr::literal("1")));
        loop_body.extend(body_stmts);
        block.push(RustStmt::While {
            label: lp_lbl,
            cond: has_next_call,
            body: loop_body,
        });
        if has_range_borrow {
            block.push(RustStmt::Expr(RustExpr::call(
                "keep_alive",
                vec![RustExpr::ident("__oxid_range_borrow")],
            )));
        }
        Ok(vec![RustStmt::Block(block)])
    }

    pub(super) fn emit_range_for_thunks(
        &mut self,
        range_expr: Cursor<'tu>,
        hoisted_range_nom: Option<&str>,
        elem_ti: &TypeInfo,
        elem_slot: Option<(&str, bool)>,
        hold_loop_borrow: bool,
    ) -> Result<(RustExpr, RustExpr, Option<RustStmt>), String> {
        let has_idx = self.next_thunk_idx();
        let has_name = format!("__oxid_thunk_{}_{has_idx}_has", self.mod_prefix);
        let get_name = format!("__oxid_thunk_{}_{has_idx}_get", self.mod_prefix);

        let mut range_borrow_init = None;
        let mut params = if let Some(nom) = hoisted_range_nom {
            vec![ThunkParam {
                extern_rust_ty: RustType::usize_ty(),
                wrapper_rust_ty: RustType::cpp_ref(Lifetime::Param(0), nom),
                wrapper_to_raw: "p0.raw()".to_string(),
                caller_rust_expr: "__oxid_range_borrow".to_string(),
            }]
        } else {
            let mut p = self.build_thunk_components(range_expr)?;
            self.thunk_result_checks.clear();
            if let Some(first) = p.first_mut() {
                if self.sig.has_this && first.caller_rust_expr.starts_with("__oxid_this") {
                    if hold_loop_borrow {
                        self.borrowed_source_rust_names.insert("__oxid_this".to_string());
                        range_borrow_init = Some(RustStmt::Let {
                            pattern: LetPattern::ident("__oxid_range_borrow"),
                            ty: Some(RustType::cpp_ref(
                                Lifetime::Elided,
                                self.sig.this_nominal.clone(),
                            )),
                            init: Some(RustExpr::ident("__oxid_this").method("borrow_const")),
                        });
                    }
                    first.wrapper_rust_ty =
                        RustType::cpp_ref(Lifetime::Param(0), self.sig.this_nominal.clone());
                    first.wrapper_to_raw = "p0.raw()".to_string();
                    first.caller_rust_expr = if hold_loop_borrow {
                        "__oxid_range_borrow".to_string()
                    } else {
                        "__oxid_this.as_const()".to_string()
                    };
                } else if hold_loop_borrow {
                    let base_var = first
                        .caller_rust_expr
                        .split('.')
                        .next()
                        .unwrap_or("")
                        .to_string();
                    if let Some(b) = self.env.values().find(|b| b.rust_name == base_var) {
                        if matches!(
                            b.type_info.category,
                            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                        ) {
                            let nom = b.type_info.nominal_ty.clone();
                            self.borrowed_source_rust_names.insert(base_var.clone());
                            range_borrow_init = Some(RustStmt::Let {
                                pattern: LetPattern::ident("__oxid_range_borrow"),
                                ty: Some(RustType::cpp_ref(Lifetime::Elided, nom.clone())),
                                init: Some(RustExpr::ident(base_var).method("borrow_const")),
                            });
                            first.wrapper_rust_ty = RustType::cpp_ref(Lifetime::Param(0), nom);
                            first.wrapper_to_raw = "p0.raw()".to_string();
                            first.caller_rust_expr = "__oxid_range_borrow".to_string();
                        }
                    }
                }
            }
            p
        };

        let idx_p = params.len();
        params.push(ThunkParam {
            extern_rust_ty: RustType::usize_ty(),
            wrapper_rust_ty: RustType::usize_ty(),
            wrapper_to_raw: format!("p{idx_p}"),
            caller_rust_expr: "__oxid_iter_idx".to_string(),
        });

        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let param_name = format!("p{i}");
            extern_p.push(FnParam::immutable(param_name.clone(), p.extern_rust_ty.clone()));
            wrapper_p.push(FnParam::immutable(param_name, p.wrapper_rust_ty.clone()));
            forward_p.push(p.wrapper_to_raw.clone());
            caller_p.push(p.caller_rust_expr.clone());
            let param_lt = Lifetime::Param(i);
            if p.wrapper_rust_ty.contains_lifetime(&param_lt) {
                lts.push(param_lt);
            }
        }
        push_bound_capture_lt(&mut lts, &params);

        self.extern_decls.push(ExternFnDecl {
            name: has_name.clone(),
            params: extern_p.clone(),
            ret: Some(RustType::bool_ty()),
        });
        self.safe_wrappers.push(SafeWrapperFn {
            name: format!("call_{has_name}"),
            lifetimes: lts.clone(),
            params: wrapper_p.clone(),
            ret: Some(RustType::bool_ty()),
            where_outlives: None,
            body: WrapperBody::DirectCall {
                callee: has_name.clone(),
                args: forward_p.clone(),
                trailing_semi: false,
            },
        });

        let mut get_extern_p = extern_p;
        let mut get_wrapper_p = wrapper_p;
        let mut get_forward_p = forward_p;
        let mut get_caller_p = caller_p.clone();
        let mut get_lts = lts.clone();
        let mut get_where = None;

        if let Some((slot_name, is_non_owning_elem)) = elem_slot {
            let slot_p = params.len();
            let elem_nom = elem_ti.nominal_ty.clone();
            get_lts.push(Lifetime::SLOT);
            if is_non_owning_elem && hold_loop_borrow {
                if let Some(first_lt) = lts.first() {
                    get_where = Some((first_lt.clone(), Lifetime::SLOT));
                }
            }
            let slot_param_name = format!("p{slot_p}");
            get_extern_p.push(FnParam::immutable(slot_param_name.clone(), RustType::usize_ty()));
            get_wrapper_p.push(FnParam::immutable(
                slot_param_name.clone(),
                RustType::cpp_slot_borrow(Lifetime::SLOT, elem_nom.clone()),
            ));
            get_forward_p.push(format!("{slot_param_name}.raw()"));
            get_caller_p.push(format!("{slot_name}.borrow_slot()"));

            let drop_name = format!("{get_name}_drop");
            self.extern_decls.push(ExternFnDecl {
                name: get_name.clone(),
                params: get_extern_p,
                ret: Some(RustType::usize_ty()),
            });
            self.extern_decls.push(ExternFnDecl {
                name: drop_name.clone(),
                params: vec![FnParam::immutable("__oxid_slot", RustType::usize_ty())],
                ret: None,
            });
            self.safe_wrappers.push(SafeWrapperFn {
                name: format!("call_{get_name}"),
                lifetimes: get_lts,
                params: get_wrapper_p,
                ret: Some(RustType::Tuple {
                    elems: vec![
                        RustType::cpp_slot_drop_guard(Lifetime::SLOT, elem_nom.clone()),
                        RustType::cpp_scoped_record(Lifetime::SLOT, elem_nom),
                    ],
                    trailing_comma: false,
                }),
                where_outlives: get_where,
                body: WrapperBody::SlotInitCall {
                    slot_param: slot_param_name,
                    init_callee: get_name.clone(),
                    args: get_forward_p,
                    drop_callee: drop_name,
                },
            });
        } else {
            let elem_ret_lt = if !hold_loop_borrow
                && matches!(
                    elem_ti.category,
                    TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                )
            {
                get_lts.push(Lifetime::ELEM);
                Lifetime::ELEM
            } else {
                lts.first().cloned().unwrap_or(Lifetime::Static)
            };
            let (elem_wrap_ret, elem_wrap_body) = match elem_ti.category {
                TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float => (
                    RustType::scalar(elem_ti.rust_scalar_ty.clone()),
                    WrapperBody::DirectCall {
                        callee: get_name.clone(),
                        args: get_forward_p,
                        trailing_semi: false,
                    },
                ),
                TypeCategory::Enum => (
                    RustType::i32_ty(),
                    WrapperBody::DirectCall {
                        callee: get_name.clone(),
                        args: get_forward_p,
                        trailing_semi: false,
                    },
                ),
                TypeCategory::Ptr => (
                    RustType::cpp_ptr(elem_ret_lt, elem_ti.nominal_ty.clone()),
                    WrapperBody::WrappedCall {
                        wrapper_ty: "CppPtr",
                        callee: get_name.clone(),
                        args: get_forward_p,
                    },
                ),
                TypeCategory::ConstRef => (
                    RustType::cpp_ref(elem_ret_lt, elem_ti.nominal_ty.clone()),
                    WrapperBody::WrappedCall {
                        wrapper_ty: "CppRef",
                        callee: get_name.clone(),
                        args: get_forward_p,
                    },
                ),
                TypeCategory::MutRef => (
                    RustType::cpp_mut(elem_ret_lt, elem_ti.nominal_ty.clone()),
                    WrapperBody::WrappedCall {
                        wrapper_ty: "CppMut",
                        callee: get_name.clone(),
                        args: get_forward_p,
                    },
                ),
                other => return Err(format!("Unsupported range-for element category {other:?}")),
            };

            self.extern_decls.push(ExternFnDecl {
                name: get_name.clone(),
                params: get_extern_p,
                ret: Some(RustType::scalar(elem_ti.rust_scalar_ty.clone())),
            });
            self.safe_wrappers.push(SafeWrapperFn {
                name: format!("call_{get_name}"),
                lifetimes: get_lts,
                params: get_wrapper_p,
                ret: Some(elem_wrap_ret),
                where_outlives: None,
                body: elem_wrap_body,
            });
        }

        let has_call = RustExpr::call(
            format!("super::{}_ffi::call_{has_name}", self.module_name),
            caller_p.into_iter().map(RustExpr::Raw).collect(),
        );
        let get_call = RustExpr::call(
            format!("super::{}_ffi::call_{get_name}", self.module_name),
            get_caller_p.into_iter().map(RustExpr::Raw).collect(),
        );
        Ok((has_call, get_call, range_borrow_init))
    }

    pub(super) fn cond_var_bool_expr(
        &mut self,
        decl: Cursor<'tu>,
        b: &LocalBinding,
    ) -> Result<RustExpr, String> {
        match b.type_info.category {
            TypeCategory::Bool => Ok(RustExpr::ident(b.rust_name.clone())),
            TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                Ok(RustExpr::ident(b.rust_name.clone())
                    .binary("!=", RustExpr::literal("0"))
                    .paren())
            }
            TypeCategory::Float => Ok(RustExpr::ident(b.rust_name.clone())
                .binary("!=", RustExpr::literal("0.0"))
                .paren()),
            TypeCategory::Ptr | TypeCategory::MutRef if b.type_info.pointee_ty.is_empty() => {
                Ok(RustExpr::ident(b.rust_name.clone()).method("is_null").not().paren())
            }
            TypeCategory::ScopedRecord
            | TypeCategory::ConstRef
            | TypeCategory::MutRef
            | TypeCategory::Record => {
                let needs_mut = analyzer::type_decl(analyzer::strip_ref(decl.ty()).canonical())
                    .and_then(|d| d.definition().or(Some(d)))
                    .is_some_and(|d| {
                        let mut has_const = false;
                        let mut has_mut = false;
                        for m in d.children() {
                            if m.kind() == K::CONVERSION_FUNCTION
                                && m.result_type().canonical().kind() == TK::BOOL
                            {
                                if m.is_const_method() {
                                    has_const = true;
                                } else {
                                    has_mut = true;
                                }
                            }
                        }
                        has_mut && !has_const
                    });
                let idx = self.next_thunk_idx();
                let thunk_name = format!("__oxid_thunk_{}_{idx}_condbool", self.mod_prefix);
                let nom = &b.type_info.nominal_ty;
                let (p0_ty, caller_arg) = if needs_mut {
                    let arg = match b.type_info.category {
                        TypeCategory::ScopedRecord | TypeCategory::Record => {
                            RustExpr::ident(b.rust_name.clone()).method("as_mut")
                        }
                        _ => RustExpr::ident(b.rust_name.clone()).method("reborrow"),
                    };
                    (RustType::cpp_mut(Lifetime::Param(0), nom.clone()), arg)
                } else {
                    let arg = match b.type_info.category {
                        TypeCategory::ScopedRecord | TypeCategory::Record => {
                            RustExpr::ident(b.rust_name.clone()).method("as_ref")
                        }
                        TypeCategory::MutRef => {
                            RustExpr::ident(b.rust_name.clone()).method("as_const")
                        }
                        _ => RustExpr::ident(b.rust_name.clone()),
                    };
                    (RustType::cpp_ref(Lifetime::Param(0), nom.clone()), arg)
                };
                self.extern_decls.push(ExternFnDecl {
                    name: thunk_name.clone(),
                    params: vec![FnParam::immutable("p0", RustType::usize_ty())],
                    ret: Some(RustType::bool_ty()),
                });
                self.safe_wrappers.push(SafeWrapperFn {
                    name: format!("call_{thunk_name}"),
                    lifetimes: vec![Lifetime::Param(0)],
                    params: vec![FnParam::immutable("p0", p0_ty)],
                    ret: Some(RustType::bool_ty()),
                    where_outlives: None,
                    body: WrapperBody::DirectCall {
                        callee: thunk_name.clone(),
                        args: vec!["p0.raw()".to_string()],
                        trailing_semi: false,
                    },
                });
                Ok(RustExpr::call(
                    format!("super::{}_ffi::call_{thunk_name}", self.module_name),
                    vec![caller_arg],
                ))
            }
            other => Err(format!("Cannot convert condition var {other:?} to bool")),
        }
    }

    pub(super) fn translate_bool_expr(&mut self, node: Cursor<'tu>) -> Result<RustExpr, String> {
        let ti = classify_type(node.ty())?;
        self.register_type(&ti);
        if matches!(ti.category, TypeCategory::Record | TypeCategory::ScopedRecord) {
            let bool_ti = TypeInfo::scalar(TypeCategory::Bool, "bool");
            return self.emit_value_thunk(node, &bool_ti);
        }
        let r = self.translate_expr(node)?;
        match ti.category {
            TypeCategory::Ptr | TypeCategory::MutRef if ti.pointee_ty.is_empty() => {
                Ok(r.method("is_null").not().paren())
            }
            TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                Ok(r.binary("!=", RustExpr::literal("0")).paren())
            }
            TypeCategory::Float => Ok(r.binary("!=", RustExpr::literal("0.0")).paren()),
            TypeCategory::Bool => Ok(r),
            other => Err(format!("Cannot convert {other:?} to bool in Rust")),
        }
    }

}
