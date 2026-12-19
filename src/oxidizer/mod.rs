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


mod closures;
mod exprs;
mod ir;
mod runtime;
mod stmts;
mod thunks;
mod types;

use ir::*;
use runtime::*;
use thunks::*;
use types::*;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;

use clang_sys::{
    Cursor, CursorKey, CursorKind as K, EvalVal, StorageClass, TranslationUnit, Type,
    TypeKind as TK,
};

use crate::analyzer::{self, Bounds, IntroducerEntry, Parents, Requirement};
use crate::config::RunConfig;
use crate::symbols::{FuncSymbolTable, nominal_type_name};
pub use crate::symbols::{sanitize_ident, sanitize_local_ident};


#[derive(Clone, Debug)]
struct LoopTarget {
    break_lbl: Option<String>,
    continue_lbl: Option<String>,
    /// True when `continue;` must emit `break '<continue_lbl>;` to exit a
    /// labeled body block so a `for` increment or `do-while` condition still
    /// executes.
    continue_uses_break: bool,
}

/// Scoped evaluation context active while lowering an expression or thunk.
/// Mutated exclusively via `FunctionTranslator::with_eval_ctx` so nested
/// scopes restore the outer state on every exit path.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct EvalContext {
    local_ref_init: bool,
    interior_ref_init: bool,
    guard_local_init: bool,
    lock_guard_init: bool,
    lifted_sub: bool,
    mut_ret_thunk: bool,
    return_expr: bool,
}

impl EvalContext {
    fn with_local_ref_init(mut self, v: bool) -> Self {
        self.local_ref_init = v;
        self
    }

    fn with_interior_ref_init(mut self, v: bool) -> Self {
        self.interior_ref_init = v;
        self
    }

    fn with_guard_local_init(mut self, v: bool) -> Self {
        self.guard_local_init = v;
        self
    }

    fn with_lock_guard_init(mut self, v: bool) -> Self {
        self.lock_guard_init = v;
        self
    }

    fn with_lifted_sub(mut self, v: bool) -> Self {
        self.lifted_sub = v;
        self
    }

    fn with_mut_ret_thunk(mut self, v: bool) -> Self {
        self.mut_ret_thunk = v;
        self
    }

    fn with_return_expr(mut self, v: bool) -> Self {
        self.return_expr = v;
        self
    }
}

#[derive(Clone, Debug)]
pub struct FunctionReport {
    pub name: String,
    pub usr: String,
    pub rust_symbol: String,
    pub line: u32,
    pub in_main_file: bool,
    /// Tags from `analyzer::note_assumption` plus the model-wide ones. The
    /// verdict for this function holds only while every listed assumption
    /// does.
    pub assumptions: Vec<String>,
    /// `unconditional`, `conditional` (holds under `obligations`),
    /// `rejected` (a diagnostic names this function), or
    /// `not_verified:<why>` (the file was rejected elsewhere, or was not
    /// translated).
    pub verification: String,
    /// `caller_obligation:*` and `producer_obligation:*` from `assumptions`:
    /// the preconditions this function's verdict does not discharge.
    pub obligations: Vec<String>,
    /// `contract:*` from `assumptions`: the header annotations relied on.
    pub contracts: Vec<String>,
    /// What the shadow model checked for this body and rustc accepted:
    /// `borrow_lifetime` and `exclusive_access` for a verified body, plus
    /// the hand-off checks it emitted (`callback_bound(..)`,
    /// `callback_contract(..)`, `result_send`). Empty unless verified.
    pub checks: Vec<String>,
    /// The checks emitted for a body that was not verified: what was
    /// asked, not what held.
    pub attempted_checks: Vec<String>,
    /// `callback_capture` when the function returns a `rust::fn_mut` value:
    /// every return is an escaping hand-off, so the returned value met
    /// `Send + 'static` under this function's `obligations`.
    pub guarantees: Vec<String>,
    /// `<kind>(<callee>)` for each callback this body handed to a callee
    /// outside the TU (`escapes`, `call`, `origin_reply`, `scoped`): the
    /// places where this function is the caller of someone else's
    /// `caller_obligation`. The check itself is in this function's
    /// verdict; `link_summaries.py` pairs the two.
    pub hand_offs: Vec<String>,
    /// Structured requirement records (JSON objects, see
    /// `analyzer::requirement_record`): the data `link_summaries.py`
    /// matches on, where the lists above are the human-readable view.
    pub requirements: Vec<String>,
    /// `<line>:<callee>` for each call the body makes through a thunk
    /// (code outside the module): with a diagnostic's line, the callee a
    /// rejection stands at, which `coverage_ledger.py` counts per callee.
    pub call_sites: Vec<String>,
}

pub struct OxidationResult {
    pub reason: String,
    pub rust_code: String,
    pub full_rust_code: String,
    pub functions: Vec<FunctionReport>,
    pub diagnostics: Vec<crate::diag::CppDiagnostic>,
    /// The functions of the one clean rustc run (`rust_code` is its
    /// module); empty when there was none. A function is verified if and
    /// only if it is here (`finish_reports`).
    pub verified_usrs: HashSet<String>,
    /// Functions that were not in that run, with their verdict:
    /// `rejected:*` for one a diagnostic or a translator verdict named,
    /// `not_verified:*` for one the translator did not render.
    pub excluded: HashMap<String, String>,
    /// Functions that were in some rustc run (the clean one or a failed
    /// one): the model checks were asked of these and no other.
    pub rendered_usrs: HashSet<String>,
}

pub fn filter_clang_flags(raw_flags: &[String], config: &RunConfig) -> Vec<String> {
    let is_c = config.profile.is_c_language();
    let mut out = vec![
        "-x".to_string(),
        if is_c { "c" } else { "c++" }.to_string(),
    ];
    let mut i = 0;
    let n = raw_flags.len();
    while i < n {
        let a = raw_flags[i].as_str();
        if a == "-Xclang" || a == "-MF" || a == "-o" {
            i += 2;
            continue;
        }
        if a == "-c" || a == "-MMD" || a.starts_with("-Wp,-MMD") {
            i += 1;
            continue;
        }
        if [
            "-fmodule",
            "-fno-module",
            "-fno-implicit-module",
            "-fbuiltin-module",
            "-fprofile",
            "-fcrash-diagnostics",
            "-fdebug-compilation-dir",
            "-ffile-compilation-dir",
            "-fcomplete-member-pointers",
            "-Werror",
        ]
        .iter()
        .any(|p| a.starts_with(p))
        {
            i += 1;
            continue;
        }
        out.push(raw_flags[i].clone());
        i += 1;
    }
    for hdr in config.resolve_contract_headers() {
        out.push("-include".to_string());
        out.push(hdr.to_string_lossy().into_owned());
    }
    out.push("-Wno-everything".to_string());
    out
}


fn get_body(fn_cursor: Cursor<'_>) -> Option<Cursor<'_>> {
    fn_cursor.children().into_iter().find(|ch| ch.kind() == K::COMPOUND_STMT)
}

fn is_real_body(tu: &TranslationUnit<'_>, body: Option<Cursor<'_>>) -> bool {
    let Some(body) = body else {
        return false;
    };
    let toks = tu.tokens(body.extent());
    toks.first().is_some_and(|t| t.spelling == "{")
}

fn walk_without_nested_switch(root: Cursor<'_>) -> Vec<Cursor<'_>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        out.push(cur);
        for ch in cur.children().into_iter().rev() {
            if ch.kind() != K::SWITCH_STMT {
                stack.push(ch);
            }
        }
    }
    out
}

fn is_check_switch(stmt: Cursor<'_>) -> bool {
    if stmt.kind() != K::SWITCH_STMT {
        return false;
    }
    let ch = stmt.children();
    ch.len() == 2
        && analyzer::strip_implicit(ch[0]).kind() == K::INTEGER_LITERAL
        && ch[1].kind() == K::CASE_STMT
        && walk_without_nested_switch(ch[1])
            .into_iter()
            .any(|n| n.kind() == K::TYPE_REF && n.spelling().starts_with("class logging::Check"))
}

fn extract_check_condition(stmt: Cursor<'_>) -> Result<Cursor<'_>, String> {
    let ch = stmt.children();
    if ch.len() == 2 {
        for n in walk_without_nested_switch(ch[1]) {
            if n.kind() == K::CONDITIONAL_OPERATOR {
                let c = n.children();
                if c.len() == 3 {
                    return Ok(c[0]);
                }
            }
        }
    }
    Err("Unable to locate condition in CHECK switch".to_string())
}

fn expr_children(c: Cursor<'_>) -> Vec<Cursor<'_>> {
    c.children()
        .into_iter()
        .filter(|ch| {
            !matches!(
                ch.kind(),
                K::TYPE_REF
                    | K::NAMESPACE_REF
                    | K::TEMPLATE_REF
                    | K::PARM_DECL
                    | K::MEMBER_REF
                    | K::ENUM_DECL
                    | K::STRUCT_DECL
                    | K::CLASS_DECL
                    | K::UNION_DECL
            ) && !ch.kind().is_attribute()
        })
        .collect()
}

fn expr_moves_usr(expr: Cursor<'_>, target_usr: &str) -> bool {
    if target_usr.is_empty() {
        return false;
    }
    for n in walk_without_lambda_bodies(expr) {
        if n.kind() != K::CALL_EXPR {
            continue;
        }
        let Some(callee) = n.referenced() else {
            continue;
        };
        if !(analyzer::is_std_forwarding_fn(callee) && callee.spelling() == "move") {
            continue;
        }
        let args = analyzer::call_args(n);
        if let Some(&arg) = args.first() {
            let clean = analyzer::strip_implicit(arg);
            if clean.kind() == K::DECL_REF_EXPR
                && clean.referenced().is_some_and(|r| r.usr() == target_usr)
            {
                return true;
            }
        }
    }
    false
}

fn compute_return_flowing_usrs(fn_cursor: Cursor<'_>) -> HashSet<String> {
    fn collect_returns<'tu>(cur: Cursor<'tu>, out: &mut Vec<Cursor<'tu>>) {
        for ch in cur.children() {
            if ch.kind() == K::LAMBDA_EXPR {
                continue;
            }
            if ch.kind() == K::RETURN_STMT {
                out.push(ch);
            }
            collect_returns(ch, out);
        }
    }
    let mut flowing = HashSet::new();
    let mut returns = Vec::new();
    collect_returns(fn_cursor, &mut returns);
    for n in returns {
        for sub in walk_without_lambda_bodies(n) {
            if sub.kind() == K::DECL_REF_EXPR {
                if let Some(r) = sub.referenced() {
                    let u = r.usr();
                    if !u.is_empty() {
                        flowing.insert(u);
                    }
                }
            }
        }
    }
    let walk_nodes = walk_without_lambda_bodies(fn_cursor);
    loop {
        let mut added = false;
        for n in &walk_nodes {
            if n.kind() == K::VAR_DECL && flowing.contains(&n.usr()) {
                for sub in walk_without_lambda_bodies(*n) {
                    if sub.kind() == K::DECL_REF_EXPR {
                        if let Some(r) = sub.referenced() {
                            let u = r.usr();
                            if !u.is_empty() && flowing.insert(u) {
                                added = true;
                            }
                        }
                    }
                }
            } else if n.kind() == K::BINARY_OPERATOR && n.binary_operator_spelling() == "=" {
                let ch = n.children();
                if ch.len() >= 2 {
                    let lhs = analyzer::strip_implicit(ch[0]);
                    if lhs.kind() == K::DECL_REF_EXPR
                        && lhs.referenced().is_some_and(|r| flowing.contains(&r.usr()))
                    {
                        for sub in walk_without_lambda_bodies(ch[1]) {
                            if sub.kind() == K::DECL_REF_EXPR {
                                if let Some(r) = sub.referenced() {
                                    let u = r.usr();
                                    if !u.is_empty() && flowing.insert(u) {
                                        added = true;
                                    }
                                }
                            }
                        }
                    }
                }
            } else if n.kind() == K::CALL_EXPR
                && n.referenced().is_some_and(|c| c.spelling() == "operator=")
            {
                let parts = analyzer::call_parts(*n);
                if let Some(recv) = parts.receiver.map(analyzer::strip_implicit) {
                    if recv.kind() == K::DECL_REF_EXPR
                        && recv.referenced().is_some_and(|r| flowing.contains(&r.usr()))
                    {
                        for arg in parts.args {
                            for sub in walk_without_lambda_bodies(arg) {
                                if sub.kind() == K::DECL_REF_EXPR {
                                    if let Some(r) = sub.referenced() {
                                        let u = r.usr();
                                        if !u.is_empty() && flowing.insert(u) {
                                            added = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if !added {
            break;
        }
    }
    flowing
}

struct FunctionTranslator<'a, 'tu> {
    tu: &'a TranslationUnit<'tu>,
    sig: &'a OxidizedFuncSig<'tu>,
    fn_cursor: Cursor<'tu>,
    sig_by_usr: &'a HashMap<String, OxidizedFuncSig<'tu>>,
    fx: &'a analyzer::TuEffects,
    module_name: &'a str,
    mod_prefix: String,
    parents: Parents<'tu>,
    env: HashMap<String, LocalBinding>,
    thunk_counter: usize,
    extern_decls: Vec<ExternFnDecl>,
    safe_wrappers: Vec<SafeWrapperFn>,
    nominal_types: BTreeSet<String>,
    nominal_markers: BTreeMap<String, NominalMarker>,
    /// (derived, base) pairs the body converts between, at Clang's
    /// derived-to-base casts; each becomes an `impl CppUpcast<base> for
    /// derived` of the module.
    upcasts: BTreeSet<(String, String)>,
    /// Nominal types whose member tuple is being built, so that a record
    /// reached again through its own members is referenced, not re-entered.
    composing: HashSet<String>,
    /// The TU's callback contract graph (`contract_graph`), for the
    /// `need::<Fn_callee, ..>()` a bind handed to a TU-local callee emits.
    contracts: &'a HashMap<String, ContractFn>,
    local_record_slots: Vec<(String, String)>,
    /// Scoped evaluation flags (local ref/guard/lock-guard init, lifted sub,
    /// mutable-return thunk, return-expr position); always mutated through
    /// `with_eval_ctx`.
    eval_ctx: EvalContext,
    /// The expression being lifted reads through a `rust::guard` temporary
    /// (`box_.BorrowMut().get()`, `box_->Read()`): a pointer, reference or
    /// view it yields borrows that temporary, which dies with the full
    /// expression.
    saw_guard_temporary: bool,
    /// `rust::lock_guard` locals in scope, innermost last: the own field
    /// they lock and the Rust name of the local. A `GUARDED_BY(lock)` field
    /// may be touched only while one for `lock` is in scope.
    /// An entry's name is `""` inside a `rust::lock_release` local's scope:
    /// the lock is released there, whatever outer guard holds it.
    lock_guards: Vec<(String, String)>,
    /// Own `rust::lock` fields this function acquires or releases directly
    /// (`Acquire()`, `Release()`, `Try()`, an `AutoLock` over an already
    /// acquired lock): their holding state is not derivable from scopes, so
    /// every access to a field they guard is refused.
    lock_untracked: HashSet<String>,
    /// Set when an unresolved manual lock transition or `AlreadyAcquired`
    /// guard (e.g. via a helper call or ternary) may alias any lock field.
    all_locks_untracked: bool,
    /// While a `rust::lock_release` local is being initialized: the guard
    /// locals whose critical sections it suspends, borrowed exclusively for
    /// the release local's scope.
    releasing_lock_guards: Vec<String>,
    /// Lock-guard locals whose protection the expression being lifted
    /// relies on: a pointer, reference or view it yields borrows them, so
    /// it cannot outlive the critical section.
    lock_guards_for_result: Vec<String>,
    return_flowing_usrs: HashSet<String>,
    has_aliased_local_ref: bool,
    aliased_ref_binding_usrs: BTreeSet<String>,
    borrowed_source_rust_names: HashSet<String>,
    /// Bind calls whose own thunk is being built; they are not lifted again
    /// inside themselves, while binds nested in them are.
    binds_in_progress: HashSet<CursorKey>,
    /// Bind calls whose argument retention is bounded by the hand-off of the
    /// bound value, shared across companion lambda translators for the active
    /// thunk construction.
    bounded_bind_calls: &'a mut HashSet<CursorKey>,
    /// `require_send_value::<S>()` checks collected while building the
    /// current thunk's components, for results that cross back to the
    /// origin (`rust::result_to_origin` on a non-bind argument).
    thunk_result_checks: Vec<String>,
    /// The capture shadow of each local callback variable whose every
    /// source is known (`local_callback_shadow`), `None` once a source is
    /// not; the set holds the locals being resolved.
    local_callback_shadows: HashMap<String, Option<String>>,
    local_callbacks_in_progress: HashSet<String>,
    is_companion: bool,
    companion_rust_fns: Vec<RustFn>,
    lambda_counter: usize,
    translated_lambdas: HashSet<CursorKey>,
    abs_path: &'a str,
    tu_static_access: &'a HashMap<String, analyzer::StaticAccess>,
    local_static_info: HashMap<String, (bool, analyzer::StaticAccess)>,
    goto_targets: HashMap<String, (bool, u32)>,
    bwd_jump_flags: HashSet<String>,
    hoisted_vars: HashSet<String>,
    loop_stack: Vec<LoopTarget>,
    next_loop_id: usize,
    labeled_block_depth: usize,
}

fn walk_without_lambda_bodies(root: Cursor<'_>) -> Vec<Cursor<'_>> {
    let mut out = Vec::new();
    fn rec<'a>(cur: Cursor<'a>, parent_kind: Option<K>, out: &mut Vec<Cursor<'a>>) {
        if cur.kind() == K::COMPOUND_STMT && parent_kind == Some(K::LAMBDA_EXPR) {
            return;
        }
        out.push(cur);
        for ch in cur.children() {
            rec(ch, Some(cur.kind()), out);
        }
    }
    rec(root, None, &mut out);
    out
}

fn walk_stmt_without_expr_blocks(root: Cursor<'_>) -> Vec<Cursor<'_>> {
    let mut out = Vec::new();
    fn rec<'a>(cur: Cursor<'a>, parent_kind: Option<K>, out: &mut Vec<Cursor<'a>>) {
        if cur.kind() == K::STMT_EXPR
            || (cur.kind() == K::COMPOUND_STMT && parent_kind == Some(K::LAMBDA_EXPR))
        {
            return;
        }
        out.push(cur);
        for ch in cur.children() {
            rec(ch, Some(cur.kind()), out);
        }
    }
    rec(root, None, &mut out);
    out
}


impl<'a, 'tu> FunctionTranslator<'a, 'tu> {
    fn new(
        tu: &'a TranslationUnit<'tu>,
        abs_path: &'a str,
        sig: &'a OxidizedFuncSig<'tu>,
        sig_by_usr: &'a HashMap<String, OxidizedFuncSig<'tu>>,
        fx: &'a analyzer::TuEffects,
        module_name: &'a str,
        fn_idx: usize,
        contracts: &'a HashMap<String, ContractFn>,
        tu_static_access: &'a HashMap<String, analyzer::StaticAccess>,
        bounded_bind_calls: &'a mut HashSet<CursorKey>,
    ) -> Self {
        let fn_cursor = sig.cursor;
        let parents = analyzer::build_parents(fn_cursor);
        let return_flowing_usrs = compute_return_flowing_usrs(fn_cursor);
        let mut env = HashMap::new();
        let mut nominal_types = BTreeSet::new();
        nominal_types.insert("CppType_void".to_string());
        if !sig.ret_info.nominal_ty.is_empty() {
            nominal_types.insert(sig.ret_info.nominal_ty.clone());
        }
        if sig.has_this {
            nominal_types.insert(sig.this_nominal.clone());
            env.insert(
                "__this__".to_string(),
                LocalBinding {
                    rust_name: "__oxid_this".to_string(),
                    type_info: TypeInfo {
                        category: if sig.this_is_mut {
                            TypeCategory::MutRef
                        } else {
                            TypeCategory::ConstRef
                        },
                        rust_scalar_ty: "usize".to_string(),
                        nominal_ty: sig.this_nominal.clone(),
                        pointee_ty: String::new(),
                        is_cpp_const_ref: !sig.this_is_mut,
                        points_to_code: false,
                        base_nominals: sig.this_base_nominals.clone(),
                        bound_captures: None,
                        is_borrowed_view: false,
                    },
                    is_this: true,
                    usr: "__this__".to_string(),
                },
            );
        }
        let mut used_param_names = HashSet::new();
        for (idx, (p_cursor, p_ti)) in sig.param_infos.iter().enumerate() {
            if !p_ti.nominal_ty.is_empty() {
                nominal_types.insert(p_ti.nominal_ty.clone());
            }
            let raw_sp = p_cursor.spelling();
            let base = if raw_sp.is_empty() {
                format!("__oxid_unused_param_{idx}")
            } else {
                sanitize_local_ident(&raw_sp)
            };
            let name = if used_param_names.insert(base.clone()) {
                base
            } else {
                let dedup = format!("{base}_{idx}");
                used_param_names.insert(dedup.clone());
                dedup
            };
            if !raw_sp.is_empty() {
                let u = p_cursor.usr();
                let env_key = if env.contains_key(&u) {
                    format!("{u}__pack_{idx}")
                } else {
                    u.clone()
                };
                env.insert(
                    env_key.clone(),
                    LocalBinding {
                        rust_name: name,
                        type_info: p_ti.clone(),
                        is_this: false,
                        usr: env_key,
                    },
                );
            }
        }
        Self {
            tu,
            sig,
            fn_cursor,
            sig_by_usr,
            fx,
            module_name,
            mod_prefix: format!("{module_name}_{fn_idx}"),
            parents,
            env,
            thunk_counter: 0,
            extern_decls: Vec::new(),
            safe_wrappers: Vec::new(),
            nominal_types,
            nominal_markers: BTreeMap::new(),
            upcasts: BTreeSet::new(),
            composing: HashSet::new(),
            contracts,
            local_record_slots: Vec::new(),
            eval_ctx: EvalContext::default(),
            saw_guard_temporary: false,
            lock_guards: Vec::new(),
            lock_untracked: HashSet::new(),
            all_locks_untracked: false,
            releasing_lock_guards: Vec::new(),
            lock_guards_for_result: Vec::new(),
            return_flowing_usrs,
            has_aliased_local_ref: false,
            aliased_ref_binding_usrs: BTreeSet::new(),
            borrowed_source_rust_names: HashSet::new(),
            binds_in_progress: HashSet::new(),
            bounded_bind_calls,
            thunk_result_checks: Vec::new(),
            local_callback_shadows: HashMap::new(),
            local_callbacks_in_progress: HashSet::new(),
            is_companion: false,
            companion_rust_fns: Vec::new(),
            lambda_counter: 0,
            translated_lambdas: HashSet::new(),
            abs_path,
            tu_static_access,
            local_static_info: HashMap::new(),
            goto_targets: HashMap::new(),
            bwd_jump_flags: HashSet::new(),
            hoisted_vars: HashSet::new(),
            loop_stack: Vec::new(),
            next_loop_id: 0,
            labeled_block_depth: 0,
        }
    }


    fn next_thunk_idx(&mut self) -> usize {
        let idx = self.thunk_counter;
        self.thunk_counter += 1;
        idx
    }

    fn register_type(&mut self, ti: &TypeInfo) {
        if !ti.nominal_ty.is_empty() {
            self.nominal_types.insert(ti.nominal_ty.clone());
        }
    }

    fn with_eval_ctx<R>(&mut self, next: EvalContext, f: impl FnOnce(&mut Self) -> R) -> R {
        let prev = std::mem::replace(&mut self.eval_ctx, next);
        let res = f(self);
        self.eval_ctx = prev;
        res
    }

    fn with_thunk_capture<R>(
        &mut self,
        reset_guard_temp: bool,
        f: impl FnOnce(&mut Self) -> R,
    ) -> (R, bool, Vec<String>) {
        let prev_guard_temp = self.saw_guard_temporary;
        if reset_guard_temp {
            self.saw_guard_temporary = false;
        }
        let prev_lock_guards = std::mem::take(&mut self.lock_guards_for_result);
        let res = f(self);
        let saw_guard_temporary = self.saw_guard_temporary;
        self.saw_guard_temporary = prev_guard_temp;
        let lock_guards_for_result =
            std::mem::replace(&mut self.lock_guards_for_result, prev_lock_guards);
        (res, saw_guard_temporary, lock_guards_for_result)
    }

    fn with_lexical_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let res = f(self);
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        res
    }

    pub(super) fn is_lock_untracked(&self, lock: &str) -> bool {
        self.all_locks_untracked || self.lock_untracked.contains(lock)
    }

    /// Innermost active guard name for `lock`, or `None` if untracked,
    /// not held, or currently suspended by a `rust::lock_release`.
    pub(super) fn active_lock_guard(&self, lock: &str) -> Option<&str> {
        if self.is_lock_untracked(lock) {
            return None;
        }
        self.lock_guards
            .iter()
            .rev()
            .find(|(l, _)| l == lock)
            .filter(|(_, g)| !g.is_empty())
            .map(|(_, g)| g.as_str())
    }

    fn with_loop_target<R>(
        &mut self,
        target: LoopTarget,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.loop_stack.push(target);
        let res = f(self);
        self.loop_stack.pop();
        res
    }

}

/// `not_verified:<why>` for one the translator could not express or that
/// reaches a mutable static.
pub fn oxidize_file_per_function(
    tu: &TranslationUnit<'_>,
    abs_path: &str,
    module_name: &str,
    config: &RunConfig,
) -> OxidationResult {
    crate::config::with_run_config(config, || {
        analyzer::take_assumptions();
        let mut res = oxidize_file_per_function_inner(tu, abs_path, module_name, config);
        finish_reports(&mut res);
        res
    })
}

fn oxidize_file_per_function_inner(
    tu: &TranslationUnit<'_>,
    abs_path: &str,
    module_name: &str,
    config: &RunConfig,
) -> OxidationResult {
    let abs_path = analyzer::lex_normpath(abs_path);
    let errors = tu.error_diagnostics();
    if !errors.is_empty() {
        return OxidationResult {
            reason: format!("clang_parse_error:{}", errors[0]),
            rust_code: String::new(),
            full_rust_code: String::new(),
            functions: Vec::new(),
            diagnostics: Vec::new(),
            verified_usrs: HashSet::new(),
            excluded: HashMap::new(),
            rendered_usrs: HashSet::new(),
        };
    }
    let funcs = analyzer::analyze_tu(tu, &abs_path);
    let (inst_funcs, inst_to_tpl) =
        analyzer::collect_template_instantiations(tu, &abs_path, &funcs);
    let has_explicit_tpl_inst = analyzer::tu_has_explicit_template_instantiation(tu, &abs_path);
    let mut sym_table = FuncSymbolTable::new();
    for f in funcs.iter().chain(inst_funcs.iter()) {
        sym_table.intern(&f.cursor.usr(), &f.qname);
    }
    let fn_reports = to_reports(&funcs, &abs_path, &sym_table);
    let mut tpl_qname_of: HashMap<String, String> = HashMap::new();
    for f in &funcs {
        if analyzer::in_dependent_context(f.cursor) {
            tpl_qname_of.insert(f.cursor.usr(), f.qname.clone());
        }
    }
    let inst_tu_local: HashMap<String, bool> = inst_funcs
        .iter()
        .map(|f| (f.cursor.usr(), f.cursor.is_tu_local_linkage()))
        .collect();

    let mut all_funcs = funcs;
    all_funcs.extend(inst_funcs);
    let mut seen_all_usrs = HashSet::new();
    all_funcs.retain(|f| seen_all_usrs.insert(f.cursor.usr()));
    let tu_static_access = analyzer::tu_static_access_summary(tu, &abs_path, &all_funcs);

    // Effects are read from the C++ bodies once, for every function of the
    // TU: a function taken out of the module later keeps contributing what
    // its body says (its parameters' escapes and callback requirements),
    // which does not depend on its translation succeeding.
    let fx = analyzer::compute_tu_effects(tu.cursor(), &all_funcs);
    let qname_of: HashMap<String, String> =
        all_funcs.iter().map(|f| (f.cursor.usr(), f.qname.clone())).collect();
    // usr -> verification of a function taken out of the module.
    let mut excluded: HashMap<String, String> = HashMap::new();
    for (usr, why) in analyzer::unmodeled_static_users(tu, &abs_path, &all_funcs, &tu_static_access) {
        excluded.insert(usr, why);
    }
    for (usr, why) in body_exclusions(tu, &all_funcs) {
        excluded.entry(usr).or_insert(why);
    }
    for (tpl_usr, tpl_qname) in &tpl_qname_of {
        excluded
            .entry(tpl_usr.clone())
            .or_insert_with(|| format!("not_verified:unsupported_ast:dependent_template:{tpl_qname}"));
    }
    let mut all_diagnostics = Vec::new();
    // Notes of functions taken out, from the pass that translated them.
    let mut kept_notes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let prefix = format!("__oxidized_{module_name}_");
    // The functions of the clean rustc run, with its module; `None` until
    // there is one.
    let mut clean: Option<(HashSet<String>, String, String)> = None;
    let mut first_rust_code = String::new();
    let mut module_error: Option<String> = None;
    let mut rendered_usrs: HashSet<String> = HashSet::new();
    loop {
        // Notes of the previous pass: a function taken out keeps them, a
        // surviving function records its own again against the module it
        // ends up in.
        for (usr, notes) in analyzer::take_assumptions() {
            if excluded.contains_key(&usr) {
                kept_notes.entry(usr).or_default().extend(notes);
            }
        }
        let active_funcs: Vec<&analyzer::AnalyzedFunc<'_>> =
            all_funcs.iter().filter(|f| !excluded.contains_key(&f.cursor.usr())).collect();
        if active_funcs.is_empty() {
            clean = Some((HashSet::new(), format!("#![forbid(unsafe_code)]\npub mod {module_name} {{\n}}\n"), String::new()));
            break;
        }
        let (sig_by_usr, ordered_sigs) =
            match init_function_signatures(&active_funcs, module_name, &sym_table) {
            Ok(v) => v,
            Err(FnError { message, usr }) => {
                excluded.insert(usr, format!("not_verified:unsupported_ast:{message}"));
                continue;
            }
        };
        let (rust_code, ffi_code) = match render_functions_with_sigs(
            tu,
            &abs_path,
            &ordered_sigs,
            &sig_by_usr,
            &fx,
            &tu_static_access,
            module_name,
        ) {
            Ok(pair) => pair,
            Err(FnError { message, usr }) => {
                let verdict = message.starts_with("thread_safety:")
                    || message.starts_with("reentrancy:")
                    || message.starts_with("contract_error:")
                    || message.starts_with("contract_mismatch:");
                let reason = message.split("|fn=").next().unwrap_or(&message).to_string();
                if verdict {
                    let sig = ordered_sigs.iter().find(|s| s.cursor.usr() == usr);
                    let function = sig
                        .map(|s| s.rust_symbol.strip_prefix(&prefix).unwrap_or(&s.rust_symbol).to_string())
                        .unwrap_or_default();
                    let cpp_line = sig.map(|s| s.cursor.location().line);
                    all_diagnostics.push(crate::diag::CppDiagnostic {
                        code: reason.split(':').next().unwrap_or("rejected").to_string(),
                        message: reason.clone(),
                        function,
                        primary: crate::diag::CppSpan { cpp_line, label: reason.clone() },
                        secondary: Vec::new(),
                        check: None,
                    });
                }
                excluded.insert(
                    usr,
                    if verdict { format!("rejected:{reason}") } else { format!("not_verified:unsupported_ast:{reason}") },
                );
                continue;
            }
        };
        if first_rust_code.is_empty() {
            first_rust_code = rust_code.clone();
        }
        rendered_usrs.extend(ordered_sigs.iter().map(|s| s.cursor.usr()));
        match verify_module_with_rustc_detailed(config, module_name, &rust_code, &ffi_code) {
            Ok((true, _, _)) => {
                // A function whose check rested on a contract this TU
                // refuted leaves the module too, so that the clean run is
                // over exactly the verified functions.
                let unresolved = unresolved_by_contract(&excluded, &qname_of);
                if unresolved.is_empty() {
                    clean = Some((ordered_sigs.iter().map(|s| s.cursor.usr()).collect(), rust_code, ffi_code));
                    break;
                }
                excluded.extend(unresolved);
            }
            Ok((false, stderr, crate_root_src)) => {
                let diagnostics = crate::diag::map_rustc_diagnostics(
                    &stderr,
                    module_name,
                    &rust_code,
                    &crate_root_src,
                );
                let named = name_diagnostics(&ordered_sigs, &diagnostics, &prefix);
                all_diagnostics.extend(diagnostics);
                if named.is_empty() {
                    let codes = extract_rustc_error_codes(&stderr);
                    let what = if codes.is_empty() {
                        crate::diag::first_error(&stderr).unwrap_or_default()
                    } else {
                        codes.join(",")
                    };
                    module_error = Some(format!("translator_defect:module:{what}"));
                    break;
                }
                for (usr, v) in named {
                    excluded.insert(usr, v);
                }
            }
            Err(e) => {
                module_error = Some(format!("rustc_error:{e}"));
                break;
            }
        }
    }
    // The notes of the last pass are those of its surviving functions and
    // of the functions it took out; both stay.
    analyzer::merge_notes(std::mem::take(&mut kept_notes));
    let (mut verified_usrs, rust_code, _ffi_code) = match clean {
        Some((set, r, f)) => (set, r, f),
        None => (HashSet::new(), String::new(), String::new()),
    };
    if !inst_to_tpl.is_empty() {
        let mut notes_map = analyzer::take_assumptions();
        let mut insts_by_tpl: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (inst_usr, tpl_usr) in &inst_to_tpl {
            if let Some(inst_notes) = notes_map.remove(inst_usr) {
                notes_map.entry(tpl_usr.clone()).or_default().extend(inst_notes);
            }
            if rendered_usrs.remove(inst_usr) {
                rendered_usrs.insert(tpl_usr.clone());
            }
            if let (Some(i_sym), Some(t_sym)) = (sym_table.get(inst_usr), sym_table.get(tpl_usr)) {
                for d in &mut all_diagnostics {
                    if d.function == i_sym {
                        d.function = t_sym.to_string();
                    }
                }
            }
            insts_by_tpl.entry(tpl_usr.clone()).or_default().push(inst_usr.clone());
        }
        analyzer::merge_notes(notes_map);

        let mut seen_diags = HashSet::new();
        all_diagnostics.retain(|d| {
            seen_diags.insert((
                d.function.clone(),
                d.code.clone(),
                d.primary.cpp_line,
                d.primary.label.clone(),
                d.message.clone(),
                d.check.clone(),
            ))
        });

        for (tpl_usr, mut inst_usrs) in insts_by_tpl {
            inst_usrs.sort();
            let mut first_rejected: Option<String> = None;
            let mut first_not_verified: Option<String> = None;
            for iu in &inst_usrs {
                let is_reported = fn_reports.iter().any(|r| &r.usr == iu);
                let was_ver = if is_reported {
                    verified_usrs.contains(iu)
                } else {
                    verified_usrs.remove(iu)
                };
                let ex = if is_reported {
                    excluded.get(iu).cloned()
                } else {
                    excluded.remove(iu)
                };
                if let Some(v) = ex {
                    if v.starts_with("rejected:") {
                        if first_rejected.is_none() {
                            first_rejected = Some(v);
                        }
                    } else if first_not_verified.is_none() {
                        first_not_verified = Some(v);
                    }
                } else if !was_ver && first_not_verified.is_none() {
                    first_not_verified = Some("not_verified:not_in_clean_run".to_string());
                }
            }
            if excluded
                .get(&tpl_usr)
                .is_some_and(|v| v.starts_with("not_verified:no_body:"))
            {
                continue;
            }
            if let Some(rej) = first_rejected {
                verified_usrs.remove(&tpl_usr);
                excluded.insert(tpl_usr, rej);
            } else if let Some(nv) = first_not_verified {
                verified_usrs.remove(&tpl_usr);
                excluded.insert(tpl_usr, nv);
            } else if !inst_usrs.is_empty() {
                let all_tu_local = inst_usrs
                    .iter()
                    .all(|u| inst_tu_local.get(u).copied().unwrap_or(false));
                if has_explicit_tpl_inst && !all_tu_local {
                    let qn = tpl_qname_of.get(&tpl_usr).cloned().unwrap_or_default();
                    excluded.insert(
                        tpl_usr,
                        format!("not_verified:unsupported_ast:explicit_template_instantiation:{qn}"),
                    );
                } else {
                    excluded.remove(&tpl_usr);
                    verified_usrs.insert(tpl_usr);
                }
            }
        }
    }
    if module_error.is_none() {
        for rep in &fn_reports {
            if !verified_usrs.contains(&rep.usr) {
                excluded.entry(rep.usr.clone()).or_insert_with(|| "not_verified:not_in_clean_run".to_string());
            }
        }
    }
    let (_oxidizable, reason) = file_outcome(&fn_reports, &verified_usrs, &excluded, module_error);
    let full_rust_code = if first_rust_code.is_empty() {
        rust_code.clone()
    } else {
        first_rust_code
    };
    OxidationResult {
        reason,
        rust_code,
        full_rust_code,
        functions: fn_reports,
        diagnostics: all_diagnostics,
        verified_usrs,
        excluded,
        rendered_usrs,
    }
}

/// Functions the translator does not render because they have no
/// brace-delimited body of their own: a defaulted special member (there is
/// no body to verify: `not_verified:no_body:defaulted_definition`), or a
/// body a macro produced at its expansion point (`body_from_macro`, or
/// `jni_stub_from_macro` for the `Java_*` boundary trampolines a generated
/// JNI header defines in the `.cc`).
fn body_exclusions(tu: &TranslationUnit<'_>, funcs: &[analyzer::AnalyzedFunc<'_>]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for f in funcs {
        let body = get_body(f.cursor);
        if is_real_body(tu, body) {
            continue;
        }
        let defaulted =
            tu.tokens(f.cursor.extent()).windows(2).any(|w| w[0].spelling == "=" && w[1].spelling == "default");
        if defaulted {
            out.push((f.cursor.usr(), "not_verified:no_body:defaulted_definition".to_string()));
        } else if crate::chrome::is_jni_stub_name(&f.qname) {
            out.push((f.cursor.usr(), "not_verified:unsupported_ast:jni_stub_from_macro".to_string()));
        } else if body.is_none() {
            out.push((f.cursor.usr(), "not_verified:unsupported_ast:body_from_macro".to_string()));
        }
    }
    out
}

/// The functions a rustc run named, by the Rust symbol of each (overloads
/// are distinct symbols), with the verdict: `rejected:<codes>` for verdict
/// codes, `not_verified:translator_defect:<codes>` when any code is not.
fn name_diagnostics(
    sigs: &[OxidizedFuncSig<'_>],
    diagnostics: &[crate::diag::CppDiagnostic],
    prefix: &str,
) -> Vec<(String, String)> {
    let mut named = Vec::new();
    for sig in sigs {
        let symbol = sig.rust_symbol.strip_prefix(prefix).unwrap_or(&sig.rust_symbol);
        let own: Vec<&crate::diag::CppDiagnostic> = diagnostics.iter().filter(|d| d.function == symbol).collect();
        if own.is_empty() {
            continue;
        }
        let mut codes: Vec<String> = own.iter().map(|d| d.code.clone()).collect();
        codes.sort();
        codes.dedup();
        let defect = own.iter().any(|d| !crate::diag::is_verdict(d));
        let refutes_contract =
            own.iter().any(|d| d.check.as_deref() == Some("callback_contract"));
        // A failure of the body's return check against its own
        // `rust::returns` declaration refutes that declaration for every
        // caller that relied on it.
        let refutes_returns =
            own.iter().any(|d| d.check.as_deref().is_some_and(|c| c.starts_with("require_returns_")));
        // A mutation through the shared view that a const method's `T*`
        // result is (`CppPtr::reborrow` / `into_mut` under the bound no
        // type satisfies).
        let through_const_view = own.iter().any(|d| {
            d.message.contains("CppMutableThroughConstView")
                || (d.code == "E0308" && crate::diag::is_view_into_exclusive_slot(d))
        });
        named.push((
            sig.cursor.usr(),
            if defect {
                format!("not_verified:translator_defect:{}", codes.join(","))
            } else if refutes_contract {
                format!("rejected:contract_mismatch:{}", codes.join(","))
            } else if refutes_returns {
                format!("rejected:returns_refuted:{}", codes.join(","))
            } else if through_const_view {
                format!("rejected:mutation_through_const_view:{}", codes.join(","))
            } else {
                format!("rejected:{}", codes.join(","))
            },
        ));
    }
    named
}

/// The file's verdict from its functions': `oxidized` when every function
/// with a body is in the clean run and there is at least one;
/// `no_functions` when nothing had a body to verify; otherwise the counts
/// of rejected, untranslated and bodiless functions. A defaulted special
/// member has no body and does not make its file partial.
fn file_outcome(
    fn_reports: &[FunctionReport],
    verified_usrs: &HashSet<String>,
    excluded: &HashMap<String, String>,
    module_error: Option<String>,
) -> (bool, String) {
    if let Some(e) = module_error {
        return (false, e);
    }
    let n_verified = fn_reports.iter().filter(|r| verified_usrs.contains(&r.usr)).count();
    let n_rejected = excluded.values().filter(|v| v.starts_with("rejected")).count();
    let n_no_body = excluded.values().filter(|v| v.starts_with("not_verified:no_body:")).count();
    let n_untranslated = excluded.len() - n_rejected - n_no_body;
    if n_verified > 0 && n_rejected == 0 && n_untranslated == 0 {
        return (true, "oxidized".to_string());
    }
    if n_verified == 0 && n_rejected == 0 && n_untranslated == 0 {
        return (false, "no_functions".to_string());
    }
    let mut reason = format!("partial:{n_rejected}_rejected,{n_untranslated}_untranslated");
    if n_no_body > 0 {
        reason.push_str(&format!(",{n_no_body}_no_body"));
    }
    (false, reason)
}

/// A translation failure and the function it occurred in.
pub struct FnError {
    pub message: String,
    pub usr: String,
}

fn init_function_signatures<'tu>(
    active_funcs: &[&analyzer::AnalyzedFunc<'tu>],
    module_name: &str,
    sym_table: &FuncSymbolTable,
) -> Result<(HashMap<String, OxidizedFuncSig<'tu>>, Vec<OxidizedFuncSig<'tu>>), FnError> {
    let mut sig_by_usr: HashMap<String, OxidizedFuncSig<'tu>> = HashMap::new();
    let mut ordered_sigs: Vec<OxidizedFuncSig<'tu>> = Vec::new();
    let mut fallback_table = sym_table.clone();

    for f in active_funcs {
        let c = f.cursor;
        let fail = |message: String| FnError { message, usr: c.usr() };
        if analyzer::in_dependent_context(c) {
            // A template body has no types to model until it is
            // instantiated; translating the pattern would check a function
            // that does not exist.
            return Err(fail(format!("dependent_template:{}", f.qname)));
        }
        let mut ret_info = classify_type(c.result_type()).map_err(fail)?;
        let owner = if c.kind() != K::FUNCTION_DECL { analyzer::owning_class(c) } else { None };
        let has_this = matches!(
            c.kind(),
            K::CXX_METHOD | K::CONVERSION_FUNCTION | K::CONSTRUCTOR | K::DESTRUCTOR
        ) && !c.is_static_method()
            && owner.is_some();
        // Direct const-vs-mut rule: `const` methods take `CppRef` (`this_is_mut = false`);
        // non-const methods, constructors, and destructors take `CppMut` (`this_is_mut = true`).
        let this_is_mut = has_this && !c.is_const_method();
        // A const method's `T*` result is a shared view when it may have
        // been reached through `this`; one derived from parameters, statics
        // and non-member calls alone is not the owner's to restrict.
        let const_view_result = has_this
            && !this_is_mut
            && ret_info.category == TypeCategory::MutRef
            && analyzer::returns_reach_this(c, get_body(c));
        if const_view_result {
            ret_info.category = if ret_info.pointee_ty.is_empty() { TypeCategory::Ptr } else { TypeCategory::ConstRef };
            ret_info.is_cpp_const_ref = true;
        }
        let (this_nominal, this_base_nominals) = if let (true, Some(ow)) = (has_this, owner) {
            (nominal_type_name(ow.ty()), collect_base_nominals(ow.ty()))
        } else {
            (String::new(), BTreeSet::new())
        };
        let mut param_infos = Vec::new();
        for arg in c.arguments() {
            let mut p_ti = classify_param_type(arg.ty()).map_err(fail)?;
            if p_ti.category == TypeCategory::Record && p_ti.is_borrowed_view {
                p_ti.category = TypeCategory::ScopedRecord;
            }
            if p_ti.category == TypeCategory::Ptr
                && p_ti.pointee_ty.is_empty()
                && crate::kernel::fn_deallocates_usr(c, &arg.usr())
            {
                p_ti.category = TypeCategory::MutRef;
            }
            param_infos.push((arg, p_ti));
        }

        let u = c.usr();
        let short_sym = sym_table
            .get(&u)
            .map(str::to_string)
            .unwrap_or_else(|| fallback_table.intern(&u, &f.qname));
        let rust_sym = format!("__oxidized_{module_name}_{short_sym}");
        let has_local_record_slots = get_body(c).is_some_and(|b| {
            b.walk().into_iter().any(|n| {
                matches!(n.kind(), K::CXX_FOR_RANGE_STMT | K::UNEXPOSED_DECL)
                    || (n.kind() == K::VAR_DECL
                        && n.storage_class() != StorageClass::STATIC
                        && classify_type(n.ty())
                            .is_ok_and(|ti| ti.category == TypeCategory::Record))
            })
        });
        let sig = OxidizedFuncSig {
            cursor: c,
            owner,
            qname: f.qname.clone(),
            rust_symbol: rust_sym,
            ret_info,
            has_this,
            this_is_mut,
            const_view_result,
            this_nominal,
            this_base_nominals,
            param_infos,
            mutated_fields: f.mutated_fields.clone(),
            reassigned_fields: f.reassigned_fields.clone(),
            unverified_rawptr_fields: f.unverified_rawptr_fields.clone(),
            rawptr_field_basis: f.rawptr_field_basis.clone(),
            has_local_record_slots,
            locks_required: analyzer::locks_required(c),
        };
        sig_by_usr.insert(u, sig.clone());
        ordered_sigs.push(sig);
    }

    Ok((sig_by_usr, ordered_sigs))
}


struct TranslatedFunction {
    rust_fns: Vec<RustFn>,
    extern_decls: Vec<ExternFnDecl>,
    safe_wrappers: Vec<SafeWrapperFn>,
    ffi_export: Option<FfiExportFn>,
    nominal_types: BTreeSet<String>,
    nominal_markers: BTreeMap<String, NominalMarker>,
    upcasts: BTreeSet<(String, String)>,
}

fn render_functions_with_sigs<'tu>(
    tu: &TranslationUnit<'tu>,
    abs_path: &str,
    ordered_sigs: &[OxidizedFuncSig<'tu>],
    sig_by_usr: &HashMap<String, OxidizedFuncSig<'tu>>,
    fx: &analyzer::TuEffects,
    tu_static_access: &HashMap<String, analyzer::StaticAccess>,
    module_name: &str,
) -> Result<(String, String), FnError> {
    let mut all_extern_decls: Vec<ExternFnDecl> = Vec::new();
    let mut all_safe_wrappers: Vec<SafeWrapperFn> = Vec::new();
    let mut all_ffi_exports: Vec<FfiExportFn> = Vec::new();
    let mut all_rust_fns: Vec<RustFn> = Vec::new();
    let mut all_nominal_types = BTreeSet::new();
    let mut all_nominal_markers: BTreeMap<String, NominalMarker> = BTreeMap::new();
    let mut all_upcasts: BTreeSet<(String, String)> = BTreeSet::new();
    let contracts = analyzer::without_notes(|| contract_graph(ordered_sigs, fx, module_name));

    for (idx, sig) in ordered_sigs.iter().enumerate() {
        let sig_file = sig
            .cursor
            .location()
            .file
            .as_deref()
            .map(analyzer::lex_normpath)
            .unwrap_or_default();
        let is_in_main_cc = sig_file == abs_path;
        analyzer::begin_function_notes(&sig.cursor.usr());
        let mut bounded_bind_calls = HashSet::new();
        let translator = FunctionTranslator::new(
            tu,
            abs_path,
            sig,
            sig_by_usr,
            fx,
            module_name,
            idx,
            &contracts,
            tu_static_access,
            &mut bounded_bind_calls,
        );
        let translated = translator.translate().map_err(|e| FnError {
            message: if e.starts_with("thread_safety:")
                || e.starts_with("reentrancy:")
                || e.starts_with("contract_error:")
                || e.starts_with("contract_mismatch:")
            {
                format!("{e}|fn={}", sig.qname)
            } else {
                e
            },
            usr: sig.cursor.usr(),
        })?;
        all_extern_decls.extend(translated.extern_decls);
        all_safe_wrappers.extend(translated.safe_wrappers);
        all_rust_fns.extend(translated.rust_fns);
        all_nominal_types.extend(translated.nominal_types);
        for (nom, m) in translated.nominal_markers {
            all_nominal_markers.entry(nom).or_default().join(m);
        }
        all_upcasts.extend(translated.upcasts);

        if is_in_main_cc && !sig.qname.contains("#inst") {
            if let Some(export) = translated.ffi_export {
                all_ffi_exports.push(export);
            }
        }
    }

    let rust_module = RustModule {
        module_name: module_name.to_string(),
        fns: all_rust_fns,
    };
    let rust_code = rust_module.render();

    for (derived, base) in &all_upcasts {
        all_nominal_types.insert(derived.clone());
        all_nominal_types.insert(base.clone());
    }
    let nominal_structs = all_nominal_types
        .iter()
        .map(|nom| {
            let marker = all_nominal_markers.get(nom).cloned().unwrap_or_default();
            (nom.clone(), marker.phantom())
        })
        .collect();
    let contract_lines = if contracts.is_empty() {
        Vec::new()
    } else {
        render_contract_graph(&contracts)
    };
    let ffi_module = FfiModule {
        module_name: module_name.to_string(),
        nominal_structs,
        upcasts: all_upcasts.into_iter().collect(),
        contract_lines,
        extern_decls: all_extern_decls,
        safe_wrappers: all_safe_wrappers,
        ffi_exports: all_ffi_exports,
    };
    let ffi_code = ffi_module.render();

    Ok((rust_code, ffi_code))
}
