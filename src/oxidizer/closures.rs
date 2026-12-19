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


//! Lambda lowering, capture-tuple shadow typing, and callback source shadow
//! resolution.

use super::*;

/// Whether a capture shadow type is emitted inside a thunk's `'a_ret` lifetime
/// scope (`FrameBorrow`) or inside a static type/check position (`StaticType`,
/// where `'a_ret` is not in scope).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ShadowScope {
    FrameBorrow,
    StaticType,
}

/// has been paired with the lambda's capture children.
pub(super) enum CaptureSource<'tu> {
    This,
    Var { declared_ty: Type<'tu>, by_ref: bool, callback_param: bool, this_rooted: bool },
    /// An entry whose child could not be identified: typed with no source.
    Unknown,
}


impl<'a, 'tu> FunctionTranslator<'a, 'tu> {
    pub(super) fn peel_capture_expr(mut e: Cursor<'tu>) -> Cursor<'tu> {
        loop {
            e = analyzer::strip_implicit(e);
            let next = match e.kind() {
                K::PAREN_EXPR | K::CXX_FUNCTIONAL_CAST_EXPR | K::UNEXPOSED_EXPR => {
                    let ch = expr_children(e);
                    (ch.len() == 1).then(|| ch[0])
                }
                K::CALL_EXPR => {
                    let callee = e.referenced();
                    let args = analyzer::call_args(e);
                    let forwards = callee.is_some_and(analyzer::is_std_forwarding_fn);
                    let same_type_ctor = callee.is_some_and(|c| c.kind() == K::CONSTRUCTOR)
                        && args.len() == 1
                        && nominal_type_name(args[0].ty()) == nominal_type_name(e.ty());
                    (args.len() == 1 && (forwards || same_type_ctor)).then(|| args[0])
                }
                _ => None,
            };
            match next {
                Some(n) if n.key() != e.key() => e = n,
                _ => return e,
            }
        }
    }

    /// `&Class::Method` / `&Function`: static code, not a capture.
    pub(super) fn is_code_ref(e: Cursor<'tu>) -> bool {
        let target = match e.kind() {
            K::UNARY_OPERATOR if e.unary_operator_spelling() == "&" => {
                expr_children(e).first().copied().map(analyzer::strip_implicit)
            }
            K::DECL_REF_EXPR => Some(e),
            _ => None,
        };
        target.is_some_and(|t| {
            t.kind() == K::DECL_REF_EXPR
                && t.referenced().is_some_and(|r| analyzer::is_func_kind(r.kind()))
        })
    }

    /// Whether `decl` is an owning `rust::fn_mut` callback parameter of the
    /// current function (matching `analyzer::callback_slots`). Its captures are
    /// the caller's obligation (`caller_obligation:callback_capture`), so it is
    /// plain data here.
    pub(super) fn is_callback_param(&self, decl: Option<Cursor<'tu>>) -> bool {
        decl.and_then(|r| self.env.get(&r.usr())).is_some_and(|b| {
            self.sig
                .param_infos
                .iter()
                .any(|(p, _)| p.usr() == b.usr && analyzer::is_callback_slot_param(*p))
        })
    }

    /// Whether `e` reads `this` or a member of it: the pointee of such a
    /// capture is owned by the object, and no frame lifetime describes it.
    pub(super) fn expr_is_this_rooted(&self, e: Cursor<'tu>) -> bool {
        e.walk().into_iter().any(|n| match n.kind() {
            K::CXX_THIS_EXPR => true,
            K::MEMBER_REF_EXPR => {
                analyzer::own_field_ref(n, self.sig.owner).is_some()
                    || (n.children().is_empty()
                        && n.referenced().is_some_and(|r| {
                            (r.kind() == K::CXX_METHOD && !r.is_static_method())
                                || r.kind() == K::FIELD_DECL
                        }))
            }
            _ => false,
        })
    }

    /// The borrow a pointer-like or reference capture of `held` stands
    /// for, with the bind thunk's lifetime (`'a_ret`, unified over the
    /// thunk's borrowed parameters by `emit_value_thunk`). The pointee is
    /// `CppPlainData` when its layout carries nothing another thread could
    /// observe, else its nominal type. The capture is always a shared
    /// borrow, whatever the C++ constness: the frame keeps its own access
    /// to the pointee, so handing the capture to another thread shares the
    /// object and needs `Sync`, which `CppRef` demands and `CppMut` would
    /// not.
    pub(super) fn borrowed_capture_type(&mut self, held: Type<'tu>, by_ref: bool) -> String {
        let t = analyzer::strip_ref(held);
        let ct = t.canonical();
        fn target_is_unsync_mut(pt: Type<'_>) -> bool {
            !analyzer::is_const_type(pt)
                && !analyzer::type_has_attr(pt, "rust::sync")
                && !analyzer::is_atomic_type(pt)
        }
        let is_readonly_string_view = analyzer::type_decl(ct).is_some_and(|d| {
            let trusted_ns = matches!(
                analyzer::qualified_namespaces(d).last().map(String::as_str),
                Some("std" | "absl" | "base" | "blink")
            );
            matches!(
                d.spelling().as_str(),
                "basic_string_view" | "string_view" | "cstring_view" | "StringPiece"
            ) && (analyzer::is_std_or_abseil_header(d)
                || !crate::chrome::builtin_decl_contracts(d).is_empty())
                && trusted_ns
        });
        let record_has_mut_ptr_field = |rec: Type<'tu>| -> bool {
            fn walk(ty: Type<'_>, depth: u32, seen: &mut HashSet<String>) -> bool {
                if depth > 8 {
                    return false;
                }
                let c = ty.canonical();
                if matches!(c.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
                    return walk(c.array_element_type(), depth + 1, seen);
                }
                if matches!(c.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                    return target_is_unsync_mut(c.pointee());
                }
                if c.kind() != TK::RECORD {
                    return false;
                }
                if analyzer::type_has_attr(c, "rust::owns_args") {
                    return (0..c.num_template_arguments().max(0)).any(|i| {
                        c.template_argument_type(i as u32)
                            .is_some_and(|a| walk(a, depth + 1, seen))
                    });
                }
                if let Some(d) = analyzer::type_decl(c) {
                    let u = d.definition().unwrap_or(d).usr();
                    if !u.is_empty() && !seen.insert(u) {
                        return false;
                    }
                }
                c.fields()
                    .into_iter()
                    .any(|f| walk(f.ty(), depth + 1, seen))
                    || c.base_classes()
                        .into_iter()
                        .any(|b| walk(b.ty(), depth + 1, seen))
            }
            walk(rec, 0, &mut HashSet::new())
        };
        let inner_mut_view = if ct.kind() == TK::POINTER {
            target_is_unsync_mut(ct.pointee())
        } else if analyzer::is_std_reference_wrapper(t)
            || analyzer::type_has_attr(t, "rust::raw_ptr")
        {
            ct.template_argument_type(0).is_some_and(target_is_unsync_mut)
        } else if !analyzer::type_has_attr(t, "rust::sync")
            && (analyzer::type_has_attr(t, "gsl::Pointer")
                || (!by_ref && analyzer::is_non_owning_type(t)))
            && !is_readonly_string_view
        {
            let mut_tpl_arg = (0..ct.num_template_arguments().max(0))
                .any(|i| ct.template_argument_type(i as u32).is_some_and(target_is_unsync_mut));
            mut_tpl_arg || record_has_mut_ptr_field(ct)
        } else {
            false
        };
        let outer_mut_ref = (by_ref
            || matches!(held.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE))
            && target_is_unsync_mut(t);
        if inner_mut_view || outer_mut_ref {
            return "CppRef<'a_ret, CppRawPointer>".to_string();
        }
        let type_arg_count = (0..ct.num_template_arguments().max(0))
            .filter(|&i| ct.template_argument_type(i as u32).is_some())
            .count();
        let pointee = if ct.kind() == TK::POINTER {
            Some(ct.pointee())
        } else if analyzer::is_std_reference_wrapper(t) {
            ct.template_argument_type(0)
        } else if analyzer::is_pointer_like(t)
            && ct.num_template_arguments() > 0
            && (type_arg_count <= 1
                || is_readonly_string_view
                || analyzer::type_has_attr(t, "rust::raw_ptr"))
        {
            ct.template_argument_type(0)
        } else if analyzer::is_pointer_like(t) {
            None
        } else {
            // A reference member of a closure: `held` is `T&`.
            Some(t)
        };
        let shadow = match pointee {
            Some(pt) if analyzer::is_plain_data_type(pt) => "CppPlainData".to_string(),
            Some(pt) => self.note_marked_nominal(pt),
            None => self.note_marked_nominal(t),
        };
        format!("CppRef<'a_ret, {shadow}>")
    }

    /// Registers the nominal type of `t` together with what decides the
    /// auto traits of its generated `CppType_*` declaration (see
    /// `NominalMarker::phantom`): its own `rust::send` / `rust::sync`
    /// markers, or, for an unmarked ordinary value type, the shadows of its
    /// members (`composed_shadow`). A composition is recorded against the
    /// function as `structural:<type>`.
    pub(super) fn note_marked_nominal(&mut self, t: Type<'tu>) -> String {
        let nom = nominal_type_name(t);
        self.nominal_types.insert(nom.clone());
        let mut m = NominalMarker {
            send: analyzer::type_has_own_attr(t, "rust::send"),
            sync: analyzer::type_has_own_attr(t, "rust::sync"),
            composed: None,
        };
        let known = self.nominal_markers.get(&nom).is_some_and(|k| k.composed.is_some());
        if !m.send && !m.sync && !known && self.composing.insert(nom.clone()) {
            m.composed = self.composed_shadow(t);
            self.composing.remove(&nom);
        }
        if m.composed.is_some() || known {
            analyzer::note_assumption(format!("structural:{nom}"));
        }
        self.nominal_markers.entry(nom.clone()).or_default().join(m);
        nom
    }

    /// The member tuple an unmarked record's shadow holds, when the record
    /// is an ordinary value type: a complete record without a contract of
    /// its own (`analyzer::record_may_compose`) whose copy, move and
    /// destruction are the defaulted ones or audited (`rust::inert_copy`),
    /// or a library container (`rust::owns_args` / `rust::container`) over
    /// its type arguments. The tuple lists every field and base through
    /// `member_shadow_type`, plus `Cell<()>` for a `mutable` field, so that
    /// rustc composes `Send` and `Sync` the way it does for a Rust struct.
    /// `None` leaves the nominal at `!Send + !Sync`.
    pub(super) fn composed_shadow(&mut self, t: Type<'tu>) -> Option<String> {
        let ct = t.canonical();
        if ct.kind() != TK::RECORD {
            return None;
        }
        let d = analyzer::type_decl(ct)?;
        let def = d.definition().unwrap_or(d);
        let mut parts = Vec::new();
        if analyzer::type_has_attr(t, "rust::owns_args")
            || analyzer::decl_has_attr(Some(def), "rust::container")
        {
            // The contract names the type arguments as what the value
            // holds; the instantiation need not be complete in this TU.
            let n = ct.num_template_arguments().max(0) as u32;
            for i in 0..n {
                if let Some(a) = ct.template_argument_type(i) {
                    parts.push(self.member_shadow_type(a));
                }
            }
        } else if analyzer::is_user_record(def) {
            if ct.size_of() < 0 || !analyzer::record_may_compose(def) {
                return None;
            }
            // The nominal also stands for pointees, where the dynamic type
            // of a polymorphic class may hold state its declaration does
            // not show (an interface with a stateful implementation).
            if ct.methods().iter().any(|m| m.is_virtual_method()) {
                return None;
            }
            if !analyzer::special_members_are_defaulted(ct)
                && !analyzer::type_has_own_attr(t, "rust::inert_copy")
            {
                return None;
            }
            let is_rc = analyzer::decl_has_attr(Some(def), "rust::rc");
            for f in ct.fields() {
                if analyzer::guarded_by_lock(f).is_some() {
                    parts.push(format!(
                        "std::sync::Mutex<{}>",
                        self.member_shadow_type(f.ty())
                    ));
                    continue;
                }
                parts.push(self.member_shadow_type(f.ty()));
                let is_lock = analyzer::type_has_attr(f.ty(), "rust::lock");
                let is_atomic = analyzer::is_atomic_type(f.ty());
                let rc_mutable = is_rc
                    && !analyzer::is_const_type(f.ty())
                    && !is_atomic
                    && !is_lock;
                if (f.is_mutable_field() && !is_lock) || rc_mutable {
                    parts.push("core::cell::Cell<()>".to_string());
                }
            }
            for b in ct.base_classes() {
                if analyzer::type_has_own_attr(b.ty(), "rust::rc_atomic") {
                    parts.push("CppPlainData".to_string());
                } else if analyzer::type_has_own_attr(b.ty(), "rust::rc") {
                    parts.push("CppRawPointer".to_string());
                } else if analyzer::type_has_attr(b.ty(), "rust::rc") {
                    let nom = self.note_marked_nominal(b.ty());
                    parts.push(format!("CppOwned<{nom}>"));
                } else {
                    parts.push(self.member_shadow_type(b.ty()));
                }
            }
        } else {
            return None;
        }
        Some(format!("({})", parts.iter().map(|p| format!("{p},")).collect::<String>()))
    }

    /// The shadow of a value a record holds by value, as a field, a base
    /// subobject or a container element. A pointer, reference or pointer
    /// wrapper is `CppRawPointer` (neither trait: it aliases something the
    /// record does not own); a stateless library value (an allocator, a
    /// comparator) is plain data; everything else is typed as a by-value
    /// capture is, which registers a nested record for composition.
    pub(super) fn member_shadow_type(&mut self, ty: Type<'tu>) -> String {
        let ct = ty.canonical();
        match ct.kind() {
            TK::LVALUEREFERENCE
            | TK::RVALUEREFERENCE
            | TK::POINTER
            | TK::MEMBERPOINTER
            | TK::BLOCKPOINTER => return "CppRawPointer".to_string(),
            TK::CONSTANTARRAY | TK::INCOMPLETEARRAY => {
                return self.member_shadow_type(ct.array_element_type());
            }
            TK::ATOMIC => {
                return if analyzer::is_plain_data_type(ct.atomic_value_type()) {
                    "CppPlainData".to_string()
                } else {
                    "CppRawPointer".to_string()
                };
            }
            _ => {}
        }
        if analyzer::is_plain_data_type(ty) {
            return "CppPlainData".to_string();
        }
        if analyzer::is_pointer_like(ty)
            || analyzer::is_non_owning_type(ty)
            || analyzer::type_contains_fn_mut(ty)
        {
            return "CppRawPointer".to_string();
        }
        if ct.kind() == TK::RECORD
            && analyzer::type_decl(ct).is_some_and(|d| !analyzer::is_user_record(d))
            && analyzer::value_is_stateless(ty)
        {
            return "CppPlainData".to_string();
        }
        self.capture_type_for_type(ty, false, false, false, false, ShadowScope::StaticType)
    }

    fn non_owning_capture_shadow(
        &mut self,
        held: Type<'tu>,
        by_ref: bool,
        nom: &str,
        this_rooted: bool,
        scope: ShadowScope,
    ) -> String {
        if scope == ShadowScope::StaticType || this_rooted {
            self.nominal_types.insert(nom.to_string());
            return format!("CppUnverifiedCapture<{nom}>");
        }
        self.borrowed_capture_type(held, by_ref)
    }

    /// A strong reference to the refcounted `pointee`. Whether a second
    /// owner may live on another sequence is a property of the count, not
    /// of the pointee: `rust::rc_atomic` on the refcount base says so.
    pub(super) fn rc_shadow(&mut self, pointee: Type<'tu>) -> String {
        let nom = self.note_marked_nominal(pointee);
        if analyzer::type_has_attr(pointee, "rust::rc_atomic") {
            format!("CppRc<{nom}, CppAtomicRefCount>")
        } else {
            format!("CppRc<{nom}>")
        }
    }

    /// The shadow type of a capture from the type it holds. `by_ref` is a
    /// reference member of a closure; `callback_param` is a `rust::fn_mut`
    /// parameter of the current function (see `is_callback_param`);
    /// `this_rooted` says the pointee belongs to the object rather than
    /// the frame (`expr_is_this_rooted`); `retained_receiver` says the
    /// capture is the receiver of a `rust::rc_clone` bind, the one place
    /// where a raw pointer to a refcounted object is turned into a strong
    /// reference by the library. A raw pointer anywhere else (a lambda
    /// member, a plain argument) stays the borrow it is in C++: a
    /// `scoped_refptr` is the only handle that owns by itself.
    pub(super) fn capture_type_for_type(
        &mut self,
        held: Type<'tu>,
        by_ref: bool,
        callback_param: bool,
        this_rooted: bool,
        retained_receiver: bool,
        scope: ShadowScope,
    ) -> String {
        let t = analyzer::strip_ref(held);
        let nom = nominal_type_name(t);
        let ct = t.canonical();
        if retained_receiver && !by_ref && !analyzer::type_has_attr(t, "rust::weak") {
            if ct.kind() == TK::POINTER && analyzer::type_has_attr(ct.pointee(), "rust::rc") {
                return self.rc_shadow(ct.pointee());
            }
            if analyzer::is_pointer_like(t) && ct.num_template_arguments() > 0 {
                if let Some(a0) = ct.template_argument_type(0) {
                    if analyzer::type_has_attr(a0, "rust::rc") {
                        return self.rc_shadow(a0);
                    }
                }
            }
        }
        if by_ref {
            return self.non_owning_capture_shadow(held, true, &nom, this_rooted, scope);
        }
        if analyzer::type_has_attr(t, "rust::rc") && !analyzer::is_pointer_like(t) {
            let managed = ct
                .template_argument_type(0)
                .filter(|_| ct.num_template_arguments() > 0)
                .unwrap_or(t);
            if analyzer::is_non_owning_type(managed)
                || analyzer::type_contains_fn_mut(managed)
                || analyzer::record_has_raw_ptr_and_custom_dtor(managed)
            {
                return self.non_owning_capture_shadow(held, false, &nom, this_rooted, scope);
            }
            return self.rc_shadow(managed);
        }
        if analyzer::type_has_attr(t, "rust::weak") {
            self.nominal_types.insert(nom.clone());
            return format!("CppWeak<{nom}>");
        }
        if analyzer::type_contains_fn_mut(t) {
            if callback_param && analyzer::type_has_attr(t, "rust::fn_mut") {
                return "CppPlainData".to_string();
            }
            return self.non_owning_capture_shadow(held, false, &nom, this_rooted, scope);
        }
        if analyzer::type_has_attr(t, "rust::box") {
            let pointee = ct
                .template_argument_type(0)
                .filter(|_| ct.num_template_arguments() > 0);
            if pointee.is_some_and(|pt| {
                analyzer::is_non_owning_type(pt)
                    || analyzer::type_contains_fn_mut(pt)
                    || analyzer::record_has_raw_ptr_and_custom_dtor(pt)
            }) {
                return self.non_owning_capture_shadow(held, false, &nom, this_rooted, scope);
            }
            let shadow = match pointee {
                Some(pt) if analyzer::is_plain_data_type(pt) => "CppPlainData".to_string(),
                Some(pt) => self.note_marked_nominal(pt),
                None => self.note_marked_nominal(t),
            };
            // The deleter moves with the pointer and runs where the
            // pointee is destroyed: it is a second capture unless it
            // holds nothing.
            let deleter = ct
                .template_argument_type(1)
                .filter(|_| ct.num_template_arguments() > 1);
            let deleter = match deleter {
                None => "CppPlainData".to_string(),
                Some(dt) if analyzer::is_plain_data_type(dt) || analyzer::value_is_stateless(dt) => {
                    "CppPlainData".to_string()
                }
                Some(dt) => {
                    let is_ref = matches!(
                        dt.canonical().kind(),
                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    );
                    self.capture_type_for_type(dt, is_ref, false, this_rooted, false, scope)
                }
            };
            return format!("CppBox<{shadow}, {deleter}>");
        }
        if analyzer::is_plain_data_type(t) {
            return "CppPlainData".to_string();
        }
        if analyzer::is_pointer_like(t)
            || analyzer::is_non_owning_type(t)
            || analyzer::record_has_raw_ptr_and_custom_dtor(t)
        {
            return self.non_owning_capture_shadow(held, false, &nom, this_rooted, scope);
        }
        let nom = self.note_marked_nominal(t);
        format!("CppOwned<{nom}>")
    }

    pub(super) fn lambda_runs_synchronously_on_caller(&self, lambda: Cursor<'tu>) -> bool {
        let report = analyzer::without_notes(|| {
            analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                lambda,
                self.sig.owner,
                self.fx,
            )
        });
        report.contract_error.is_none()
            && !report.through_storage
            && report.forwards.is_empty()
            && report
                .requirement
                .as_ref()
                .is_none_or(|r| r.call_bounded && !r.bounds.send && !r.bounds.static_)
    }

    pub(super) fn lambda_runs_synchronously_while_locked(&self, lambda: Cursor<'tu>) -> bool {
        let report = analyzer::without_notes(|| {
            analyzer::callback_value_is_handed(
                self.fn_cursor,
                &self.parents,
                lambda,
                self.sig.owner,
                self.fx,
            )
        });
        let local_var_init = self.eval_ctx.local_ref_init
            && analyzer::strip_up(&self.parents, lambda).is_some_and(|p| {
                p.kind() == K::VAR_DECL
                    && p.storage_class() != StorageClass::STATIC
                    && !p.is_thread_local()
            });
        report.contract_error.is_none()
            && (!report.through_storage || local_var_init)
            && report.forwards.is_empty()
            && report
                .requirement
                .as_ref()
                .is_none_or(|r| r.call_bounded && !r.bounds.send && !r.bounds.static_)
    }

    pub(super) fn ensure_lambdas_translated(&mut self, expr: Cursor<'tu>) -> Result<(), String> {
        for n in walk_without_lambda_bodies(expr) {
            if n.kind() == K::LAMBDA_EXPR && !self.translated_lambdas.contains(&n.key()) {
                self.translate_lambda_expr(n)?;
            }
        }
        Ok(())
    }

    pub(super) fn translate_lambda_expr(&mut self, lambda: Cursor<'tu>) -> Result<(), String> {
        let fn_spell = self.fn_cursor.spelling_location().file.map(|f| analyzer::lex_normpath(&f));
        let lam_spell = lambda.spelling_location().file.map(|f| analyzer::lex_normpath(&f));
        if fn_spell.is_some() && lam_spell != fn_spell {
            return Ok(());
        }
        let Some(closure_decl) = analyzer::type_decl(lambda.ty().canonical()) else {
            return Ok(());
        };
        let Some(call_op) = closure_decl
            .definition()
            .unwrap_or(closure_decl)
            .children()
            .into_iter()
            .find(|c| c.kind() == K::CXX_METHOD && c.spelling() == "operator()")
        else {
            return Ok(());
        };
        let Some(lam_body) = get_body(lambda).or_else(|| get_body(call_op)) else {
            return Ok(());
        };
        let mut ret_info = match classify_type(call_op.result_type()) {
            Ok(ti) => ti,
            Err(_) => return Ok(()),
        };
        let lam_params: Vec<Cursor<'tu>> = {
            let direct: Vec<_> = lambda
                .children()
                .into_iter()
                .filter(|c| c.kind() == K::PARM_DECL)
                .collect();
            if !direct.is_empty() {
                direct
            } else {
                call_op.arguments()
            }
        };
        let mut param_infos = Vec::new();
        let mut seen_param_usrs = HashSet::new();
        for p in lam_params {
            let Ok(mut p_ti) = classify_type(p.ty()) else {
                return Ok(());
            };
            if p_ti.category == TypeCategory::Record && p_ti.is_borrowed_view {
                p_ti.category = TypeCategory::ScopedRecord;
            }
            seen_param_usrs.insert(p.usr());
            param_infos.push((p, p_ti));
        }
        let is_mutable_lambda = !call_op.is_const_method();
        for init_cap in lambda.children().into_iter().filter(|c| c.kind() == K::VAR_DECL) {
            let Ok(mut c_ti) = classify_type(init_cap.ty()) else {
                return Ok(());
            };
            if !is_mutable_lambda
                && init_cap.ty().canonical().kind() != TK::LVALUEREFERENCE
                && c_ti.category == TypeCategory::Record
            {
                c_ti.category = TypeCategory::ConstRef;
                c_ti.rust_scalar_ty = "usize".to_string();
                c_ti.is_cpp_const_ref = true;
            }
            if seen_param_usrs.insert(init_cap.usr()) {
                param_infos.push((init_cap, c_ti));
            }
        }
        let body_local_usrs: HashSet<String> = lam_body
            .walk()
            .into_iter()
            .filter(|c| c.kind() == K::VAR_DECL)
            .map(|c| c.usr())
            .filter(|u| !u.is_empty())
            .collect();
        for n in lam_body.walk() {
            if n.kind() != K::DECL_REF_EXPR {
                continue;
            }
            let Some(decl) = n.referenced() else {
                continue;
            };
            let u = decl.usr();
            if u.is_empty() || u == "__this__" || seen_param_usrs.contains(&u) {
                continue;
            }
            let Some(outer_b) = self.env.get(&u) else {
                // libclang 21 does not emit init-capture `VAR_DECL`s as direct
                // children of `LAMBDA_EXPR`, but `DECL_REF_EXPR`s in the body
                // still resolve to the init-capture's `VAR_DECL`.
                if decl.kind() == K::VAR_DECL
                    && decl.storage_class() != StorageClass::STATIC
                    && !decl.is_thread_local()
                    && !body_local_usrs.contains(&u)
                {
                    let Ok(mut c_ti) = classify_type(decl.ty()) else {
                        return Ok(());
                    };
                    if !is_mutable_lambda
                        && decl.ty().canonical().kind() != TK::LVALUEREFERENCE
                        && c_ti.category == TypeCategory::Record
                    {
                        c_ti.category = TypeCategory::ConstRef;
                        c_ti.rust_scalar_ty = "usize".to_string();
                        c_ti.is_cpp_const_ref = true;
                    }
                    if seen_param_usrs.insert(u) {
                        param_infos.push((decl, c_ti));
                    }
                }
                continue;
            };
            let by_ref = analyzer::lambda_captures_decl_by_ref(lambda, decl);
            let cap_ti = if by_ref {
                match outer_b.type_info.category {
                    TypeCategory::Record
                    | TypeCategory::ScopedRecord
                    | TypeCategory::RvalueRef => {
                        let is_const = analyzer::is_const_type(decl.ty());
                        TypeInfo {
                            category: if is_const {
                                TypeCategory::ConstRef
                            } else {
                                TypeCategory::MutRef
                            },
                            rust_scalar_ty: "usize".to_string(),
                            nominal_ty: outer_b.type_info.nominal_ty.clone(),
                            pointee_ty: String::new(),
                            is_cpp_const_ref: is_const,
                            points_to_code: outer_b.type_info.points_to_code,
                            base_nominals: outer_b.type_info.base_nominals.clone(),
                            bound_captures: None,
                            is_borrowed_view: outer_b.type_info.is_borrowed_view,
                        }
                    }
                    _ => outer_b.type_info.clone(),
                }
            } else {
                let decl_is_lval_ref = decl.ty().canonical().kind() == TK::LVALUEREFERENCE;
                match outer_b.type_info.category {
                    TypeCategory::Record
                    | TypeCategory::ScopedRecord
                    | TypeCategory::RvalueRef => TypeInfo {
                        category: if is_mutable_lambda {
                            if outer_b.type_info.is_borrowed_view {
                                TypeCategory::ScopedRecord
                            } else {
                                TypeCategory::Record
                            }
                        } else {
                            TypeCategory::ConstRef
                        },
                        rust_scalar_ty: "usize".to_string(),
                        nominal_ty: outer_b.type_info.nominal_ty.clone(),
                        pointee_ty: String::new(),
                        is_cpp_const_ref: !is_mutable_lambda,
                        points_to_code: outer_b.type_info.points_to_code,
                        base_nominals: outer_b.type_info.base_nominals.clone(),
                        bound_captures: None,
                        is_borrowed_view: outer_b.type_info.is_borrowed_view,
                    },
                    TypeCategory::ConstRef | TypeCategory::MutRef
                        if !outer_b.type_info.pointee_ty.is_empty() =>
                    {
                        match classify_type(analyzer::strip_ref(decl.ty())) {
                            Ok(ti) => ti,
                            Err(_) => outer_b.type_info.clone(),
                        }
                    }
                    TypeCategory::ConstRef | TypeCategory::MutRef if decl_is_lval_ref => TypeInfo {
                        category: if is_mutable_lambda {
                            TypeCategory::Record
                        } else {
                            TypeCategory::ConstRef
                        },
                        rust_scalar_ty: "usize".to_string(),
                        nominal_ty: outer_b.type_info.nominal_ty.clone(),
                        pointee_ty: String::new(),
                        is_cpp_const_ref: !is_mutable_lambda,
                        points_to_code: outer_b.type_info.points_to_code,
                        base_nominals: outer_b.type_info.base_nominals.clone(),
                        bound_captures: None,
                        is_borrowed_view: outer_b.type_info.is_borrowed_view,
                    },
                    _ => outer_b.type_info.clone(),
                }
            };
            seen_param_usrs.insert(u);
            param_infos.push((decl, cap_ti));
        }

        let owner_usr = self.sig.owner.map(|o| o.usr());
        let captures_star_this = self.sig.has_this
            && lambda.ty().fields().iter().any(|f| {
                f.ty().canonical().kind() == TK::RECORD
                    && analyzer::type_decl(f.ty().canonical()).map(|d| d.usr()) == owner_usr
            });
        let captures_this_ptr = self.sig.has_this
            && !captures_star_this
            && (lambda.ty().fields().iter().any(|f| {
                f.ty().canonical().kind() == TK::POINTER
                    && analyzer::type_decl(f.ty().canonical().pointee()).map(|d| d.usr())
                        == owner_usr
            }) || lam_body.walk().into_iter().any(|m| {
                m.kind() == K::CXX_THIS_EXPR
                    || (m.kind() == K::MEMBER_REF_EXPR
                        && analyzer::own_field_ref(m, self.sig.owner).is_some())
            }));
        let lam_has_this = captures_star_this || captures_this_ptr;
        let lam_this_is_mut = if captures_star_this {
            is_mutable_lambda
        } else {
            lam_has_this && self.sig.this_is_mut
        };
        let const_view_result = lam_has_this
            && !lam_this_is_mut
            && ret_info.category == TypeCategory::MutRef
            && analyzer::returns_reach_this(lambda, Some(lam_body));
        if const_view_result {
            ret_info.category = if ret_info.pointee_ty.is_empty() {
                TypeCategory::Ptr
            } else {
                TypeCategory::ConstRef
            };
            ret_info.is_cpp_const_ref = true;
        }
        let has_local_record_slots = lam_body.walk().into_iter().any(|n| {
            matches!(n.kind(), K::CXX_FOR_RANGE_STMT | K::UNEXPOSED_DECL)
                || (n.kind() == K::VAR_DECL
                    && n.storage_class() != StorageClass::STATIC
                    && classify_type(n.ty()).is_ok_and(|ti| ti.category == TypeCategory::Record))
        });
        let locks_required = if lam_has_this && self.lambda_runs_synchronously_on_caller(lambda) {
            let mut held = Vec::new();
            for (l, _) in &self.lock_guards {
                if !held.contains(l) && self.active_lock_guard(l).is_some() {
                    held.push(l.clone());
                }
            }
            held
        } else {
            Vec::new()
        };

        let lam_idx = self.lambda_counter;
        let lam_sym = format!("{}_lambda_{lam_idx}", self.sig.rust_symbol);
        let lam_sig = OxidizedFuncSig {
            cursor: lambda,
            owner: if lam_has_this { self.sig.owner } else { None },
            qname: format!("{}::(lambda@{})", self.sig.qname, lambda.location().line),
            rust_symbol: lam_sym,
            ret_info,
            has_this: lam_has_this,
            this_is_mut: lam_this_is_mut,
            const_view_result,
            this_nominal: if lam_has_this {
                self.sig.this_nominal.clone()
            } else {
                String::new()
            },
            this_base_nominals: if lam_has_this {
                self.sig.this_base_nominals.clone()
            } else {
                BTreeSet::new()
            },
            param_infos,
            mutated_fields: if lam_has_this {
                self.sig.mutated_fields.clone()
            } else {
                HashSet::new()
            },
            reassigned_fields: if lam_has_this {
                self.sig.reassigned_fields.clone()
            } else {
                HashSet::new()
            },
            unverified_rawptr_fields: if lam_has_this {
                self.sig.unverified_rawptr_fields.clone()
            } else {
                HashSet::new()
            },
            rawptr_field_basis: if lam_has_this {
                self.sig.rawptr_field_basis.clone()
            } else {
                HashMap::new()
            },
            has_local_record_slots,
            locks_required,
        };
        self.translated_lambdas.insert(lambda.key());
        let mut child = FunctionTranslator::new(
            self.tu,
            self.abs_path,
            &lam_sig,
            self.sig_by_usr,
            self.fx,
            self.module_name,
            0,
            self.contracts,
            self.tu_static_access,
            self.bounded_bind_calls,
        );
        child.local_static_info = self.local_static_info.clone();
        child.is_companion = true;
        child.mod_prefix = format!("{}_lam{lam_idx}", self.mod_prefix);
        let child_out = match child.translate() {
            Ok(v) => v,
            Err(e) => {
                self.translated_lambdas.remove(&lambda.key());
                return Err(e);
            }
        };
        self.lambda_counter += 1;
        self.companion_rust_fns.extend(child_out.rust_fns);
        self.extern_decls.extend(child_out.extern_decls);
        self.safe_wrappers.extend(child_out.safe_wrappers);
        self.nominal_types.extend(child_out.nominal_types);
        for (nom, m) in child_out.nominal_markers {
            self.nominal_markers.entry(nom).or_default().join(m);
        }
        self.upcasts.extend(child_out.upcasts);
        Ok(())
    }

    /// The entries of a lambda introducer, in source order: `this` /
    /// `*this`, a named capture (with its `&`), or a default capture.
    pub(super) fn lambda_capture_tuple(&mut self, lambda: Cursor<'tu>) -> String {
        let mut named_children: Vec<Cursor<'tu>> = lambda
            .children()
            .into_iter()
            .filter(|c| matches!(c.kind(), K::VARIABLE_REF | K::VAR_DECL))
            .collect();
        let entries = analyzer::lambda_introducer(lambda).unwrap_or_default();
        let named_entries = entries
            .iter()
            .filter(|e| matches!(e, IntroducerEntry::Named { .. }))
            .count();
        let consistent = named_entries == named_children.len();
        if !consistent {
            named_children.clear();
        }
        // One source per explicit entry, in introducer order.
        let mut sources: Vec<CaptureSource<'tu>> = Vec::new();
        let mut next_child = 0usize;
        for e in &entries {
            match e {
                IntroducerEntry::Default => {}
                IntroducerEntry::This => sources.push(CaptureSource::This),
                IntroducerEntry::Named { by_ref, name, .. } => {
                    let child = consistent.then(|| named_children[next_child]);
                    next_child += 1;
                    let Some(c) = child else {
                        sources.push(CaptureSource::Unknown);
                        continue;
                    };
                    let (decl, declared_ty, this_rooted, init_decl) = match c.kind() {
                        K::VARIABLE_REF => (c.referenced(), c.ty(), false, c.referenced()),
                        _ => {
                            let init = c
                                .children()
                                .into_iter()
                                .filter(|n| n.kind() != K::TYPE_REF)
                                .last();
                            let src = init
                                .map(Self::peel_capture_expr)
                                .filter(|e| e.kind() == K::DECL_REF_EXPR)
                                .and_then(|e| e.referenced());
                            let rooted = init.is_some_and(|i| self.expr_is_this_rooted(i));
                            (Some(c), c.ty(), rooted, src)
                        }
                    };
                    let name_matches = decl.is_some_and(|d| d.spelling() == *name);
                    sources.push(if name_matches {
                        CaptureSource::Var {
                            declared_ty,
                            by_ref: *by_ref,
                            callback_param: !*by_ref && self.is_callback_param(init_decl),
                            this_rooted,
                        }
                    } else {
                        CaptureSource::Unknown
                    });
                }
            }
        }
        let owner_usr = self.sig.owner.map(|o| o.usr());
        let fields = lambda.ty().fields();
        if fields.len() < sources.len() {
            sources.clear();
        }
        let mut caps = Vec::new();
        for (i, field) in fields.into_iter().enumerate() {
            let ft = field.ty();
            let by_ref = matches!(
                ft.canonical().kind(),
                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
            );
            let field_is_owner_ptr = ft.canonical().kind() == TK::POINTER
                && ft.canonical().pointee().declaration().map(|d| d.usr()) == owner_usr;
            let (callback_param, this_rooted) = match sources.get(i) {
                Some(CaptureSource::This) if field_is_owner_ptr && !by_ref => (false, true),
                Some(CaptureSource::Var { declared_ty, by_ref: src_by_ref, callback_param, this_rooted })
                    if *src_by_ref == by_ref
                        && nominal_type_name(analyzer::strip_ref(*declared_ty))
                            == nominal_type_name(analyzer::strip_ref(ft)) =>
                {
                    (*callback_param, *this_rooted)
                }
                // No source, or a source the member's type contradicts:
                // only the implicit `this` member is known to be
                // object-rooted.
                _ => (false, !by_ref && field_is_owner_ptr),
            };
            caps.push(self.capture_type_for_type(
                ft,
                by_ref,
                callback_param,
                this_rooted,
                false,
                ShadowScope::FrameBorrow,
            ));
        }
        if caps.is_empty() {
            "()".to_string()
        } else {
            format!("({},)", caps.join(", "))
        }
    }

    /// The shadow type of the value a callable returns, for a task whose
    /// result crosses back to the origin sequence
    /// (`rust::result_to_origin`). `callable` is a bound callback (the
    /// signature is its first template argument) or a member function
    /// pointer (the pointee type). Plain data, a `rust::box` owner, a
    /// `rust::rc` handle or an owned record are typed as a by-value capture
    /// would be; a pointer, reference or view result, or a result type the
    /// callable's type does not expose, is `CppUnverifiedCapture`. A `void`
    /// result crosses nothing.
    pub(super) fn result_shadow_type(&mut self, callable: Cursor<'tu>) -> Option<String> {
        let ct = analyzer::strip_ref(callable.ty()).canonical();
        let sig = if ct.kind() == TK::MEMBERPOINTER {
            Some(ct.pointee())
        } else {
            ct.template_argument_type(0).filter(|_| ct.num_template_arguments() > 0)
        };
        let Some(ret) = sig.and_then(|s| s.result_type()) else {
            return Some("CppUnverifiedCapture<CppType_void>".to_string());
        };
        if ret.canonical().kind() == TK::VOID {
            return None;
        }
        let rt = analyzer::strip_ref(ret);
        let is_ref = matches!(ret.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE);
        let owning = analyzer::type_has_attr(rt, "rust::box") || analyzer::type_has_attr(rt, "rust::rc");
        if is_ref
            || (analyzer::is_pointer_like(rt) && !owning)
            || analyzer::is_non_owning_type(rt)
            || analyzer::type_contains_fn_mut(rt)
        {
            let nom = self.note_marked_nominal(rt);
            return Some(format!("CppUnverifiedCapture<{nom}>"));
        }
        Some(self.capture_type_for_type(rt, false, false, false, false, ShadowScope::StaticType))
    }

    /// The Rust type standing for one capture of a bind call. `Send` holds
    /// for plain data, for a `CppRc` of a `Send + Sync` pointee, and for a
    /// frame borrow of a plain pointee, which then meets the hand-off's
    /// lifetime bound; everything that aliases the object, a
    /// sequence-affine handle, or a record without a contract is `!Send`.
    /// `retained_receiver` is the receiver slot of a `rust::rc_clone` bind
    /// (see `capture_type_for_type`).
    pub(super) fn capture_type_of(&mut self, arg: Cursor<'tu>, retained_receiver: bool) -> Result<String, String> {
        let e = Self::peel_capture_expr(arg);
        if e.kind() == K::CXX_THIS_EXPR {
            let owner_def = self.sig.owner.map(|o| o.definition().unwrap_or(o));
            let nom = self.sig.this_nominal.clone();
            self.nominal_types.insert(nom.clone());
            return Ok(if retained_receiver && analyzer::decl_has_attr(owner_def, "rust::rc") {
                match owner_def {
                    Some(o) => self.rc_shadow(o.ty()),
                    None => format!("CppRc<{nom}>"),
                }
            } else {
                format!("CppUnverifiedCapture<{nom}>")
            });
        }
        if analyzer::is_capturing_call(e) {
            return Ok(format!("CppBound<{}>", self.bind_capture_tuple(e)?));
        }
        if e.kind() == K::LAMBDA_EXPR {
            return Ok(format!("CppBound<{}>", self.lambda_capture_tuple(e)));
        }
        if let Some(shadow) = self.declared_return_shadow(e)? {
            return Ok(shadow);
        }
        if e.kind() == K::DECL_REF_EXPR {
            if let Some(var) = e.referenced().filter(|r| r.kind() == K::VAR_DECL) {
                if let Some(shadow) = self.local_callback_shadow(var)? {
                    return Ok(shadow);
                }
            }
        }
        let callback_param = (e.kind() == K::DECL_REF_EXPR) && self.is_callback_param(e.referenced());
        let this_rooted = self.expr_is_this_rooted(e);
        Ok(self.capture_type_for_type(
            e.ty(),
            false,
            callback_param,
            this_rooted,
            retained_receiver,
            ShadowScope::FrameBorrow,
        ))
    }

    /// The capture shadow of a call to a function that declares what the
    /// callback it returns provides (`rust::returns(<bounds>)`): a marker
    /// type with exactly those auto traits, `'static` always (the
    /// declaration requires it). `None` for any other expression.
    pub(super) fn declared_return_shadow(&mut self, e: Cursor<'tu>) -> Result<Option<String>, String> {
        if e.kind() != K::CALL_EXPR {
            return Ok(None);
        }
        let Some(callee) = e.referenced() else { return Ok(None) };
        let Some(b) = analyzer::returns_contract(callee).map_err(|e| format!("contract_error:{e}"))? else {
            return Ok(None);
        };
        analyzer::note_record(
            analyzer::ContractDep {
                callee_usr: callee.usr(),
                callee_qname: analyzer::qualified_name(callee),
                slot: analyzer::ContractSlot::Return,
                basis: "declaration",
                bounds: b.normalized(),
            }
            .record("capture"),
        );
        Ok(Some(
            match (b.send, b.sync) {
                (true, true) => "CppProvidedSendSync",
                (true, false) => "CppRelayedCallback",
                (false, true) => "CppProvidedSyncStatic",
                (false, false) => "CppProvidedStatic",
            }
            .to_string(),
        ))
    }

    /// The capture shadow of a by-value local callback variable of this
    /// function, when every value it ever holds is known: its initializer
    /// and every assignment to it, each a bind, a lambda, a relayed call, a
    /// callback parameter, another such local, or the callback type's own
    /// constructor (empty: holds nothing). The shadow of several sources is
    /// the tuple of all of them, so the local offers only what every path
    /// offers. `None` when a source is anything else, or when the local's
    /// address is taken or it is passed by mutable reference (a value the
    /// walk does not see could be stored in it); the capture then falls
    /// back to `CppUnverifiedCapture`. The hand-off side (where such a
    /// value may go) is followed separately by `callback_value_is_handed`.
    pub(super) fn local_callback_shadow(&mut self, var: Cursor<'tu>) -> Result<Option<String>, String> {
        let usr = var.usr();
        if let Some(s) = self.local_callback_shadows.get(&usr) {
            return Ok(s.clone());
        }
        let t = var.ty();
        if matches!(t.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE)
            || !analyzer::type_has_attr(analyzer::strip_ref(t), "rust::fn_mut")
            || !self.env.contains_key(&usr)
            || self.is_callback_param(Some(var))
        {
            return Ok(None);
        }
        if !self.local_callbacks_in_progress.insert(usr.clone()) {
            // A local that reaches itself through other locals: the sources
            // of the cycle are not all known yet, so no shadow is complete
            // for any of them; every local on the cycle resolves to unknown.
            analyzer::note_assumption(format!("unverified_local_callback:{}:cycle", var.spelling()));
            return Ok(None);
        }
        let shadow = self.local_callback_shadow_uncached(var);
        self.local_callbacks_in_progress.remove(&usr);
        let shadow = shadow?;
        self.local_callback_shadows.insert(usr, shadow.clone());
        Ok(shadow)
    }

    /// Records why a local callback has no provenance and returns `None`.
    pub(super) fn unknown_local_callback(var: Cursor<'tu>, why: &str) -> Result<Option<String>, String> {
        analyzer::note_assumption(format!("unverified_local_callback:{}:{why}", var.spelling()));
        Ok(None)
    }

    pub(super) fn local_callback_shadow_uncached(&mut self, var: Cursor<'tu>) -> Result<Option<String>, String> {
        let var_usr = var.usr();
        let mut sources: Vec<Option<Cursor<'tu>>> = Vec::new();
        // The initializer: the last expression child of the declaration.
        let init = var
            .children()
            .into_iter()
            .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF) && !c.kind().is_attribute())
            .last();
        sources.push(init);
        // Every use of the local: a write the walk cannot read as a source,
        // or a way for one to happen out of sight, leaves it unknown.
        for n in self.fn_cursor.walk() {
            if n.kind() != K::DECL_REF_EXPR || !n.referenced().is_some_and(|r| r.usr() == var_usr) {
                continue;
            }
            // Inside a lambda the local may be captured by reference and
            // written there.
            let mut anc = analyzer::parent_of(&self.parents, n);
            while let Some(a) = anc {
                if a.kind() == K::LAMBDA_EXPR {
                    return Self::unknown_local_callback(var, "used_in_lambda");
                }
                anc = analyzer::parent_of(&self.parents, a);
            }
            let Some(up) = analyzer::parent_of(&self.parents, n) else { continue };
            let mut up = up;
            while analyzer::is_cast_kind(up.kind()) {
                let Some(p) = analyzer::parent_of(&self.parents, up) else { break };
                up = p;
            }
            match up.kind() {
                K::BINARY_OPERATOR if up.binary_operator_spelling() == "=" => {
                    let ch = up.children();
                    if ch.first().is_some_and(|l| analyzer::is_ancestor_of(&self.parents, *l, n)) {
                        sources.push(ch.get(1).copied());
                    }
                }
                K::UNARY_OPERATOR if up.unary_operator_spelling() == "&" => {
                    return Self::unknown_local_callback(var, "address_taken");
                }
                K::VAR_DECL => {
                    // `OnceClosure& alias = cb;`: writes through the alias
                    // are not seen here.
                    if matches!(up.ty().canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
                        return Self::unknown_local_callback(var, "aliased");
                    }
                }
                K::CALL_EXPR => {
                    let Some(callee) = up.referenced() else {
                        return Self::unknown_local_callback(var, "unresolved_call");
                    };
                    // `std::move(cb)` takes the local by reference and gives
                    // it back as an rvalue; the consumer is the next call up.
                    if analyzer::is_std_forwarding_fn(callee) {
                        continue;
                    }
                    let args = analyzer::call_args(up);
                    let parts = analyzer::call_parts(up);
                    let is_receiver = parts.receiver.is_some_and(|r| analyzer::is_ancestor_of(&self.parents, r, n));
                    if callee.spelling() == "operator=" {
                        if is_receiver {
                            sources.push(args.last().copied());
                        }
                        continue;
                    }
                    if is_receiver {
                        // A method of the callback type on the local: the
                        // consuming and observing ones leave the value as
                        // it was or empty; any other mutation is a write
                        // the walk does not read.
                        if callee.kind() == K::CXX_METHOD
                            && !callee.is_const_method()
                            && !matches!(
                                callee.spelling().as_str(),
                                "Run"
                                    | "operator()"
                                    | "Then"
                                    | "Reset"
                                    | "operator bool"
                                    | "is_null"
                                    | "IsCancelled"
                                    | "MaybeValid"
                            )
                        {
                            return Self::unknown_local_callback(var, &format!("mutated_by_{}", callee.spelling()));
                        }
                        continue;
                    }
                    // Passed by mutable reference: the callee may store into it.
                    if let Some(i) = args.iter().position(|a| analyzer::is_ancestor_of(&self.parents, *a, n)) {
                        if let Some(&p) = callee.arguments().get(i) {
                            let pt = p.ty().canonical();
                            if pt.kind() == TK::LVALUEREFERENCE && !pt.pointee().is_const_qualified() {
                                return Self::unknown_local_callback(var, "passed_by_mutable_reference");
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut shadows = Vec::new();
        for src in sources {
            let Some(src) = src else {
                // Default-constructed: a null callback holds nothing.
                shadows.push("CppPlainData".to_string());
                continue;
            };
            match self.callback_source_shadow(src)? {
                Some(s) => shadows.push(s),
                None => return Self::unknown_local_callback(var, "unknown_source"),
            }
        }
        shadows.sort();
        shadows.dedup();
        Ok(Some(match shadows.as_slice() {
            [one] => one.clone(),
            many => format!("CppBound<({},)>", many.join(", ")),
        }))
    }

    /// The capture shadow of one value a local callback is given, or
    /// `None` for a value of unknown provenance. The callback type's own
    /// constructors are transparent (one argument: that value; none: a
    /// null callback, which holds nothing).
    pub(super) fn callback_source_shadow(&mut self, src: Cursor<'tu>) -> Result<Option<String>, String> {
        let e = Self::peel_capture_expr(src);
        if analyzer::is_capturing_call(e) || e.kind() == K::LAMBDA_EXPR {
            return Ok(Some(self.capture_type_of(e, false)?));
        }
        if let Some(shadow) = self.declared_return_shadow(e)? {
            return Ok(Some(shadow));
        }
        if e.kind() == K::DECL_REF_EXPR {
            if self.is_callback_param(e.referenced()) {
                return Ok(Some("CppPlainData".to_string()));
            }
            if let Some(var) = e.referenced().filter(|r| r.kind() == K::VAR_DECL) {
                return self.local_callback_shadow(var);
            }
            return Ok(None);
        }
        let ctor_of_callback = e.referenced().is_some_and(|c| {
            c.kind() == K::CONSTRUCTOR && analyzer::decl_has_attr(analyzer::owning_class(c), "rust::fn_mut")
        });
        if ctor_of_callback {
            let args = analyzer::call_args(e);
            return match args.as_slice() {
                [] => Ok(Some("CppPlainData".to_string())),
                [one] => self.callback_source_shadow(*one),
                _ => Ok(None),
            };
        }
        Ok(None)
    }

    /// The tuple of capture types of the bind or posting call `node`, in
    /// argument order; a bind's first argument is skipped when it is static
    /// code, and when that code is a member function the next argument is
    /// the receiver the bind retains.
    pub(super) fn bind_capture_tuple(&mut self, node: Cursor<'tu>) -> Result<String, String> {
        let mut caps = Vec::new();
        let is_bind = analyzer::is_bind_call(node);
        let args = analyzer::capture_args(node);
        let method_receiver = is_bind
            && args.first().is_some_and(|a| {
                let f = Self::peel_capture_expr(*a);
                Self::is_code_ref(f)
                    && f.walk().into_iter().any(|n| {
                        n.kind() == K::DECL_REF_EXPR
                            && n.referenced().is_some_and(|r| {
                                r.kind() == K::CXX_METHOD && !r.is_static_method()
                            })
                    })
            });
        for (i, arg) in args.into_iter().enumerate() {
            if is_bind && i == 0 && Self::is_code_ref(Self::peel_capture_expr(arg)) {
                continue;
            }
            caps.push(self.capture_type_of(arg, method_receiver && i == 1)?);
        }
        if caps.is_empty() {
            return Ok("()".to_string());
        }
        Ok(format!("({},)", caps.join(", ")))
    }

}
