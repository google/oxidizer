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

/// What a closure member was initialized from, once its introducer entry
/// has been paired with the lambda's capture children.
enum CaptureSource<'tu> {
    This,
    Var { declared_ty: Type<'tu>, by_ref: bool, callback_param: bool, this_rooted: bool },
    /// An entry whose child could not be identified: typed with no source.
    Unknown,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TypeCategory {
    Void,
    Bool,
    Int,
    Uint,
    Float,
    Enum,
    Ptr,
    ConstRef,
    MutRef,
    RvalueRef,
    Record,
    ScopedRecord,
}

#[derive(Clone, Debug)]
pub struct TypeInfo {
    pub category: TypeCategory,
    pub rust_scalar_ty: String,
    pub nominal_ty: String,
    pub pointee_ty: String,
    pub is_cpp_const_ref: bool,
    /// A pointer to a function: the pointee is static code, not a frame or
    /// heap object, so the pointer carries no borrow and lives for `'static`.
    pub points_to_code: bool,
    pub base_nominals: BTreeSet<String>,
    /// For a callback built by a bind call: the Rust tuple of its capture
    /// types, so the value is `CppBound<captures>` and `Send` exactly when
    /// every capture is.
    pub bound_captures: Option<String>,
    pub is_borrowed_view: bool,
}

impl TypeInfo {
    pub fn void() -> Self {
        Self {
            category: TypeCategory::Void,
            rust_scalar_ty: "()".to_string(),
            nominal_ty: String::new(),
            pointee_ty: String::new(),
            is_cpp_const_ref: false,
            points_to_code: false,
            base_nominals: BTreeSet::new(),
            bound_captures: None,
            is_borrowed_view: false,
        }
    }

    fn scalar(category: TypeCategory, rust_scalar_ty: &str) -> Self {
        Self {
            category,
            rust_scalar_ty: rust_scalar_ty.to_string(),
            nominal_ty: String::new(),
            pointee_ty: String::new(),
            is_cpp_const_ref: false,
            points_to_code: false,
            base_nominals: BTreeSet::new(),
            bound_captures: None,
            is_borrowed_view: false,
        }
    }

    pub fn rust_type_with_lt(&self, lt: &str) -> String {
        match self.category {
            TypeCategory::Void => "()".to_string(),
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float
            | TypeCategory::Enum => self.rust_scalar_ty.clone(),
            TypeCategory::Ptr if self.points_to_code => {
                format!("CppPtr<'static, {}>", self.nominal_ty)
            }
            TypeCategory::Ptr => format!("CppPtr<{lt}, {}>", self.nominal_ty),
            TypeCategory::ConstRef => format!("CppRef<{lt}, {}>", self.nominal_ty),
            TypeCategory::MutRef => format!("CppMut<{lt}, {}>", self.nominal_ty),
            TypeCategory::RvalueRef | TypeCategory::Record | TypeCategory::ScopedRecord
                if self.bound_captures.is_some() =>
            {
                format!("CppBound<{}>", self.bound_captures.as_deref().unwrap_or_default())
            }
            TypeCategory::RvalueRef | TypeCategory::Record => {
                format!("CppOwned<{}>", self.nominal_ty)
            }
            TypeCategory::ScopedRecord => format!("CppScopedRecord<{lt}, {}>", self.nominal_ty),
        }
    }
}

#[derive(Clone, Debug)]
struct LocalBinding {
    rust_name: String,
    type_info: TypeInfo,
    is_this: bool,
    usr: String,
}

#[derive(Clone)]
struct OxidizedFuncSig<'tu> {
    cursor: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    qname: String,
    rust_symbol: String,
    ret_info: TypeInfo,
    has_this: bool,
    this_is_mut: bool,
    /// A const method's non-const pointer or reference result, typed as
    /// the shared view it is in the shadow (`CppPtr` / `CppRef`): the
    /// method promises exclusive access to nothing it reached through a
    /// const `this`, and a caller that mutates through the result is the
    /// one asked (`mutation_through_const_view`).
    const_view_result: bool,
    this_nominal: String,
    this_base_nominals: BTreeSet<String>,
    param_infos: Vec<(Cursor<'tu>, TypeInfo)>,
    mutated_fields: HashSet<String>,
    reassigned_fields: HashSet<String>,
    unverified_rawptr_fields: HashSet<String>,
    rawptr_field_basis: HashMap<String, &'static str>,
    has_local_record_slots: bool,
    /// Locks the caller holds for the call (`EXCLUSIVE_LOCKS_REQUIRED`):
    /// each is an entry parameter `__oxid_held_<lock>` standing for the
    /// held section, and a direct call passes the caller's guard.
    locks_required: Vec<String>,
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

struct ThunkParam {
    extern_rust_ty: String,
    wrapper_rust_ty: String,
    wrapper_to_raw: String,
    caller_rust_expr: String,
}

fn math_builtin_method(name: &str) -> Option<&'static str> {
    match name {
        "round" => Some("round"),
        "floor" => Some("floor"),
        "ceil" => Some("ceil"),
        "trunc" => Some("trunc"),
        "abs" | "fabs" => Some("abs"),
        _ => None,
    }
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

fn collect_base_nominals(t: Type<'_>) -> BTreeSet<String> {
    let mut bases = BTreeSet::new();
    let mut visited = HashSet::new();
    let mut stack = vec![t.canonical()];
    while let Some(cur_ty) = stack.pop() {
        let Some(decl) = cur_ty.declaration() else {
            continue;
        };
        let def = decl.definition().unwrap_or(decl);
        let u = def.usr();
        if !u.is_empty() && !visited.insert(u) {
            continue;
        }
        let base_tys = cur_ty.base_classes().into_iter().map(|b| b.ty()).chain(
            def.children()
                .into_iter()
                .filter(|ch| ch.kind() == K::CXX_BASE_SPECIFIER)
                .map(|ch| ch.ty()),
        );
        for b_raw in base_tys {
            let b_ty = b_raw.canonical();
            if b_ty.kind() != TK::INVALID {
                bases.insert(nominal_type_name(b_ty));
                stack.push(b_ty);
            }
        }
    }
    bases
}

fn classify_type(t: Type<'_>) -> Result<TypeInfo, String> {
    if t.kind() == TK::INVALID {
        return Err("Invalid Clang type".to_string());
    }
    let canon = t.canonical();
    let k = canon.kind();
    if k == TK::VOID {
        return Ok(TypeInfo::void());
    }
    if k == TK::BOOL {
        return Ok(TypeInfo::scalar(TypeCategory::Bool, "bool"));
    }
    if matches!(
        k,
        TK::CHAR_S | TK::SCHAR | TK::WCHAR | TK::SHORT | TK::INT | TK::LONG | TK::LONGLONG | TK::INT128
    ) {
        let r_ty = match canon.size_of() {
            1 => "i8",
            2 => "i16",
            4 => "i32",
            8 => "i64",
            16 => "i128",
            sz => return Err(format!("Unsupported signed int size: {sz}")),
        };
        return Ok(TypeInfo::scalar(TypeCategory::Int, r_ty));
    }
    if matches!(
        k,
        TK::UCHAR
            | TK::CHAR_U
            | TK::CHAR16
            | TK::CHAR32
            | TK::USHORT
            | TK::UINT
            | TK::ULONG
            | TK::ULONGLONG
            | TK::UINT128
    ) {
        let r_ty = match canon.size_of() {
            1 => "u8",
            2 => "u16",
            4 => "u32",
            8 => "u64",
            16 => "u128",
            sz => return Err(format!("Unsupported unsigned int size: {sz}")),
        };
        return Ok(TypeInfo::scalar(TypeCategory::Uint, r_ty));
    }
    if k == TK::FLOAT {
        return Ok(TypeInfo::scalar(TypeCategory::Float, "f32"));
    }
    if matches!(k, TK::DOUBLE | TK::LONGDOUBLE) {
        return Ok(TypeInfo::scalar(TypeCategory::Float, "f64"));
    }
    if k == TK::ENUM {
        return Ok(TypeInfo::scalar(TypeCategory::Enum, "i32"));
    }
    if matches!(k, TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO) {
        return Ok(TypeInfo {
            category: TypeCategory::Ptr,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: format!("CppType_fn_{}", sanitize_ident(&canon.spelling())),
            pointee_ty: String::new(),
            is_cpp_const_ref: true,
            points_to_code: true,
            base_nominals: BTreeSet::new(),
            bound_captures: None,
            is_borrowed_view: false,
        });
    }
    if k == TK::MEMBERPOINTER {
        let mut ti = TypeInfo::scalar(TypeCategory::Uint, "usize");
        ti.points_to_code = true;
        return Ok(ti);
    }
    if matches!(k, TK::POINTER | TK::NULLPTR) {
        let pointee_kind = if k == TK::NULLPTR { TK::NULLPTR } else { canon.pointee().canonical().kind() };
        if matches!(pointee_kind, TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO) {
            return Ok(TypeInfo {
                category: TypeCategory::Ptr,
                rust_scalar_ty: "usize".to_string(),
                nominal_ty: format!("CppType_fn_{}", sanitize_ident(&canon.pointee().spelling())),
                pointee_ty: String::new(),
                is_cpp_const_ref: true,
                points_to_code: true,
                base_nominals: BTreeSet::new(),
                bound_captures: None,
                is_borrowed_view: false,
            });
        }
        let (nom, bases) = if k == TK::NULLPTR {
            ("CppType_void".to_string(), BTreeSet::new())
        } else {
            let pt = canon.pointee();
            (nominal_type_name(pt), collect_base_nominals(pt))
        };
        // Direct const-vs-mut mapping: `const T*` and `nullptr_t` map to
        // `TypeCategory::Ptr` (`CppPtr`), while non-const `T*` (including
        // non-const `void*`) maps to `TypeCategory::MutRef` (`CppMut`).
        let is_const_or_null = k == TK::NULLPTR || canon.pointee().is_const_qualified();
        let cat = if is_const_or_null {
            TypeCategory::Ptr
        } else {
            TypeCategory::MutRef
        };
        return Ok(TypeInfo {
            category: cat,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: nom,
            pointee_ty: String::new(),
            is_cpp_const_ref: is_const_or_null,
            points_to_code: false,
            base_nominals: bases,
            bound_captures: None,
            is_borrowed_view: false,
        });
    }
    if k == TK::LVALUEREFERENCE {
        let pt = canon.pointee();
        let nom = nominal_type_name(pt);
        let bases = collect_base_nominals(pt);
        let is_const = pt.is_const_qualified();
        let cat = if is_const {
            TypeCategory::ConstRef
        } else {
            TypeCategory::MutRef
        };
        return Ok(TypeInfo {
            category: cat,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: nom.clone(),
            pointee_ty: nom,
            is_cpp_const_ref: is_const,
            points_to_code: false,
            base_nominals: bases,
            bound_captures: None,
            is_borrowed_view: false,
        });
    }
    if k == TK::RVALUEREFERENCE {
        let pt = canon.pointee();
        let nom = nominal_type_name(pt);
        let bases = collect_base_nominals(pt);
        return Ok(TypeInfo {
            category: TypeCategory::RvalueRef,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: nom.clone(),
            pointee_ty: nom,
            is_cpp_const_ref: false,
            points_to_code: false,
            base_nominals: bases,
            bound_captures: None,
            is_borrowed_view: false,
        });
    }
    if matches!(
        k,
        TK::RECORD
            | TK::ATOMIC
            | TK::CONSTANTARRAY
            | TK::INCOMPLETEARRAY
            | TK::VARIABLEARRAY
            | TK::VECTOR
    ) {
        let nom = nominal_type_name(canon);
        let bases = collect_base_nominals(canon);
        let is_borrowed_view = (k == TK::RECORD
            && !analyzer::type_has_attr(t, "rust::weak")
            && !analyzer::is_guard_type(t)
            && analyzer::is_non_owning_type(t))
            || (k == TK::ATOMIC && analyzer::is_non_owning_type(canon.atomic_value_type()));
        return Ok(TypeInfo {
            category: TypeCategory::Record,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: nom,
            pointee_ty: String::new(),
            is_cpp_const_ref: false,
            points_to_code: false,
            base_nominals: bases,
            bound_captures: None,
            is_borrowed_view,
        });
    }
    Err(format!("Unsupported type kind: {:?} ({})", k, t.spelling()))
}

fn classify_param_type(t: Type<'_>) -> Result<TypeInfo, String> {
    let canon = t.canonical();
    if matches!(
        canon.kind(),
        TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY
    ) {
        let elem = canon.array_element_type();
        let nom = nominal_type_name(elem);
        let bases = collect_base_nominals(elem);
        let is_const = elem.is_const_qualified()
            || canon.is_const_qualified()
            || t.is_const_qualified();
        let cat = if is_const {
            TypeCategory::Ptr
        } else {
            TypeCategory::MutRef
        };
        return Ok(TypeInfo {
            category: cat,
            rust_scalar_ty: "usize".to_string(),
            nominal_ty: nom,
            pointee_ty: String::new(),
            is_cpp_const_ref: is_const,
            points_to_code: false,
            base_nominals: bases,
            bound_captures: None,
            is_borrowed_view: false,
        });
    }
    classify_type(t)
}

/// A bound value whose captures borrow the frame names `'a_ret` in its
/// `CppBound<(...)>`; a thunk that takes such a value must declare it. The
/// lifetime stays free in a storing thunk: the `'static` requirement of a
/// stored bind was imposed at the bind itself.
fn push_bound_capture_lt(lts: &mut Vec<String>, params: &[ThunkParam]) {
    if params.iter().any(|p| p.wrapper_rust_ty.contains("'a_ret"))
        && !lts.iter().any(|x| x == "'a_ret")
    {
        lts.push("'a_ret".to_string());
    }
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
    extern_decls: Vec<String>,
    safe_wrappers: Vec<String>,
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
    in_local_ref_init: bool,
    in_interior_ref_init: bool,
    /// The local being initialized is a `rust::guard` record: the thunk's
    /// `this` is exclusive when the initializer mutates a field
    /// (`BorrowMut()`), and the guard's borrow of `this` does not make
    /// later external calls take `this` exclusively, since the cell it
    /// guards cannot be reset under it (`analyzer::is_once_box_type`).
    in_guard_local_init: bool,
    /// Translating the initializer of a local whose type is a
    /// `rust::lock_guard`.
    in_lock_guard_init: bool,
    /// The expression being lifted reads through a `rust::guard` temporary
    /// (`box_.BorrowMut().get()`, `box_->Read()`): a pointer, reference or
    /// view it yields borrows that temporary, which dies with the full
    /// expression.
    saw_guard_temporary: bool,
    /// The thunk being emitted is a lifted sub-expression of a larger
    /// one: its result lives no longer than that expression.
    in_lifted_sub: bool,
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
    /// While a `rust::lock_release` local is being initialized: the guard
    /// local whose critical section it suspends, borrowed exclusively for
    /// the release local's scope.
    releasing_lock_guard: Option<String>,
    /// Lock-guard locals whose protection the expression being lifted
    /// relies on: a pointer, reference or view it yields borrows them, so
    /// it cannot outlive the critical section.
    lock_guards_for_result: Vec<String>,
    in_mut_ret_thunk: bool,
    in_return_expr: bool,
    return_flowing_usrs: HashSet<String>,
    has_aliased_local_ref: bool,
    aliased_ref_binding_usrs: BTreeSet<String>,
    borrowed_source_rust_names: HashSet<String>,
    /// Bind calls whose own thunk is being built; they are not lifted again
    /// inside themselves, while binds nested in them are.
    binds_in_progress: HashSet<CursorKey>,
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
    companion_rust_fns: Vec<String>,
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
            in_local_ref_init: false,
            in_guard_local_init: false,
            in_lock_guard_init: false,
            saw_guard_temporary: false,
            in_lifted_sub: false,
            lock_guards: Vec::new(),
            lock_untracked: HashSet::new(),
            releasing_lock_guard: None,
            lock_guards_for_result: Vec::new(),
            in_interior_ref_init: false,
            in_mut_ret_thunk: false,
            in_return_expr: false,
            return_flowing_usrs,
            has_aliased_local_ref: false,
            aliased_ref_binding_usrs: BTreeSet::new(),
            borrowed_source_rust_names: HashSet::new(),
            binds_in_progress: HashSet::new(),
            thunk_result_checks: Vec::new(),
            local_callback_shadows: HashMap::new(),
            local_callbacks_in_progress: HashSet::new(),
            is_companion: false,
            companion_rust_fns: Vec::new(),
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

    /// Types a binding whose address can be retained by `expr` as a
    /// `'static` borrow, so that rustc rejects it unless the source really
    /// lives that long.
    fn escaping_thunk_param(
        ti: &TypeInfo,
        b: &LocalBinding,
        idx: usize,
        r_arg: &str,
        is_mutated: bool,
    ) -> (String, String, String) {
        match ti.category {
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float
            | TypeCategory::Enum => {
                if is_mutated {
                    (format!("&'static mut {}", ti.rust_scalar_ty), format!("*p{idx}"), format!("&mut {r_arg}"))
                } else {
                    (format!("&'static {}", ti.rust_scalar_ty), format!("*p{idx}"), format!("&{r_arg}"))
                }
            }
            TypeCategory::Ptr => (
                format!("CppPtr<'static, {}>", ti.nominal_ty),
                format!("p{idx}.raw()"),
                r_arg.to_string(),
            ),
            TypeCategory::ConstRef => (
                format!("CppRef<'static, {}>", ti.nominal_ty),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_const()"),
            ),
            TypeCategory::MutRef => (
                format!("CppMut<'static, {}>", ti.nominal_ty),
                format!("p{idx}.raw()"),
                format!("{}.reborrow()", b.rust_name),
            ),
            TypeCategory::RvalueRef | TypeCategory::Record => (
                format!("CppRef<'static, {}>", ti.nominal_ty),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_ref()"),
            ),
            TypeCategory::ScopedRecord => (
                format!("CppMut<'static, {}>", ti.nominal_ty),
                format!("p{idx}.raw()"),
                format!("{r_arg}.as_mut()"),
            ),
            TypeCategory::Void => ("()".to_string(), "()".to_string(), r_arg.to_string()),
        }
    }

    /// `this` of a const method handed to a call that may reenter the
    /// object. `CppRef` cannot become `CppMut`, so the reentrancy is encoded
    /// as an exclusive reborrow of the binding: it conflicts with every
    /// borrow still derived from `__oxid_this` without asserting mutation.
    fn reentrant_const_this_param(idx: usize, this_nominal: &str) -> ThunkParam {
        ThunkParam {
            extern_rust_ty: "usize".to_string(),
            wrapper_rust_ty: format!("CppRef<'a{idx}, {this_nominal}>"),
            wrapper_to_raw: format!("p{idx}.raw()"),
            caller_rust_expr: "__oxid_this.borrow_exclusive()".to_string(),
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

    fn const_cast_strips_const(&self, node: Cursor<'tu>, sub: Cursor<'tu>) -> bool {
        let mut s = analyzer::strip_ref(sub.ty());
        let mut d = analyzer::strip_ref(node.ty());
        let casts_to_ref = self
            .tu
            .tokens(node.extent())
            .iter()
            .take_while(|t| t.spelling != ">")
            .any(|t| t.spelling == "&" || t.spelling == "&&");
        if (s.canonical().kind() != TK::POINTER || casts_to_ref)
            && s.is_const_qualified()
            && !d.is_const_qualified()
        {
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

    fn is_this_or_const_this_expr(&self, expr: Cursor<'tu>) -> bool {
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

    fn scott_meyers_inner_call(&self, node: Cursor<'tu>) -> Option<(Cursor<'tu>, Cursor<'tu>)> {
        if !self.sig.has_this || !self.sig.this_is_mut {
            return None;
        }
        let ch = expr_children(node);
        if ch.len() != 1 || !self.const_cast_strips_const(node, ch[0]) {
            return None;
        }
        let mut inner = analyzer::strip_implicit(ch[0]);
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

    fn const_cast_has_immutable_source(&self, sub: Cursor<'tu>) -> bool {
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

    fn check_scott_meyers_const_cast(&self, node: Cursor<'tu>) -> Result<Option<bool>, String> {
        let ch = expr_children(node);
        if ch.len() != 1 || !self.const_cast_strips_const(node, ch[0]) {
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
        if self.const_cast_has_immutable_source(ch[0]) {
            return Ok(Some(false));
        }
        Err("const_cast violates const immutability contract".to_string())
    }

    fn expr_projects_from_decl(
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

    fn fn_returns_projection_from_decl(fn_cursor: Cursor<'tu>, target_usr: &str) -> bool {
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

    fn expr_borrows_this_or_local(&self, expr: Cursor<'tu>) -> bool {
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

    fn wrap_with_same_type_aliases(
        &self,
        mutated_rust_name: &str,
        nominal_ty: &str,
        mut primary_expr: String,
    ) -> String {
        if self.in_return_expr || nominal_ty.is_empty() || nominal_ty == "CppType_void" {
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
            primary_expr = format!("alias_mut({primary_expr}, &mut __oxid_this)");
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
                    primary_expr = format!("alias_mut({primary_expr}, &mut {p_name})");
                }
            }
        }
        primary_expr
    }

    fn unique_local_name(&self, raw_spelling: &str, usr: &str) -> String {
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

    fn alloc_loop_label(&mut self) -> String {
        let id = self.next_loop_id;
        self.next_loop_id += 1;
        format!("__oxid_lp_{id}")
    }

    fn needs_loop_label(&self, stmt: Cursor<'tu>) -> bool {
        self.labeled_block_depth > 0
            || walk_stmt_without_expr_blocks(stmt)
                .into_iter()
                .any(|n| matches!(n.kind(), K::LABEL_STMT | K::GOTO_STMT))
    }

    fn emit_goto_jump(&self, lbl: &str, jump_offset: u32, pad: &str) -> Result<Vec<String>, String> {
        let Some(&(is_backward, lbl_offset)) = self.goto_targets.get(lbl) else {
            return Err(format!("Unsupported goto target {lbl}"));
        };
        if self.bwd_jump_flags.contains(lbl) {
            if jump_offset >= lbl_offset && is_backward {
                return Ok(vec![format!(
                    "{pad}{{ __oxid_jmp_{lbl} = true; continue '__oxid_bwd_{lbl}; }}"
                )]);
            }
            return Ok(vec![format!("{pad}break '__oxid_lbl_{lbl};")]);
        }
        let kw = if is_backward { "continue" } else { "break" };
        Ok(vec![format!("{pad}{kw} '__oxid_lbl_{lbl};")])
    }

    fn translate(
        mut self,
    ) -> Result<
        (
            String,
            Vec<String>,
            Vec<String>,
            String,
            BTreeSet<String>,
            BTreeMap<String, NominalMarker>,
            BTreeSet<(String, String)>,
        ),
        String,
    > {
        let body = get_body(self.fn_cursor).ok_or_else(|| "Missing function body".to_string())?;
        for n in walk_without_lambda_bodies(body) {
            if n.kind() != K::CALL_EXPR {
                continue;
            }
            if let Some(callee) = n.referenced() {
                analyzer::check_requires_placement(callee).map_err(|e| format!("contract_error:{e}"))?;
                // A `rust::returns` on a callee is checked for its placement
                // at every call, used or not.
                analyzer::without_notes(|| analyzer::returns_contract(callee)).map_err(|e| format!("contract_error:{e}"))?;
            }
            if let Some(lock) = analyzer::manual_lock_transition(n, self.sig.owner) {
                self.lock_untracked.insert(lock);
            } else if Self::is_guard_over_acquired_lock(n) {
                if let Some(lock) = self.lock_field_named_by(n) {
                    self.lock_untracked.insert(lock);
                }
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
        let mut rust_lines = Vec::new();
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
                rust_lines.push(format!(
                    "    {}{}",
                    crate::diag::CPP_LINE_MARKER,
                    ch.extent().start_line
                ));
                rust_lines.push(format!("    {r_expr};"));
            }
        }
        rust_lines.extend(self.translate_compound(body, 1)?);
        let mut rust_params = Vec::new();
        let mut ffi_extern_params = Vec::new();
        let mut ffi_call_args = Vec::new();
        if self.sig.has_this {
            let wrapper = if self.sig.this_is_mut { "CppMut" } else { "CppRef" };
            rust_params.push(format!(
                "mut __oxid_this: {wrapper}<'s, {}>",
                self.sig.this_nominal
            ));
            ffi_extern_params.push("__oxid_this: usize".to_string());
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
            rust_params.push(format!("mut {sp}: {}", p_ti.rust_type_with_lt("'s")));
            ffi_extern_params.push(format!("{sp}: {}", p_ti.rust_scalar_ty));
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
            rust_params.push(format!("mut {slot_name}: CppLocalSlot<'s, {slot_nom}>"));
            ffi_extern_params.push(format!("{slot_name}: usize"));
            ffi_call_args.push(format!("unsafe {{ CppLocalSlot::from_raw({slot_name}) }}"));
        }
        for lock in &self.sig.locks_required {
            rust_params.push(format!("mut __oxid_held_{lock}: CppScopedRecord<'s, CppLockHeld>"));
            ffi_extern_params.push(format!("__oxid_held_{lock}: usize"));
            ffi_call_args.push(format!("unsafe {{ CppScopedRecord::from_raw(__oxid_held_{lock}) }}"));
        }
        let (ret_annot, ffi_ret_annot, unwrap_ret) = match self.sig.ret_info.category {
            TypeCategory::Record => {
                let nom = &self.sig.ret_info.nominal_ty;
                rust_params.push(format!("__oxid_out: CppUninitSlot<'s, {nom}>"));
                ffi_extern_params.push("__oxid_out: usize".to_string());
                ffi_call_args
                    .push("unsafe { CppUninitSlot::from_raw(__oxid_out) }".to_string());
                (String::new(), String::new(), false)
            }
            TypeCategory::Void => (String::new(), String::new(), false),
            TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef => (
                format!(" -> {}", self.sig.ret_info.rust_type_with_lt("'s")),
                " -> usize".to_string(),
                true,
            ),
            _ => (
                format!(" -> {}", self.sig.ret_info.rust_scalar_ty),
                format!(" -> {}", self.sig.ret_info.rust_scalar_ty),
                false,
            ),
        };

        let vis = if self.is_companion { "" } else { "pub " };
        let fn_header = format!(
            "{vis}fn {}<'s>({}){ret_annot} {{",
            self.sig.rust_symbol,
            rust_params.join(", ")
        );
        let needs_tail_diverge = !matches!(
            self.sig.ret_info.category,
            TypeCategory::Void | TypeCategory::Record
        ) && !rust_lines.last().is_some_and(|l| {
            let trimmed = l.trim();
            trimmed.starts_with("return ") || trimmed == "unreachable!();"
        });
        let mut full_fn_lines = vec![fn_header];
        full_fn_lines.extend(rust_lines);
        if needs_tail_diverge {
            full_fn_lines.push("    unreachable!();".to_string());
        }
        full_fn_lines.push("}".to_string());
        let mut rust_fn_code = full_fn_lines.join("\n");
        if !self.companion_rust_fns.is_empty() {
            rust_fn_code.push_str("\n\n");
            rust_fn_code.push_str(&self.companion_rust_fns.join("\n\n"));
        }

        let ffi_export = if self.is_companion {
            String::new()
        } else {
            let call_expr = format!(
                "super::{}::{}({})",
                self.module_name,
                self.sig.rust_symbol,
                ffi_call_args.join(", ")
            );
            let ffi_body = if unwrap_ret { format!("{call_expr}.raw()") } else { call_expr };
            format!(
                "    #[unsafe(no_mangle)]\n    pub extern \"C\" fn {}({}){ffi_ret_annot} {{\n        {ffi_body}\n    }}",
                self.sig.rust_symbol,
                ffi_extern_params.join(", "),
            )
        };
        Ok((
            rust_fn_code,
            self.extern_decls,
            self.safe_wrappers,
            ffi_export,
            self.nominal_types,
            self.nominal_markers,
            self.upcasts,
        ))
    }

    fn goto_target_label(&self, stmt: Cursor<'tu>) -> Option<String> {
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

    fn has_unscoped_break_or_continue(stmt: Cursor<'_>) -> bool {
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

    fn has_unscoped_continue(stmt: Cursor<'_>) -> bool {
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

    fn is_single_pass_for_inc_goto(&self, inc: Cursor<'tu>, body: Cursor<'tu>) -> bool {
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

    fn translate_compound(
        &mut self,
        comp: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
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

        let pad = "    ".repeat(indent);
        let mut lines = Vec::new();
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let loop_stack_at_entry = self.loop_stack.len();
        let labeled_depth_at_entry = self.labeled_block_depth;
        let prev_goto_targets = self.goto_targets.clone();
        let prev_bwd_jump_flags = self.bwd_jump_flags.clone();
        let prev_hoisted_vars = self.hoisted_vars.clone();
        let children = comp.children();

        let extract_label_name = |c: Cursor<'tu>| -> String {
            let mut sp = sanitize_ident(&c.spelling());
            if sp.is_empty() {
                if let Some(t0) = self.tu.tokens(c.extent()).first() {
                    sp = sanitize_ident(&t0.spelling);
                }
            }
            sp
        };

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
                        && local_goto_targets.contains(&extract_label_name(n))
                }));

        let res: Result<(), String> = (|| {
            if !has_any_labels {
                for stmt in children {
                    let stmt_lines = self.translate_stmt(stmt, indent)?;
                    if !stmt_lines.is_empty() {
                        lines.push(format!(
                            "{pad}{}{}",
                            crate::diag::CPP_LINE_MARKER,
                            stmt.extent().start_line
                        ));
                    }
                    lines.extend(stmt_lines);
                }
                return Ok(());
            }

            let has_target_label_in = |s: Cursor<'tu>, targets: &HashSet<String>| -> bool {
                walk_stmt_without_expr_blocks(s).into_iter().any(|n| {
                    n.kind() == K::LABEL_STMT
                        && (targets.contains(&extract_label_name(n))
                            || s.kind() == K::LABEL_STMT)
                })
            };

            let direct_block_declares_local_var = |s: Cursor<'tu>| -> bool {
                let stmts = if s.kind() == K::COMPOUND_STMT {
                    s.children()
                } else {
                    vec![s]
                };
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
            };

            let push_stmt_children =
                |stmt: Cursor<'tu>, out: &mut Vec<(Vec<(String, u32)>, CompoundItem<'tu>)>| {
                    if stmt.kind() == K::COMPOUND_STMT {
                        for sub_c in stmt.children() {
                            out.push((Vec::new(), CompoundItem::Stmt(sub_c)));
                        }
                    } else {
                        out.push((Vec::new(), CompoundItem::Stmt(stmt)));
                    }
                };

            let mut items: Vec<(Vec<(String, u32)>, CompoundItem<'tu>)> = children
                .into_iter()
                .map(|c| (Vec::new(), CompoundItem::Stmt(c)))
                .collect();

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
                            let sp = extract_label_name(c);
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
                        && has_target_label_in(s, &local_goto_targets)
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
                            let then_has = has_target_label_in(ch[1], &local_goto_targets);
                            let else_has =
                                ch.len() == 3 && has_target_label_in(ch[2], &local_goto_targets);
                            if then_has && !else_has && !direct_block_declares_local_var(ch[1]) {
                                let endif_lbl = format!(
                                    "__oxid_endif_{}_{}",
                                    comp.location().line,
                                    synth_counter
                                );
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
                                let endif_lbl = format!(
                                    "__oxid_endif_{}_{}",
                                    comp.location().line,
                                    synth_counter
                                );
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
                                let else_lbl = format!(
                                    "__oxid_else_{}_{}",
                                    comp.location().line,
                                    synth_counter
                                );
                                synth_counter += 1;
                                let endif_lbl = format!(
                                    "__oxid_endif_{}_{}",
                                    comp.location().line,
                                    synth_counter
                                );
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
                                next_items.push((
                                    Vec::new(),
                                    CompoundItem::UncondJump(endif_lbl.clone()),
                                ));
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

            let mut label_pos: HashMap<String, (usize, u32)> = HashMap::new();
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
                            gotos_for_label
                                .entry(target_label.clone())
                                .or_default()
                                .push(idx);
                        }
                    }
                    CompoundItem::IfCondJump {
                        else_stmt,
                        target_label,
                        ..
                    } => {
                        if label_pos.contains_key(target_label) {
                            gotos_for_label
                                .entry(target_label.clone())
                                .or_default()
                                .push(idx);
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
            let mut mixed_labels: HashSet<String> = HashSet::new();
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
            let mut intervals: Vec<(String, bool, usize, usize, bool)> = Vec::new();
            for i in 0..fwd_labels.len() {
                let open_pos = (0..=i).map(|m| fwd_labels[m].1).min().unwrap();
                intervals.push((
                    fwd_labels[i].0.clone(),
                    false,
                    open_pos,
                    fwd_labels[i].2,
                    false,
                ));
            }
            for (lbl, start, end, is_mixed_outer) in bwd_labels {
                intervals.push((lbl, true, start, end, is_mixed_outer));
            }

            let widen_intervals = |ivs: &mut Vec<(String, bool, usize, usize, bool)>,
                                   mixed: &mut HashSet<String>| {
                loop {
                    let mut changed = false;
                    let mut newly_promoted = Vec::new();
                    for i in 0..ivs.len() {
                        let (lbl_i, is_bwd_i, mut s1, e1, is_mixed_i) = ivs[i].clone();
                        let mut min_s2 = s1;
                        for j in 0..ivs.len() {
                            if i == j {
                                continue;
                            }
                            let (_, _, s2, e2, _) = ivs[j];
                            if s2 < min_s2 && s1 < e2 && e2 <= e1 {
                                min_s2 = s2;
                            }
                        }
                        if min_s2 < s1 {
                            if is_bwd_i && !is_mixed_i {
                                mixed.insert(lbl_i.clone());
                                ivs[i].2 = min_s2;
                                ivs[i].4 = true;
                                newly_promoted.push((lbl_i, false, min_s2, s1, false));
                                changed = true;
                            } else {
                                s1 = min_s2;
                                ivs[i].2 = s1;
                                changed = true;
                                for k in 0..ivs.len() {
                                    if ivs[k].0 == lbl_i && ivs[k].2 > s1 {
                                        ivs[k].2 = s1;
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
            };
            widen_intervals(&mut intervals, &mut mixed_labels);

            let item_has_unscoped_bc = |item: &CompoundItem<'tu>| -> bool {
                match item {
                    CompoundItem::None | CompoundItem::UncondJump(_) => false,
                    CompoundItem::IfCondJump { else_stmt, .. } => {
                        else_stmt.is_some_and(Self::has_unscoped_break_or_continue)
                    }
                    CompoundItem::Stmt(s) => Self::has_unscoped_break_or_continue(*s),
                }
            };

            let outer_loop_is_labeled =
                self.loop_stack.last().is_some_and(|t| t.break_lbl.is_some());
            for i in 0..intervals.len() {
                let (ref lbl, is_bwd, s1, e1, _) = intervals[i];
                if is_bwd
                    && !outer_loop_is_labeled
                    && items[s1..e1].iter().any(|(_, it)| item_has_unscoped_bc(it))
                {
                    return Err(format!("Backward goto label {lbl} spans break or continue"));
                }
                for j in (i + 1)..intervals.len() {
                    let (_, _, s2, e2, _) = intervals[j];
                    let disjoint = e1 <= s2 || e2 <= s1;
                    let nested = (s1 <= s2 && e2 <= e1) || (s2 <= s1 && e1 <= e2);
                    if !disjoint && !nested {
                        return Err("Overlapping goto intervals".to_string());
                    }
                }
            }

            let mut vars_to_hoist: Vec<Cursor<'tu>> = Vec::new();
            let mut seen_hoist_usrs: HashSet<String> = HashSet::new();
            for &(ref lbl, _, s1, e1, _) in &intervals {
                let mut declared_in_span: Vec<Cursor<'tu>> = Vec::new();
                for (_, item) in &items[s1..e1] {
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
                    return Err(format!("Goto interval for {lbl} spans guard declaration"));
                }
                if !declared_in_span.is_empty() {
                    let decl_map: HashMap<String, Cursor<'tu>> =
                        declared_in_span.into_iter().map(|d| (d.usr(), d)).collect();
                    for (_, item) in &items[e1..] {
                        let walk_nodes = match item {
                            CompoundItem::None | CompoundItem::UncondJump(_) => Vec::new(),
                            CompoundItem::IfCondJump {
                                cond, else_stmt, ..
                            } => {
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
                    lines.push(format!("{pad}let mut _hoisted_dg_{v_name} = None;"));
                    lines.push(format!(
                        "{pad}let mut {v_name}: CppScopedRecord<'_, {}>;",
                        v_ti.nominal_ty
                    ));
                } else {
                    lines.push(format!(
                        "{pad}let mut {v_name}: {};",
                        v_ti.rust_type_with_lt("'_")
                    ));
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

            for lbl in &mixed_labels {
                lines.push(format!("{pad}let mut __oxid_jmp_{lbl}: bool = false;"));
                self.bwd_jump_flags.insert(lbl.clone());
            }

            for (lbl, is_bwd, _, _, _) in &intervals {
                let off = label_pos.get(lbl).map(|&(_, o)| o).unwrap_or(0);
                let prev_bwd = self.goto_targets.get(lbl).map(|&(b, _)| b).unwrap_or(false);
                self.goto_targets.insert(lbl.clone(), (prev_bwd || *is_bwd, off));
            }

            let mut active_stack: Vec<(String, bool, usize, bool)> = Vec::new();
            for idx in 0..=items.len() {
                while active_stack.last().is_some_and(|(_, _, e, _)| *e == idx) {
                    let (lbl, is_bwd, _, is_mixed_outer) = active_stack.pop().unwrap();
                    let close_indent = indent + active_stack.len();
                    let close_pad = "    ".repeat(close_indent);
                    if is_mixed_outer {
                        lines.push(format!("{close_pad}    break '__oxid_bwd_{lbl};"));
                        lines.push(format!("{close_pad}}}"));
                        self.goto_targets.remove(&lbl);
                        self.bwd_jump_flags.remove(&lbl);
                    } else if is_bwd {
                        lines.push(format!("{close_pad}    break '__oxid_lbl_{lbl};"));
                        lines.push(format!("{close_pad}}}"));
                        self.goto_targets.remove(&lbl);
                    } else {
                        lines.push(format!("{close_pad}}}"));
                        if !mixed_labels.contains(&lbl) {
                            self.goto_targets.remove(&lbl);
                        }
                    }
                }
                if idx == items.len() {
                    break;
                }
                let mut to_open: Vec<(String, bool, usize, bool)> = intervals
                    .iter()
                    .filter(|(_, _, s, _, _)| *s == idx)
                    .map(|(l, b, _, e, m)| (l.clone(), *b, *e, *m))
                    .collect();
                to_open.sort_by_key(|(l, b, e, m)| {
                    (std::cmp::Reverse(*e), std::cmp::Reverse(*m), *b, l.clone())
                });
                for (lbl, is_bwd, end, is_mixed_outer) in to_open {
                    let open_indent = indent + active_stack.len();
                    let open_pad = "    ".repeat(open_indent);
                    if is_mixed_outer {
                        lines.push(format!("{open_pad}'__oxid_bwd_{lbl}: loop {{"));
                    } else if is_bwd {
                        lines.push(format!("{open_pad}'__oxid_lbl_{lbl}: loop {{"));
                    } else {
                        lines.push(format!("{open_pad}'__oxid_lbl_{lbl}: {{"));
                        if mixed_labels.contains(&lbl) {
                            lines.push(format!(
                                "{open_pad}    if __oxid_jmp_{lbl} {{ __oxid_jmp_{lbl} = false; break '__oxid_lbl_{lbl}; }}"
                            ));
                        }
                    }
                    active_stack.push((lbl, is_bwd, end, is_mixed_outer));
                }
                self.labeled_block_depth = labeled_depth_at_entry + active_stack.len();
                let cur_indent = indent + active_stack.len();
                let cur_pad = "    ".repeat(cur_indent);
                match &items[idx].1 {
                    CompoundItem::None => {}
                    CompoundItem::UncondJump(target_label) => {
                        let jmp_lines = self.emit_goto_jump(target_label, 0, &cur_pad)?;
                        lines.extend(jmp_lines);
                    }
                    CompoundItem::IfCondJump {
                        cond,
                        negate,
                        else_stmt,
                        target_label,
                    } => {
                        let cond_rust = self.translate_bool_expr(*cond)?;
                        let test_expr = if *negate {
                            format!("!({cond_rust})")
                        } else {
                            cond_rust
                        };
                        lines.push(format!(
                            "{cur_pad}{}{}",
                            crate::diag::CPP_LINE_MARKER,
                            cond.extent().start_line
                        ));
                        lines.push(format!("{cur_pad}if {test_expr} {{"));
                        if let Some(el) = else_stmt {
                            let el_lines = self.translate_scoped_branch(*el, cur_indent + 1)?;
                            lines.extend(el_lines);
                        }
                        let jmp_lines = self.emit_goto_jump(
                            target_label,
                            cond.extent().start_offset,
                            &format!("{cur_pad}    "),
                        )?;
                        lines.extend(jmp_lines);
                        lines.push(format!("{cur_pad}}}"));
                    }
                    CompoundItem::Stmt(stmt) => {
                        let stmt_lines = self.translate_stmt(*stmt, cur_indent)?;
                        if !stmt_lines.is_empty() {
                            lines.push(format!(
                                "{cur_pad}{}{}",
                                crate::diag::CPP_LINE_MARKER,
                                stmt.extent().start_line
                            ));
                        }
                        lines.extend(stmt_lines);
                    }
                }
            }
            Ok(())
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
        Ok(lines)
    }

    fn translate_scoped_branch(
        &mut self,
        stmt: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        if stmt.kind() == K::COMPOUND_STMT {
            return self.translate_compound(stmt, indent);
        }
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let res = self.translate_stmt(stmt, indent);
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        res
    }

    fn find_header_init_semi(&self, stmt: Cursor<'tu>) -> Option<u32> {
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

    fn translate_stmt(&mut self, stmt: Cursor<'tu>, indent: usize) -> Result<Vec<String>, String> {
        let pad = "    ".repeat(indent);
        let k = stmt.kind();
        if k == K::COMPOUND_STMT {
            let outer: HashSet<String> = self.env.keys().cloned().collect();
            let mut out = vec![format!("{pad}{{")];
            out.extend(self.translate_compound(stmt, indent + 1)?);
            out.push(format!("{pad}}}"));
            self.env.retain(|u, _| outer.contains(u));
            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
            return Ok(out);
        }

        if k == K::NULL_STMT {
            return Ok(Vec::new());
        }

        if k == K::UNEXPOSED_STMT {
            let mut out = Vec::new();
            for c in stmt.children() {
                if !c.kind().is_attribute() {
                    out.extend(self.translate_stmt(c, indent)?);
                }
            }
            return Ok(out);
        }

        if k == K::BREAK_STMT {
            if let Some(target) = self.loop_stack.last() {
                if let Some(ref brk_lbl) = target.break_lbl {
                    if self.goto_targets.contains_key(brk_lbl) {
                        return self.emit_goto_jump(brk_lbl, stmt.extent().start_offset, &pad);
                    }
                    return Ok(vec![format!("{pad}break '{brk_lbl};")]);
                }
            }
            return Ok(vec![format!("{pad}break;")]);
        }

        if k == K::CONTINUE_STMT {
            if let Some(target) = self.loop_stack.last() {
                if let Some(ref cont_lbl) = target.continue_lbl {
                    if self.goto_targets.contains_key(cont_lbl) {
                        return self.emit_goto_jump(cont_lbl, stmt.extent().start_offset, &pad);
                    }
                    let kw = if target.continue_uses_break { "break" } else { "continue" };
                    return Ok(vec![format!("{pad}{kw} '{cont_lbl};")]);
                }
            }
            return Ok(vec![format!("{pad}continue;")]);
        }

        if k == K::GOTO_STMT {
            let Some(lbl) = self.goto_target_label(stmt) else {
                return Err(format!("Unresolved GOTO_STMT at line {}", stmt.location().line));
            };
            return self.emit_goto_jump(&lbl, stmt.extent().start_offset, &pad);
        }

        if matches!(k, K::LABEL_STMT | K::CASE_STMT | K::DEFAULT_STMT) {
            let Some(sub) = stmt.children().last().copied() else {
                return Ok(Vec::new());
            };
            return self.translate_stmt(sub, indent);
        }

        if k == K::VAR_DECL {
            return self.translate_var_decl(stmt, indent);
        }

        if k == K::RETURN_STMT {
            let ch = stmt.children();
            let Some(&expr) = ch.first() else {
                return Ok(vec![format!("{pad}return;")]);
            };
            if self.sig.ret_info.category == TypeCategory::Record {
                let call_rust = self.emit_record_out_thunk(expr, "__oxid_out")?;
                return Ok(vec![format!("{pad}{call_rust};"), format!("{pad}return;")]);
            }
            let e_clean = analyzer::strip_implicit(expr);
            let prev_ret = self.in_return_expr;
            if matches!(
                self.sig.ret_info.category,
                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
            ) && !crate::kernel::is_independent_ptr_load(expr)
            {
                self.in_return_expr = true;
            }
            let r_res: Result<String, String> = (|| {
                if matches!(
                    self.sig.ret_info.category,
                    TypeCategory::ConstRef | TypeCategory::MutRef
                ) {
                    if self.sig.ret_info.pointee_ty.is_empty() {
                        if matches!(
                            e_clean.kind(),
                            K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR
                        ) {
                            Ok(format!("CppMut::<{}>::null()", self.sig.ret_info.nominal_ty))
                        } else if e_clean.kind() == K::DECL_REF_EXPR
                            && e_clean
                                .referenced()
                                .and_then(|rc| self.env.get(&rc.usr()))
                                .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                        {
                            let r = self.translate_expr(expr)?;
                            if r.ends_with(".into_mut()") || r.ends_with(".reborrow()") {
                                Ok(r)
                            } else {
                                Ok(format!("{r}.into_mut()"))
                            }
                        } else if self.is_direct_oxidized_call(e_clean) {
                            let r = self.translate_expr(e_clean)?;
                            let tsig_opt = e_clean
                                .referenced()
                                .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                .cloned();
                            let target_is_mut = tsig_opt
                                .as_ref()
                                .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef);
                            let mut out = if target_is_mut {
                                r
                            } else {
                                format!("{r}.reborrow()")
                            };
                            if let Some(tsig) = tsig_opt {
                                let ret_nom = &self.sig.ret_info.nominal_ty;
                                if !ret_nom.is_empty()
                                    && tsig.ret_info.nominal_ty != *ret_nom
                                    && !out.ends_with(&format!(".upcast::<{ret_nom}>()"))
                                    && (tsig.ret_info.base_nominals.contains(ret_nom)
                                        || (self.sig.ret_info.pointee_ty.is_empty()
                                            && (ret_nom == "CppType_void"
                                                || (crate::kernel::is_c_mode()
                                                    && tsig.ret_info.nominal_ty == "CppType_void"))
                                            && (!tsig.ret_info.points_to_code
                                                || crate::kernel::is_c_mode())))
                                {
                                    self.upcasts.insert((
                                        tsig.ret_info.nominal_ty.clone(),
                                        ret_nom.clone(),
                                    ));
                                    out = format!("{out}.upcast::<{ret_nom}>()");
                                }
                            }
                            Ok(out)
                        } else {
                            self.emit_value_thunk(expr, &self.sig.ret_info)
                        }
                    } else {
                        self.emit_value_thunk(expr, &self.sig.ret_info)
                    }
                } else {
                    // A const method's `T*` result (`const_view_result`) is
                    // produced by a thunk typed as the view, which borrows
                    // `this` shared; the expression's own `T*` type would ask
                    // for an exclusive `this` the method does not have.
                    let view_thunk = self.sig.const_view_result
                        && !self.is_direct_oxidized_call(e_clean)
                        && !matches!(e_clean.kind(), K::DECL_REF_EXPR | K::CXX_NULL_PTR_LITERAL_EXPR)
                        && classify_type(expr.ty()).is_ok_and(|t| t.category == TypeCategory::MutRef);
                    let mut r = if view_thunk {
                        self.emit_value_thunk(expr, &self.sig.ret_info)?
                    } else if self.sig.ret_info.category == TypeCategory::Ptr
                        && e_clean.kind() == K::CXX_NULL_PTR_LITERAL_EXPR
                    {
                        format!("CppPtr::<{}>::null()", self.sig.ret_info.nominal_ty)
                    } else {
                        self.translate_expr(expr)?
                    };
                    if self.sig.ret_info.category == TypeCategory::Ptr {
                        if !r.contains(".into_ptr()") && !r.contains(".as_ptr()") {
                            if self.is_direct_oxidized_call(e_clean) {
                                if let Some(tsig) = e_clean
                                    .referenced()
                                    .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                    .cloned()
                                {
                                    if tsig.ret_info.category == TypeCategory::MutRef {
                                        r = format!("{r}.into_ptr()");
                                    }
                                    let ret_nom = &self.sig.ret_info.nominal_ty;
                                    if !ret_nom.is_empty()
                                        && tsig.ret_info.nominal_ty != *ret_nom
                                        && !r.ends_with(&format!(".upcast::<{ret_nom}>()"))
                                        && (tsig.ret_info.base_nominals.contains(ret_nom)
                                            || (self.sig.ret_info.pointee_ty.is_empty()
                                                && (ret_nom == "CppType_void"
                                                    || crate::kernel::is_c_mode())
                                                && (!tsig.ret_info.points_to_code
                                                    || crate::kernel::is_c_mode())))
                                    {
                                        self.upcasts.insert((
                                            tsig.ret_info.nominal_ty.clone(),
                                            ret_nom.clone(),
                                        ));
                                        r = format!("{r}.upcast::<{ret_nom}>()");
                                    }
                                }
                            } else if e_clean.kind() == K::DECL_REF_EXPR {
                                if e_clean
                                    .referenced()
                                    .and_then(|rc| self.env.get(&rc.usr()))
                                    .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                                {
                                    r = format!("{r}.into_ptr()");
                                }
                            }
                        }
                    }
                    if crate::kernel::is_c_mode() {
                        if let Ok(e_ti) = classify_type(expr.ty()) {
                            let ret_ti = &self.sig.ret_info;
                            if matches!(ret_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                                && ret_ti.pointee_ty.is_empty()
                                && matches!(e_ti.category, TypeCategory::Ptr | TypeCategory::MutRef)
                                && !ret_ti.nominal_ty.is_empty()
                                && !e_ti.nominal_ty.is_empty()
                                && e_ti.nominal_ty != ret_ti.nominal_ty
                                && !r.ends_with(&format!(".upcast::<{}>()", ret_ti.nominal_ty))
                            {
                                self.upcasts.insert((e_ti.nominal_ty, ret_ti.nominal_ty.clone()));
                                r = format!("{r}.upcast::<{}>()", ret_ti.nominal_ty);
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
                                r = format!("({r} as {})", ret_ti.rust_scalar_ty);
                            }
                        }
                    }
                    Ok(r)
                }
            })();
            self.in_return_expr = prev_ret;
            let r_expr = r_res?;
            return Ok(vec![format!("{pad}return {r_expr};")]);
        }

        if k == K::IF_STMT {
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
                let outer: HashSet<String> = self.env.keys().cloned().collect();
                let lock_guards_at_entry = self.lock_guards.len();
                let res: Result<Vec<String>, String> = (|| {
                    let mut out = vec![format!("{pad}{{")];
                    let rest = if has_init {
                        out.extend(self.translate_stmt(ch[0], indent + 1)?);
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
                        out.extend(self.translate_var_decl(rest[0], indent + 1)?);
                        let b = self
                            .env
                            .get(&rest[0].usr())
                            .cloned()
                            .ok_or_else(|| "Missing condition var in env".to_string())?;
                        let cond = self
                            .cond_var_bool_expr(rest[0], &b)
                            .or_else(|_| self.translate_bool_expr(rest[1]))?;
                        (cond, &rest[2..])
                    } else {
                        (self.translate_bool_expr(rest[0])?, &rest[1..])
                    };
                    let then_lines = self.translate_scoped_branch(branches[0], indent + 2)?;
                    let else_lines = if branches.len() >= 2 {
                        Some(self.translate_scoped_branch(branches[1], indent + 2)?)
                    } else {
                        None
                    };
                    out.push(format!("{pad}    if {cond_rust} {{"));
                    out.extend(then_lines);
                    if let Some(el) = else_lines {
                        out.push(format!("{pad}    }} else {{"));
                        out.extend(el);
                    }
                    out.push(format!("{pad}    }}"));
                    out.push(format!("{pad}}}"));
                    Ok(out)
                })();
                self.lock_guards.truncate(lock_guards_at_entry);
                self.env.retain(|u, _| outer.contains(u));
                self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                return res;
            }
            let cond_rust = self.translate_bool_expr(ch[0])?;
            let then_lines = self.translate_scoped_branch(ch[1], indent + 1)?;
            let mut out = vec![format!("{pad}if {cond_rust} {{")];
            out.extend(then_lines);
            if ch.len() >= 3 {
                let else_lines = self.translate_scoped_branch(ch[2], indent + 1)?;
                out.push(format!("{pad}}} else {{"));
                out.extend(else_lines);
            }
            out.push(format!("{pad}}}"));
            return Ok(out);
        }

        if k == K::WHILE_STMT {
            let ch = stmt.children();
            if ch.len() < 2 {
                return Err("Malformed WHILE_STMT".to_string());
            }
            let lp_lbl = self.needs_loop_label(stmt).then(|| self.alloc_loop_label());
            let lp_pfx = lp_lbl
                .as_ref()
                .map(|l| format!("'{l}: "))
                .unwrap_or_default();
            if ch[0].kind() == K::VAR_DECL {
                if ch.len() < 3 {
                    return Err("Malformed WHILE_STMT condition decl".to_string());
                }
                let outer: HashSet<String> = self.env.keys().cloned().collect();
                let lock_guards_at_entry = self.lock_guards.len();
                self.loop_stack.push(LoopTarget {
                    break_lbl: lp_lbl.clone(),
                    continue_lbl: lp_lbl,
                    continue_uses_break: false,
                });
                let res: Result<Vec<String>, String> = (|| {
                    let mut out = vec![format!("{pad}{lp_pfx}loop {{")];
                    out.extend(self.translate_var_decl(ch[0], indent + 1)?);
                    let b = self
                        .env
                        .get(&ch[0].usr())
                        .cloned()
                        .ok_or_else(|| "Missing condition var in env".to_string())?;
                    let cond_rust = self
                        .cond_var_bool_expr(ch[0], &b)
                        .or_else(|_| self.translate_bool_expr(ch[1]))?;
                    out.push(format!("{pad}    if !({cond_rust}) {{ break; }}"));
                    let body_lines = self.translate_scoped_branch(ch[2], indent + 1)?;
                    out.extend(body_lines);
                    out.push(format!("{pad}}}"));
                    Ok(out)
                })();
                self.loop_stack.pop();
                self.lock_guards.truncate(lock_guards_at_entry);
                self.env.retain(|u, _| outer.contains(u));
                self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                return res;
            }
            let cond_rust = self.translate_bool_expr(ch[0])?;
            self.loop_stack.push(LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: lp_lbl,
                continue_uses_break: false,
            });
            let body_res = self.translate_scoped_branch(ch[1], indent + 1);
            self.loop_stack.pop();
            let body_lines = body_res?;
            let mut out = vec![format!("{pad}{lp_pfx}while {cond_rust} {{")];
            out.extend(body_lines);
            out.push(format!("{pad}}}"));
            return Ok(out);
        }

        if k == K::DO_STMT {
            let ch = stmt.children();
            if ch.len() < 2 {
                return Err("Malformed DO_STMT".to_string());
            }
            let lp_lbl = self.needs_loop_label(stmt).then(|| self.alloc_loop_label());
            let lp_pfx = lp_lbl
                .as_ref()
                .map(|l| format!("'{l}: "))
                .unwrap_or_default();
            let wrap_body = Self::has_unscoped_continue(ch[0]);
            let body_lbl = wrap_body.then(|| self.alloc_loop_label());
            let body_indent = if wrap_body { indent + 2 } else { indent + 1 };
            self.loop_stack.push(LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: if wrap_body { body_lbl.clone() } else { lp_lbl },
                continue_uses_break: wrap_body,
            });
            let body_res = self.translate_scoped_branch(ch[0], body_indent);
            self.loop_stack.pop();
            let body_lines = body_res?;
            let cond_rust = self.translate_bool_expr(ch[1])?;
            let mut out = vec![format!("{pad}{lp_pfx}loop {{")];
            if let Some(ref bl) = body_lbl {
                out.push(format!("{pad}    '{bl}: {{"));
                out.extend(body_lines);
                out.push(format!("{pad}    }}"));
            } else {
                out.extend(body_lines);
            }
            out.push(format!("{pad}    if !({cond_rust}) {{ break; }}"));
            out.push(format!("{pad}}}"));
            return Ok(out);
        }

        if k == K::FOR_STMT {
            let ch = stmt.children();
            let Some((&body, parts)) = ch.split_last() else {
                return Err("Malformed FOR_STMT".to_string());
            };
            // libclang omits an absent init, condition or increment from
            // the children; when fewer than three parts are present, the two
            // `;` of the header say which is which.
            let (mut init, mut cond_decl, mut cond, mut inc) = (None, None, None, None);
            if parts.len() == 3 && !parts.iter().any(|p| p.kind() == K::VAR_DECL) {
                init = Some(parts[0]);
                cond = Some(parts[1]);
                inc = Some(parts[2]);
            } else {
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
            }
            // The init declaration's scope ends with the loop.
            let outer: HashSet<String> = self.env.keys().cloned().collect();
            let lock_guards_at_entry = self.lock_guards.len();
            let mut out = vec![format!("{pad}{{")];
            if let Some(init) = init {
                match self.translate_stmt(init, indent + 1) {
                    Ok(ls) => out.extend(ls),
                    Err(e) => {
                        self.lock_guards.truncate(lock_guards_at_entry);
                        self.env.retain(|u, _| outer.contains(u));
                        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                        return Err(e);
                    }
                }
            }
            let single_pass_inc = inc.is_some_and(|i| self.is_single_pass_for_inc_goto(i, body));
            let lp_lbl = (single_pass_inc || self.needs_loop_label(stmt))
                .then(|| self.alloc_loop_label());
            let lp_pfx = lp_lbl
                .as_ref()
                .map(|l| format!("'{l}: "))
                .unwrap_or_default();
            let mut cond_decl_lines = Vec::new();
            if let Some(cd) = cond_decl {
                let cd_res = (|| -> Result<(), String> {
                    cond_decl_lines.extend(self.translate_var_decl(cd, indent + 2)?);
                    let b = self
                        .env
                        .get(&cd.usr())
                        .cloned()
                        .ok_or_else(|| "Missing for-condition var in env".to_string())?;
                    let cond_rust = self
                        .cond_var_bool_expr(cd, &b)
                        .or_else(|_| cond.map_or(Err("no cond".to_string()), |c| self.translate_bool_expr(c)))?;
                    cond_decl_lines.push(format!("{pad}        if !({cond_rust}) {{ break; }}"));
                    Ok(())
                })();
                if let Err(e) = cd_res {
                    self.lock_guards.truncate(lock_guards_at_entry);
                    self.env.retain(|u, _| outer.contains(u));
                    self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                    return Err(e);
                }
            }
            // `loop` rather than `while true`: rustc knows the former
            // never completes, so a body that only returns typechecks.
            let head = if cond_decl.is_some() {
                format!("{lp_pfx}loop")
            } else {
                match cond {
                    Some(c) => match self.translate_bool_expr(c) {
                        Ok(ce) => format!("{lp_pfx}while {ce}"),
                        Err(e) => {
                            self.lock_guards.truncate(lock_guards_at_entry);
                            self.env.retain(|u, _| outer.contains(u));
                            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                            return Err(e);
                        }
                    },
                    None => format!("{lp_pfx}loop"),
                }
            };
            let wrap_body = !single_pass_inc && inc.is_some() && Self::has_unscoped_continue(body);
            let body_lbl = wrap_body.then(|| self.alloc_loop_label());
            let body_indent = if wrap_body { indent + 3 } else { indent + 2 };
            self.loop_stack.push(LoopTarget {
                break_lbl: lp_lbl.clone(),
                continue_lbl: if wrap_body { body_lbl.clone() } else { lp_lbl.clone() },
                continue_uses_break: wrap_body,
            });
            let body_res = if body.kind() == K::COMPOUND_STMT {
                self.translate_compound(body, body_indent)
            } else {
                self.translate_stmt(body, body_indent)
            };
            self.loop_stack.pop();
            let body_lines = match body_res {
                Ok(lines) => lines,
                Err(e) => {
                    self.lock_guards.truncate(lock_guards_at_entry);
                    self.env.retain(|u, _| outer.contains(u));
                    self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                    return Err(e);
                }
            };
            let inc_lines = if single_pass_inc {
                let lbl = lp_lbl.as_deref().unwrap_or("");
                vec![format!("{pad}        break '{lbl};")]
            } else {
                match inc {
                    Some(i) => match self.translate_stmt(i, indent + 2) {
                        Ok(ls) => ls,
                        Err(e) => {
                            self.lock_guards.truncate(lock_guards_at_entry);
                            self.env.retain(|u, _| outer.contains(u));
                            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
                            return Err(e);
                        }
                    },
                    None => Vec::new(),
                }
            };
            out.push(format!("{pad}    {head} {{"));
            out.extend(cond_decl_lines);
            if let Some(ref bl) = body_lbl {
                out.push(format!("{pad}        '{bl}: {{"));
                out.extend(body_lines);
                out.push(format!("{pad}        }}"));
            } else {
                out.extend(body_lines);
            }
            out.extend(inc_lines);
            out.push(format!("{pad}    }}"));
            out.push(format!("{pad}}}"));
            self.lock_guards.truncate(lock_guards_at_entry);
            self.env.retain(|u, _| outer.contains(u));
            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
            return Ok(out);
        }

        if k == K::CXX_FOR_RANGE_STMT {
            return self.translate_for_range_stmt(stmt, indent);
        }

        if k == K::DECL_STMT {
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
                        out.extend(self.translate_decomposition_decl(decl, indent)?);
                    }
                    continue;
                }
                if decl.kind() != K::VAR_DECL {
                    return Err(format!("Unsupported decl in DECL_STMT: {:?}", decl.kind()));
                }
                out.extend(self.translate_var_decl(decl, indent)?);
            }
            return Ok(out);
        }

        if is_check_switch(stmt) {
            if let Ok(cond_node) = extract_check_condition(stmt) {
                let cond_rust = self.translate_bool_expr(cond_node)?;
                return Ok(vec![format!("{pad}assert!({cond_rust});")]);
            }
            let void_ti = TypeInfo::void();
            let r_expr = self.emit_value_thunk(stmt, &void_ti)?;
            return Ok(vec![format!("{pad}{r_expr};")]);
        }

        if k == K::SWITCH_STMT {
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
            let outer: HashSet<String> = self.env.keys().cloned().collect();
            let lock_guards_at_entry = self.lock_guards.len();
            let loop_stack_at_entry = self.loop_stack.len();
            let res: Result<Vec<String>, String> = (|| {
                let mut out = Vec::new();
                let sw_pad = if has_init_scope {
                    out.push(format!("{pad}{{"));
                    if has_init {
                        out.extend(self.translate_stmt(ch[0], indent + 1)?);
                    } else {
                        for init_v in &recovered_inits {
                            out.extend(self.translate_var_decl(*init_v, indent + 1)?);
                        }
                    }
                    format!("{pad}    ")
                } else {
                    pad.clone()
                };
                let sw_indent = if has_init_scope { indent + 1 } else { indent };
                let rest = if has_init { &ch[1..] } else { &ch[..] };
                if rest.len() < 2 {
                    return Err("Malformed SWITCH_STMT after init".to_string());
                }
                let (cond_rust, body_stmt) = if rest[0].kind() == K::VAR_DECL {
                    if rest.len() < 3 {
                        return Err("Malformed SWITCH_STMT condition decl".to_string());
                    }
                    out.extend(self.translate_var_decl(rest[0], sw_indent)?);
                    let b = self
                        .env
                        .get(&rest[0].usr())
                        .cloned()
                        .ok_or_else(|| "Missing switch condition var in env".to_string())?;
                    (b.rust_name, rest[2])
                } else {
                    (self.translate_expr(rest[0])?, rest[1])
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
                let sw_lbl = self.alloc_loop_label();
                let (prev_cont, prev_uses_break) = self
                    .loop_stack
                    .last()
                    .map(|t| (t.continue_lbl.clone(), t.continue_uses_break))
                    .unwrap_or((None, false));
                self.loop_stack.push(LoopTarget {
                    break_lbl: Some(sw_lbl.clone()),
                    continue_lbl: prev_cont,
                    continue_uses_break: prev_uses_break,
                });
                out.push(format!("{sw_pad}'{sw_lbl}: {{"));
                for d_stmt in pre_arm_decls {
                    out.extend(self.translate_stmt(d_stmt, sw_indent + 1)?);
                }
                out.push(format!("{sw_pad}    let mut __oxid_sw = ({cond_rust}) as i64;"));
                for (arm_idx, arm_stmts) in arms.iter().enumerate() {
                    out.push(format!("{sw_pad}    if __oxid_sw == {arm_idx}i64 {{"));
                    for &s in arm_stmts {
                        if s.kind() == K::COMPOUND_STMT {
                            out.push(format!("{sw_pad}        {{"));
                            out.extend(self.translate_compound(s, sw_indent + 3)?);
                            out.push(format!("{sw_pad}        }}"));
                        } else {
                            out.extend(self.translate_stmt(s, sw_indent + 2)?);
                        }
                    }
                    let next_arm = arm_idx + 1;
                    out.push(format!("{sw_pad}        __oxid_sw = {next_arm}i64;"));
                    out.push(format!("{sw_pad}    }}"));
                }
                out.push(format!("{sw_pad}}}"));
                if has_init_scope {
                    out.push(format!("{pad}}}"));
                }
                Ok(out)
            })();
            self.loop_stack.truncate(loop_stack_at_entry);
            self.lock_guards.truncate(lock_guards_at_entry);
            self.env.retain(|u, _| outer.contains(u));
            self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
            return res;
        }

        if matches!(
            k,
            K::CXX_DELETE_EXPR | K::CXX_NEW_EXPR | K::CXX_THROW_EXPR | K::ASM_STMT
        ) {
            let void_ti = TypeInfo::void();
            let r_expr = self.emit_value_thunk(stmt, &void_ti)?;
            return Ok(vec![format!("{pad}{r_expr};")]);
        }

        if k == K::PAREN_EXPR
            || (matches!(k, K::CSTYLE_CAST_EXPR | K::CXX_STATIC_CAST_EXPR)
                && stmt.ty().canonical().kind() == TK::VOID)
        {
            let ch = expr_children(stmt);
            if ch.len() == 1 {
                return self.translate_stmt(ch[0], indent);
            }
        }

        if k == K::STMT_EXPR && self.stmt_expr_needs_block_lowering(stmt) {
            return self.translate_stmt_expr_stmt(stmt, indent);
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
            if matches!(k, K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR) {
                let ch = stmt.children();
                if ch.len() == 2 {
                    let (lhs, rhs) = (ch[0], ch[1]);
                    let op = stmt.binary_operator_spelling();
                    if !op.is_empty() {
                        if matches!(
                            op.as_str(),
                            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                        ) && lhs.kind() == K::DECL_REF_EXPR
                        {
                            if let Some(r) = lhs.referenced() {
                                if let Some(b) = self.env.get(&r.usr()).cloned() {
                                    let is_ptr_var = b.type_info.pointee_ty.is_empty()
                                        && matches!(
                                            b.type_info.category,
                                            TypeCategory::Ptr | TypeCategory::MutRef
                                        );
                                    if matches!(
                                        b.type_info.category,
                                        TypeCategory::Bool
                                            | TypeCategory::Int
                                            | TypeCategory::Uint
                                            | TypeCategory::Float
                                            | TypeCategory::Enum
                                    ) || (op == "=" && is_ptr_var)
                                    {
                                        if b.type_info.category == TypeCategory::Bool && op != "=" {
                                            let r_bool = self.translate_bool_expr(rhs)?;
                                            if matches!(op.as_str(), "|=" | "&=" | "^=") {
                                                return Ok(vec![format!(
                                                    "{pad}{} {op} {r_bool};",
                                                    b.rust_name
                                                )]);
                                            }
                                            let bin_op = &op[..op.len() - 1];
                                            return Ok(vec![format!(
                                                "{pad}{} = (({} as i64) {bin_op} ({r_bool} as i64)) != 0;",
                                                b.rust_name, b.rust_name
                                            )]);
                                        }
                                        let prev_ref_init = self.in_local_ref_init;
                                        if is_ptr_var && self.expr_borrows_this_or_local(rhs) {
                                            self.in_local_ref_init = true;
                                        }
                                        let r_rhs_res = self.translate_expr(rhs);
                                        self.in_local_ref_init = prev_ref_init;
                                        let mut r_rhs = r_rhs_res?;
                                        if b.type_info.category == TypeCategory::MutRef {
                                            let rhs_clean = analyzer::strip_implicit(rhs);
                                            if rhs_clean.kind() == K::DECL_REF_EXPR
                                                && rhs_clean
                                                    .referenced()
                                                    .and_then(|rc| self.env.get(&rc.usr()))
                                                    .is_some_and(|rb| {
                                                        rb.type_info.category == TypeCategory::MutRef
                                                    })
                                                && !r_rhs.ends_with(".reborrow()")
                                                && !r_rhs.ends_with(".into_mut()")
                                            {
                                                r_rhs = format!("{r_rhs}.reborrow()");
                                            }
                                        }
                                        if op != "=" {
                                            let lhs_ty = &b.type_info.rust_scalar_ty;
                                            let rhs_cat = classify_type(rhs.ty())
                                                .map(|t| t.category)
                                                .unwrap_or(TypeCategory::Int);
                                            if matches!(
                                                b.type_info.category,
                                                TypeCategory::Int
                                                    | TypeCategory::Uint
                                                    | TypeCategory::Enum
                                            ) {
                                                let bin_op = &op[..op.len() - 1];
                                                if rhs_cat == TypeCategory::Float
                                                    && matches!(
                                                        bin_op,
                                                        "+" | "-" | "*" | "/" | "%"
                                                    )
                                                {
                                                    return Ok(vec![format!(
                                                        "{pad}{} = (({} as f64) {bin_op} ({r_rhs} as f64)) as {lhs_ty};",
                                                        b.rust_name, b.rust_name
                                                    )]);
                                                }
                                                if matches!(op.as_str(), "<<=" | ">>=") {
                                                    return Ok(vec![format!(
                                                        "{pad}{} {op} ({r_rhs}) as u32;",
                                                        b.rust_name
                                                    )]);
                                                }
                                                return Ok(vec![format!(
                                                    "{pad}{} {op} ({r_rhs}) as {lhs_ty};",
                                                    b.rust_name
                                                )]);
                                            }
                                            if b.type_info.category == TypeCategory::Float {
                                                let cast_src = if rhs_cat == TypeCategory::Bool {
                                                    format!("({r_rhs} as u8)")
                                                } else {
                                                    format!("({r_rhs})")
                                                };
                                                return Ok(vec![format!(
                                                    "{pad}{} {op} {cast_src} as {lhs_ty};",
                                                    b.rust_name
                                                )]);
                                            }
                                        }
                                        if op == "=" && crate::kernel::is_c_mode() {
                                            if let Ok(rhs_ti) = classify_type(rhs.ty()) {
                                                if is_ptr_var
                                                    && matches!(
                                                        rhs_ti.category,
                                                        TypeCategory::Ptr | TypeCategory::MutRef
                                                    )
                                                    && !b.type_info.nominal_ty.is_empty()
                                                    && !rhs_ti.nominal_ty.is_empty()
                                                    && rhs_ti.nominal_ty != b.type_info.nominal_ty
                                                    && !r_rhs.ends_with(&format!(
                                                        ".upcast::<{}>()",
                                                        b.type_info.nominal_ty
                                                    ))
                                                {
                                                    self.upcasts.insert((
                                                        rhs_ti.nominal_ty,
                                                        b.type_info.nominal_ty.clone(),
                                                    ));
                                                    r_rhs = format!(
                                                        "{r_rhs}.upcast::<{}>()",
                                                        b.type_info.nominal_ty
                                                    );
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
                                                ) && rhs_ti.rust_scalar_ty
                                                    != b.type_info.rust_scalar_ty
                                                {
                                                    r_rhs = format!(
                                                        "({r_rhs} as {})",
                                                        b.type_info.rust_scalar_ty
                                                    );
                                                }
                                            }
                                        }
                                        return Ok(vec![format!(
                                            "{pad}{} {op} {r_rhs};",
                                            b.rust_name
                                        )]);
                                    }
                                }
                            }
                        }
                    }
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
                return Ok(vec![format!("{pad}{r_expr};")]);
            }
            let r_expr = self.translate_expr(stmt)?;
            return Ok(vec![format!("{pad}{r_expr};")]);
        }

        Err(format!("Unsupported statement kind: {:?} at line {}", k, stmt.location().line))
    }

    fn translate_var_decl(
        &mut self,
        decl: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        let pad = "    ".repeat(indent);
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
                out.push(format!("{pad}{init_call};"));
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
                out.push(format!("{pad}{init_call};"));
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
                            out.push(format!("{pad}require_sync_value::<*mut ()>();"));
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
                        && n.ty().fields().into_iter().any(|f| {
                            matches!(
                                f.ty().canonical().kind(),
                                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER
                            )
                        })
                })
            });
            let is_lock_guard = analyzer::type_has_attr(decl.ty(), "rust::lock_guard");
            let is_lock_release = analyzer::type_has_attr(decl.ty(), "rust::lock_release");
            // A lock guard/release models its critical-section lifetime via
            // `CppLockHeld` (`lock_held()`/`held_section()`/`lock_released()`),
            // not by holding a live borrow of `this` through its reference field.
            let is_non_owning_record = !is_lock_guard
                && !is_lock_release
                && (analyzer::is_non_owning_type(decl.ty())
                    || init_is_lifetimebound
                    || init_borrows_lambda);
            v_ti.category = TypeCategory::ScopedRecord;
            let slot_idx = self.local_record_slots.len();
            let slot_name = format!("__oxid_local_slot_{slot_idx}");
            self.local_record_slots.push((
                slot_name.clone(),
                v_ti.nominal_ty.clone(),
            ));
            let prev_ref_init = self.in_local_ref_init;
            let prev_interior_init = self.in_interior_ref_init;
            let prev_guard_init = self.in_guard_local_init;
            if is_non_owning_record {
                self.in_local_ref_init = true;
                self.in_interior_ref_init = true;
                self.in_guard_local_init = analyzer::is_guard_type(decl.ty());
            }
            if is_lock_release {
                // The section being suspended is the innermost guard of the
                // lock; a release with no guard in scope has nothing to
                // suspend and is left to the lock-state check.
                self.releasing_lock_guard = self
                    .lock_field_named_by(decl)
                    .and_then(|lock| {
                        self.lock_guards.iter().rev().find(|(l, g)| *l == lock && !g.is_empty())
                    })
                    .map(|(_, g)| g.clone());
            }
            let prev_lock_guard_init = self.in_lock_guard_init;
            self.in_lock_guard_init = is_lock_guard || is_lock_release;
            let init_res = self.emit_local_record_init_thunk(
                decl,
                &v_ti,
                &slot_name,
                is_non_owning_record,
            );
            self.in_lock_guard_init = prev_lock_guard_init;
            self.in_local_ref_init = prev_ref_init;
            self.in_interior_ref_init = prev_interior_init;
            self.in_guard_local_init = prev_guard_init;
            self.releasing_lock_guard = None;
            let init_call = init_res?;
            if is_lock_guard {
                if let Some(lock) = self.lock_field_named_by(decl) {
                    self.lock_guards.push((lock, v_name.clone()));
                }
            } else if is_lock_release {
                if let Some(lock) = self.lock_field_named_by(decl) {
                    self.lock_guards.push((lock, String::new()));
                }
            }
            let drop_guard_name = format!("_drop_guard_{v_name}_{slot_idx}");
            if self.hoisted_vars.contains(&u) {
                out.push(format!(
                    "{pad}let ({drop_guard_name}, __hoisted_tmp_{v_name}): (CppSlotDropGuard<'_, {}>, {}) = {init_call};",
                    v_ti.nominal_ty,
                    v_ti.rust_type_with_lt("'_")
                ));
                out.push(format!("{pad}_hoisted_dg_{v_name} = Some({drop_guard_name});"));
                out.push(format!("{pad}{v_name} = __hoisted_tmp_{v_name};"));
            } else {
                out.push(format!(
                    "{pad}let ({drop_guard_name}, mut {v_name}): (CppSlotDropGuard<'_, {}>, {}) = {init_call};",
                    v_ti.nominal_ty,
                    v_ti.rust_type_with_lt("'_")
                ));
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
                    TypeCategory::Bool => "false".to_string(),
                    TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                        format!("0{}", v_ti.rust_scalar_ty)
                    }
                    TypeCategory::Float => format!("0.0{}", v_ti.rust_scalar_ty),
                    TypeCategory::Ptr => format!("CppPtr::<{}>::null()", v_ti.nominal_ty),
                    TypeCategory::MutRef if v_ti.pointee_ty.is_empty() => {
                        format!("CppMut::<{}>::null()", v_ti.nominal_ty)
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
                let prev_ref_init = self.in_local_ref_init;
                let prev_interior_init = self.in_interior_ref_init;
                if is_borrowed_local {
                    self.in_local_ref_init = true;
                }
                if is_ref_local {
                    self.in_interior_ref_init = true;
                }
                let prev_ret_expr = self.in_return_expr;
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
                    self.in_return_expr = true;
                }
                let res = if is_ref_local {
                    self.emit_value_thunk(inits[0], &v_ti)
                } else if is_mut_ptr_local {
                    if matches!(
                        init_clean.kind(),
                        K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR
                    ) {
                        Ok(format!("CppMut::<{}>::null()", v_ti.nominal_ty))
                    } else if init_clean.kind() == K::DECL_REF_EXPR
                        && init_clean
                            .referenced()
                            .and_then(|rc| self.env.get(&rc.usr()))
                            .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                    {
                        self.translate_expr(inits[0]).map(|r| {
                            if r.ends_with(".into_mut()") || r.ends_with(".reborrow()") {
                                r
                            } else if self.in_return_expr {
                                format!("{r}.into_mut()")
                            } else {
                                format!("{r}.reborrow()")
                            }
                        })
                    } else if self.is_direct_oxidized_call(init_clean) {
                        let tsig_opt = init_clean
                            .referenced()
                            .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                            .cloned();
                        let target_is_mut = tsig_opt
                            .as_ref()
                            .is_some_and(|tsig| tsig.ret_info.category == TypeCategory::MutRef);
                        let r = self.translate_expr(init_clean)?;
                        let mut out = if target_is_mut {
                            r
                        } else {
                            format!("{r}.reborrow()")
                        };
                        if let Some(tsig) = tsig_opt {
                            if !v_ti.nominal_ty.is_empty()
                                && tsig.ret_info.nominal_ty != v_ti.nominal_ty
                                && !out.ends_with(&format!(".upcast::<{}>()", v_ti.nominal_ty))
                                && (tsig.ret_info.base_nominals.contains(&v_ti.nominal_ty)
                                    || (v_ti.pointee_ty.is_empty()
                                        && (v_ti.nominal_ty == "CppType_void"
                                            || (crate::kernel::is_c_mode()
                                                && tsig.ret_info.nominal_ty == "CppType_void"))
                                        && (!tsig.ret_info.points_to_code
                                            || crate::kernel::is_c_mode())))
                            {
                                self.upcasts.insert((
                                    tsig.ret_info.nominal_ty.clone(),
                                    v_ti.nominal_ty.clone(),
                                ));
                                out = format!("{out}.upcast::<{}>()", v_ti.nominal_ty);
                            }
                        }
                        Ok(out)
                    } else {
                        self.emit_value_thunk(inits[0], &v_ti)
                    }
                } else {
                    let mut r = self.translate_expr(inits[0])?;
                    if v_ti.category == TypeCategory::Ptr
                        && !r.contains(".into_ptr()")
                        && !r.contains(".as_ptr()")
                    {
                        if self.is_direct_oxidized_call(init_clean) {
                            if let Some(tsig) = init_clean
                                .referenced()
                                .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                .cloned()
                            {
                                if tsig.ret_info.category == TypeCategory::MutRef {
                                    r = format!("{r}.into_ptr()");
                                }
                                if !v_ti.nominal_ty.is_empty()
                                    && tsig.ret_info.nominal_ty != v_ti.nominal_ty
                                    && !r.ends_with(&format!(".upcast::<{}>()", v_ti.nominal_ty))
                                    && (tsig.ret_info.base_nominals.contains(&v_ti.nominal_ty)
                                        || (v_ti.pointee_ty.is_empty()
                                            && v_ti.nominal_ty == "CppType_void"
                                            && (!tsig.ret_info.points_to_code
                                                || crate::kernel::is_c_mode())))
                                {
                                    self.upcasts.insert((
                                        tsig.ret_info.nominal_ty.clone(),
                                        v_ti.nominal_ty.clone(),
                                    ));
                                    r = format!("{r}.upcast::<{}>()", v_ti.nominal_ty);
                                }
                            }
                        } else if init_clean.kind() == K::DECL_REF_EXPR {
                            if init_clean
                                .referenced()
                                .and_then(|rc| self.env.get(&rc.usr()))
                                .is_some_and(|b| {
                                    b.type_info.category == TypeCategory::MutRef
                                })
                            {
                                r = format!("{r}.as_ptr()");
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
                                && !r.ends_with(&format!(".upcast::<{}>()", v_ti.nominal_ty))
                            {
                                self.upcasts.insert((init_ti.nominal_ty, v_ti.nominal_ty.clone()));
                                r = format!("{r}.upcast::<{}>()", v_ti.nominal_ty);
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
                                r = format!("({r} as {})", v_ti.rust_scalar_ty);
                            }
                        }
                    }
                    Ok(r)
                };
                self.in_return_expr = prev_ret_expr;
                self.in_local_ref_init = prev_ref_init;
                self.in_interior_ref_init = prev_interior_init;
                res?
            } else {
                self.emit_value_thunk(decl, &v_ti)?
            };
            if self.hoisted_vars.contains(&u) {
                out.push(format!("{pad}{v_name} = {r_init};"));
            } else {
                out.push(format!(
                    "{pad}let mut {v_name}: {} = {r_init};",
                    v_ti.rust_type_with_lt("'_")
                ));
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

    fn translate_decomposition_decl(
        &mut self,
        decl: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        let pad = "    ".repeat(indent);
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
                let prev_ref_init = self.in_local_ref_init;
                let prev_interior_init = self.in_interior_ref_init;
                let prev_guard_init = self.in_guard_local_init;
                if is_non_owning {
                    self.in_local_ref_init = true;
                    self.in_interior_ref_init = true;
                    self.in_guard_local_init = analyzer::is_guard_type(raw_ty);
                }
                let init_res = self.emit_record_slot_init_from_expr(
                    init_node,
                    &decomp_ti,
                    &slot_name,
                    is_non_owning,
                );
                self.in_local_ref_init = prev_ref_init;
                self.in_interior_ref_init = prev_interior_init;
                self.in_guard_local_init = prev_guard_init;
                let init_call = init_res?;
                out.push(format!(
                    "{pad}let (_drop_guard_decomp_{slot_idx}, mut {decomp_name}): (CppSlotDropGuard<'_, {}>, {}) = {init_call};",
                    decomp_ti.nominal_ty,
                    decomp_ti.rust_type_with_lt("'_")
                ));
                let arg_expr = if is_const {
                    format!("{decomp_name}.as_ref()")
                } else {
                    format!("{decomp_name}.as_mut()")
                };
                (arg_expr, decomp_ti.nominal_ty.clone(), is_const, false)
            }
            TypeCategory::ConstRef | TypeCategory::MutRef if !decomp_ti.pointee_ty.is_empty() => {
                let is_const = decomp_ti.category == TypeCategory::ConstRef;
                let prev_ref_init = self.in_local_ref_init;
                let prev_interior_init = self.in_interior_ref_init;
                self.in_local_ref_init = true;
                self.in_interior_ref_init = true;
                let init_res = self.emit_value_thunk(init_node, &decomp_ti);
                self.in_local_ref_init = prev_ref_init;
                self.in_interior_ref_init = prev_interior_init;
                let r_init = init_res?;
                out.push(format!(
                    "{pad}let mut {decomp_name}: {} = {r_init};",
                    decomp_ti.rust_type_with_lt("'_")
                ));
                let arg_expr = if is_const {
                    decomp_name.clone()
                } else {
                    format!("{decomp_name}.reborrow()")
                };
                (arg_expr, decomp_ti.nominal_ty.clone(), is_const, true)
            }
            other => {
                return Err(format!(
                    "Unsupported structured binding category: {other:?}"
                ));
            }
        };

        let proj_line = self.emit_decomposition_projection(
            &proj_arg_expr,
            &decomp_nominal,
            decomp_is_const,
            decomp_by_ref,
            &bindings,
            indent,
        )?;
        out.push(proj_line);
        Ok(out)
    }

    fn emit_decomposition_projection(
        &mut self,
        proj_arg_expr: &str,
        decomp_nominal: &str,
        decomp_is_const: bool,
        decomp_by_ref: bool,
        bindings: &[Cursor<'tu>],
        indent: usize,
    ) -> Result<String, String> {
        let pad = "    ".repeat(indent);
        let proj_idx = self.next_thunk_idx();
        let proj_name = format!("__oxid_thunk_{}_{proj_idx}_proj", self.mod_prefix);
        let p0_ty = if decomp_is_const {
            format!("CppRef<'a0, {decomp_nominal}>")
        } else {
            format!("CppMut<'a0, {decomp_nominal}>")
        };

        let mut pat_parts = Vec::new();
        let mut let_ty_parts = Vec::new();
        let mut wrap_ret_parts = Vec::new();
        let mut wrap_expr_parts = Vec::new();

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
            self.extern_decls.push(format!(
                "        fn {sub_fn}(p0: usize) -> {};",
                b_ti.rust_scalar_ty
            ));
            let (w_ret, w_expr) = match b_ti.category {
                TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float => (
                    b_ti.rust_scalar_ty.clone(),
                    format!("{sub_fn}(__raw)"),
                ),
                TypeCategory::Enum => ("i32".to_string(), format!("{sub_fn}(__raw)")),
                TypeCategory::Ptr => (
                    format!("CppPtr<'a0, {}>", b_ti.nominal_ty),
                    format!("CppPtr::from_raw({sub_fn}(__raw))"),
                ),
                TypeCategory::ConstRef => (
                    format!("CppRef<'a0, {}>", b_ti.nominal_ty),
                    format!("CppRef::from_raw({sub_fn}(__raw))"),
                ),
                TypeCategory::MutRef => (
                    format!("CppMut<'a0, {}>", b_ti.nominal_ty),
                    format!("CppMut::from_raw({sub_fn}(__raw))"),
                ),
                other => {
                    return Err(format!(
                        "Unsupported structured binding element category: {other:?}"
                    ));
                }
            };
            pat_parts.push(format!("mut {b_name}"));
            let_ty_parts.push(b_ti.rust_type_with_lt("'_"));
            wrap_ret_parts.push(w_ret);
            wrap_expr_parts.push(w_expr);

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

        self.safe_wrappers.push(format!(
            "    pub fn call_{proj_name}<'a0>(p0: {p0_ty}) -> ({},) {{\n        unsafe {{ let __raw = p0.raw(); ({},) }}\n    }}",
            wrap_ret_parts.join(", "),
            wrap_expr_parts.join(", ")
        ));
        Ok(format!(
            "{pad}let ({},): ({},) = super::{}_ffi::call_{proj_name}({proj_arg_expr});",
            pat_parts.join(", "),
            let_ty_parts.join(", "),
            self.module_name
        ))
    }

    fn translate_for_range_stmt(
        &mut self,
        stmt: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        let pad = "    ".repeat(indent);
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
        let mut pre_loop_lines = Vec::new();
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
                let prev_ref_init = self.in_local_ref_init;
                let prev_interior_init = self.in_interior_ref_init;
                if !is_snapshot_iter {
                    self.in_local_ref_init = true;
                    self.in_interior_ref_init = true;
                }
                let r_res = self.emit_value_thunk(range_expr, &ref_ti);
                self.in_local_ref_init = prev_ref_init;
                self.in_interior_ref_init = prev_interior_init;
                let r_range = r_res?;
                pre_loop_lines.push(format!(
                    "{pad}    let __oxid_range_borrow: CppRef<'_, {range_nom}> = {r_range};"
                ));
                Some(range_nom)
            } else {
                let mut range_ti = classify_type(raw_range_ty)?;
                self.register_type(&range_ti);
                if range_ti.category == TypeCategory::Ptr
                    || (range_ti.category == TypeCategory::MutRef
                        && range_ti.pointee_ty.is_empty())
                {
                    let ptr_nom = range_ti.nominal_ty.clone();
                    let prev_ref_init = self.in_local_ref_init;
                    if !is_snapshot_iter {
                        self.in_local_ref_init = true;
                    }
                    let r_res = self.emit_value_thunk(range_expr, &range_ti);
                    self.in_local_ref_init = prev_ref_init;
                    let r_range = r_res?;
                    let as_const_op = if range_ti.category == TypeCategory::MutRef {
                        ".into_const()"
                    } else {
                        ".as_const()"
                    };
                    pre_loop_lines.push(format!(
                        "{pad}    let __oxid_range_borrow: CppRef<'_, {ptr_nom}> = ({r_range}){as_const_op};"
                    ));
                    Some(ptr_nom)
                } else {
                    let is_non_owning_range = analyzer::is_non_owning_type(raw_range_ty);
                    range_ti.category = TypeCategory::ScopedRecord;
                    range_ti.pointee_ty.clear();
                    let r_slot_idx = self.local_record_slots.len();
                    let r_slot_name = format!("__oxid_local_slot_{r_slot_idx}");
                    self.local_record_slots
                        .push((r_slot_name.clone(), range_ti.nominal_ty.clone()));
                    let prev_ref_init = self.in_local_ref_init;
                    let prev_interior_init = self.in_interior_ref_init;
                    let prev_guard_init = self.in_guard_local_init;
                    if is_non_owning_range && !is_snapshot_iter {
                        self.in_local_ref_init = true;
                        self.in_interior_ref_init = true;
                        self.in_guard_local_init = analyzer::is_guard_type(raw_range_ty);
                    }
                    let init_res = self.emit_record_slot_init_from_expr(
                        range_expr,
                        &range_ti,
                        &r_slot_name,
                        is_non_owning_range && !is_snapshot_iter,
                    );
                    self.in_local_ref_init = prev_ref_init;
                    self.in_interior_ref_init = prev_interior_init;
                    self.in_guard_local_init = prev_guard_init;
                    let init_call = init_res?;
                    pre_loop_lines.push(format!(
                        "{pad}    let (_drop_guard_range_{r_slot_idx}, __oxid_range_rec): (CppSlotDropGuard<'_, {range_nom}>, CppScopedRecord<'_, {range_nom}>) = {init_call};"
                    ));
                    pre_loop_lines.push(format!(
                        "{pad}    let __oxid_range_borrow: CppRef<'_, {range_nom}> = __oxid_range_rec.as_ref();"
                    ));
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
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let var_usr = loop_var.usr();
        if !var_usr.is_empty() {
            self.env.insert(
                var_usr.clone(),
                LocalBinding {
                    rust_name: var_name.clone(),
                    type_info: var_ti.clone(),
                    is_this: false,
                    usr: var_usr,
                },
            );
        }

        let mut decomp_proj_line = None;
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
                            format!("{var_name}.as_ref()")
                        } else {
                            format!("{var_name}.as_mut()")
                        }
                    }
                    TypeCategory::ConstRef => var_name.clone(),
                    TypeCategory::MutRef => format!("{var_name}.reborrow()"),
                    _ => var_name.clone(),
                };
                decomp_proj_line = Some(self.emit_decomposition_projection(
                    &proj_arg,
                    &var_ti.nominal_ty,
                    lv_is_const,
                    lv_by_ref,
                    &bindings,
                    indent + 2,
                )?);
            }
        }

        let lp_lbl = self.needs_loop_label(stmt).then(|| self.alloc_loop_label());
        let lp_pfx = lp_lbl
            .as_ref()
            .map(|l| format!("'{l}: "))
            .unwrap_or_default();
        self.loop_stack.push(LoopTarget {
            break_lbl: lp_lbl.clone(),
            continue_lbl: lp_lbl,
            continue_uses_break: false,
        });
        let body_lines = self.translate_scoped_branch(body_stmt, indent + 2);
        self.loop_stack.pop();
        self.borrowed_source_rust_names = saved_borrowed;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        let body_lines = body_lines?;

        let mut out = vec![format!("{pad}{{")];
        out.extend(pre_loop_lines);
        if let Some(ref rb_init) = range_borrow_init {
            out.push(format!("{pad}    {rb_init}"));
        }
        out.push(format!("{pad}    let mut __oxid_iter_idx: usize = 0;"));
        out.push(format!("{pad}    {lp_pfx}while {has_next_call} {{"));
        if let Some((_, _, slot_idx)) = elem_slot_info {
            out.push(format!(
                "{pad}        let (_drop_guard_elem_{slot_idx}, mut {var_name}): (CppSlotDropGuard<'_, {}>, {}) = {get_elem_call};",
                var_ti.nominal_ty,
                var_ti.rust_type_with_lt("'_")
            ));
        } else {
            out.push(format!(
                "{pad}        let mut {var_name}: {} = {get_elem_call};",
                var_ti.rust_type_with_lt("'_")
            ));
        }
        if let Some(proj) = decomp_proj_line {
            out.push(proj);
        }
        out.push(format!("{pad}        __oxid_iter_idx += 1;"));
        out.extend(body_lines);
        out.push(format!("{pad}    }}"));
        if has_range_borrow {
            out.push(format!("{pad}    keep_alive(__oxid_range_borrow);"));
        }
        out.push(format!("{pad}}}"));
        Ok(out)
    }

    fn emit_range_for_thunks(
        &mut self,
        range_expr: Cursor<'tu>,
        hoisted_range_nom: Option<&str>,
        elem_ti: &TypeInfo,
        elem_slot: Option<(&str, bool)>,
        hold_loop_borrow: bool,
    ) -> Result<(String, String, Option<String>), String> {
        let has_idx = self.next_thunk_idx();
        let has_name = format!("__oxid_thunk_{}_{has_idx}_has", self.mod_prefix);
        let get_name = format!("__oxid_thunk_{}_{has_idx}_get", self.mod_prefix);

        let mut range_borrow_init = None;
        let mut params = if let Some(nom) = hoisted_range_nom {
            vec![ThunkParam {
                extern_rust_ty: "usize".to_string(),
                wrapper_rust_ty: format!("CppRef<'a0, {nom}>"),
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
                        range_borrow_init = Some(format!(
                            "let __oxid_range_borrow: CppRef<'_, {}> = __oxid_this.borrow_const();",
                            self.sig.this_nominal
                        ));
                    }
                    first.wrapper_rust_ty = format!("CppRef<'a0, {}>", self.sig.this_nominal);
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
                            range_borrow_init = Some(format!(
                                "let __oxid_range_borrow: CppRef<'_, {nom}> = {base_var}.borrow_const();"
                            ));
                            first.wrapper_rust_ty = format!("CppRef<'a0, {nom}>");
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
            extern_rust_ty: "usize".to_string(),
            wrapper_rust_ty: "usize".to_string(),
            wrapper_to_raw: format!("p{idx_p}"),
            caller_rust_expr: "__oxid_iter_idx".to_string(),
        });

        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();
        for (i, p) in params.iter().enumerate() {
            extern_p.push(format!("p{i}: {}", p.extern_rust_ty));
            wrapper_p.push(format!("p{i}: {}", p.wrapper_rust_ty));
            forward_p.push(p.wrapper_to_raw.clone());
            caller_p.push(p.caller_rust_expr.clone());
            if p.wrapper_rust_ty.contains(&format!("'a{i}")) {
                lts.push(format!("'a{i}"));
            }
        }
        push_bound_capture_lt(&mut lts, &params);
        let lt_decl = if lts.is_empty() { String::new() } else { format!("<{}>", lts.join(", ")) };

        self.extern_decls.push(format!("        fn {has_name}({}) -> bool;", extern_p.join(", ")));
        self.safe_wrappers.push(format!(
            "    pub fn call_{has_name}{lt_decl}({}) -> bool {{\n        unsafe {{ {has_name}({}) }}\n    }}",
            wrapper_p.join(", "),
            forward_p.join(", ")
        ));

        let mut get_extern_p = extern_p;
        let mut get_wrapper_p = wrapper_p;
        let mut get_forward_p = forward_p;
        let mut get_caller_p = caller_p.clone();
        let mut get_lts = lts.clone();
        let mut get_where = String::new();

        if let Some((slot_name, is_non_owning_elem)) = elem_slot {
            let slot_p = params.len();
            let elem_nom = &elem_ti.nominal_ty;
            get_lts.push("'a_slot".to_string());
            if is_non_owning_elem && hold_loop_borrow {
                if let Some(first_lt) = lts.first() {
                    get_where = format!(" where {first_lt}: 'a_slot");
                }
            }
            get_extern_p.push(format!("p{slot_p}: usize"));
            get_wrapper_p.push(format!("p{slot_p}: CppSlotBorrow<'a_slot, {elem_nom}>"));
            get_forward_p.push(format!("p{slot_p}.raw()"));
            get_caller_p.push(format!("{slot_name}.borrow_slot()"));

            let get_lt_decl = format!("<{}>", get_lts.join(", "));
            let drop_name = format!("{get_name}_drop");
            self.extern_decls
                .push(format!("        fn {get_name}({}) -> usize;", get_extern_p.join(", ")));
            self.extern_decls
                .push(format!("        fn {drop_name}(__oxid_slot: usize);"));
            self.safe_wrappers.push(format!(
                "    pub fn call_{get_name}{get_lt_decl}({}) -> (CppSlotDropGuard<'a_slot, {elem_nom}>, CppScopedRecord<'a_slot, {elem_nom}>){get_where} {{\n        unsafe {{ let __slot_raw = p{slot_p}.raw(); let __ptr_raw = {get_name}({}); (CppSlotDropGuard::from_raw(__slot_raw, {drop_name}), CppScopedRecord::from_raw(__ptr_raw)) }}\n    }}",
                get_wrapper_p.join(", "),
                get_forward_p.join(", ")
            ));
        } else {
            let elem_ret_lt = if !hold_loop_borrow
                && matches!(
                    elem_ti.category,
                    TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                )
            {
                get_lts.push("'a_elem".to_string());
                "'a_elem"
            } else {
                lts.first().map(String::as_str).unwrap_or("'static")
            };
            let get_lt_decl = if get_lts.is_empty() {
                String::new()
            } else {
                format!("<{}>", get_lts.join(", "))
            };
            let (elem_wrap_ret, elem_wrap_expr) = match elem_ti.category {
                TypeCategory::Bool
                | TypeCategory::Int
                | TypeCategory::Uint
                | TypeCategory::Float => (
                    elem_ti.rust_scalar_ty.clone(),
                    format!("unsafe {{ {get_name}({}) }}", get_forward_p.join(", ")),
                ),
                TypeCategory::Enum => (
                    "i32".to_string(),
                    format!("unsafe {{ {get_name}({}) }}", get_forward_p.join(", ")),
                ),
                TypeCategory::Ptr => (
                    format!("CppPtr<{elem_ret_lt}, {}>", elem_ti.nominal_ty),
                    format!(
                        "unsafe {{ CppPtr::from_raw({get_name}({})) }}",
                        get_forward_p.join(", ")
                    ),
                ),
                TypeCategory::ConstRef => (
                    format!("CppRef<{elem_ret_lt}, {}>", elem_ti.nominal_ty),
                    format!(
                        "unsafe {{ CppRef::from_raw({get_name}({})) }}",
                        get_forward_p.join(", ")
                    ),
                ),
                TypeCategory::MutRef => (
                    format!("CppMut<{elem_ret_lt}, {}>", elem_ti.nominal_ty),
                    format!(
                        "unsafe {{ CppMut::from_raw({get_name}({})) }}",
                        get_forward_p.join(", ")
                    ),
                ),
                other => return Err(format!("Unsupported range-for element category {other:?}")),
            };

            self.extern_decls.push(format!(
                "        fn {get_name}({}) -> {};",
                get_extern_p.join(", "),
                elem_ti.rust_scalar_ty
            ));
            self.safe_wrappers.push(format!(
                "    pub fn call_{get_name}{get_lt_decl}({}) -> {elem_wrap_ret} {{\n        {elem_wrap_expr}\n    }}",
                get_wrapper_p.join(", ")
            ));
        }

        let has_call =
            format!("super::{}_ffi::call_{has_name}({})", self.module_name, caller_p.join(", "));
        let get_call = format!(
            "super::{}_ffi::call_{get_name}({})",
            self.module_name,
            get_caller_p.join(", ")
        );
        Ok((has_call, get_call, range_borrow_init))
    }

    fn cond_var_bool_expr(
        &mut self,
        decl: Cursor<'tu>,
        b: &LocalBinding,
    ) -> Result<String, String> {
        match b.type_info.category {
            TypeCategory::Bool => Ok(b.rust_name.clone()),
            TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                Ok(format!("({} != 0)", b.rust_name))
            }
            TypeCategory::Float => Ok(format!("({} != 0.0)", b.rust_name)),
            TypeCategory::Ptr | TypeCategory::MutRef if b.type_info.pointee_ty.is_empty() => {
                Ok(format!("(!{}.is_null())", b.rust_name))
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
                            format!("{}.as_mut()", b.rust_name)
                        }
                        _ => format!("{}.reborrow()", b.rust_name),
                    };
                    (format!("CppMut<'a0, {nom}>"), arg)
                } else {
                    let arg = match b.type_info.category {
                        TypeCategory::ScopedRecord | TypeCategory::Record => {
                            format!("{}.as_ref()", b.rust_name)
                        }
                        TypeCategory::MutRef => format!("{}.as_const()", b.rust_name),
                        _ => b.rust_name.clone(),
                    };
                    (format!("CppRef<'a0, {nom}>"), arg)
                };
                self.extern_decls
                    .push(format!("        fn {thunk_name}(p0: usize) -> bool;"));
                self.safe_wrappers.push(format!(
                    "    pub fn call_{thunk_name}<'a0>(p0: {p0_ty}) -> bool {{\n        unsafe {{ {thunk_name}(p0.raw()) }}\n    }}"
                ));
                Ok(format!(
                    "super::{}_ffi::call_{thunk_name}({caller_arg})",
                    self.module_name
                ))
            }
            other => Err(format!("Cannot convert condition var {other:?} to bool")),
        }
    }

    fn translate_bool_expr(&mut self, node: Cursor<'tu>) -> Result<String, String> {
        let ti = classify_type(node.ty())?;
        self.register_type(&ti);
        if matches!(ti.category, TypeCategory::Record | TypeCategory::ScopedRecord) {
            let bool_ti = TypeInfo::scalar(TypeCategory::Bool, "bool");
            return self.emit_value_thunk(node, &bool_ti);
        }
        let r = self.translate_expr(node)?;
        match ti.category {
            TypeCategory::Ptr | TypeCategory::MutRef if ti.pointee_ty.is_empty() => {
                Ok(format!("(!{r}.is_null())"))
            }
            TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum => {
                Ok(format!("({r} != 0)"))
            }
            TypeCategory::Float => Ok(format!("({r} != 0.0)")),
            TypeCategory::Bool => Ok(r),
            other => Err(format!("Cannot convert {other:?} to bool in Rust")),
        }
    }

    fn direct_oxidized_receiver_expr(
        &self,
        node: Cursor<'tu>,
        target_sig: &OxidizedFuncSig<'tu>,
    ) -> Option<(String, String)> {
        if !target_sig.has_this {
            return Some((String::new(), String::new()));
        }
        let this_matches = self.sig.has_this
            && (self.sig.this_nominal == target_sig.this_nominal
                || self.sig.this_base_nominals.contains(&target_sig.this_nominal));
        let this_recv_op = if self.in_return_expr && self.sig.this_is_mut {
            if target_sig.this_is_mut { "into_mut()" } else { "into_const()" }
        } else if target_sig.this_is_mut {
            "reborrow()"
        } else if self.in_local_ref_init && !self.in_return_expr {
            "borrow_const()"
        } else {
            "as_const()"
        };
        let ch = node.children();
        let Some(&first_raw) = ch.first() else {
            return this_matches.then(|| {
                (format!("__oxid_this.{this_recv_op}"), self.sig.this_nominal.clone())
            });
        };
        let first = analyzer::strip_implicit(first_raw);
        if first.kind() == K::MEMBER_REF_EXPR {
            let mc = first.children();
            let Some(&mc0_raw) = mc.first() else {
                return this_matches.then(|| {
                    (format!("__oxid_this.{this_recv_op}"), self.sig.this_nominal.clone())
                });
            };
            let mc0 = analyzer::strip_implicit(mc0_raw);
            if mc0.kind() == K::CXX_THIS_EXPR {
                return this_matches.then(|| {
                    (format!("__oxid_this.{this_recv_op}"), self.sig.this_nominal.clone())
                });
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
                                    let b_recv_op = if self.in_return_expr && is_mut_binding {
                                        if target_sig.this_is_mut {
                                            "into_mut()"
                                        } else {
                                            "into_const()"
                                        }
                                    } else if target_sig.this_is_mut {
                                        "reborrow()"
                                    } else if self.in_local_ref_init && !self.in_return_expr {
                                        "borrow_const()"
                                    } else {
                                        "as_const()"
                                    };
                                    Some((format!("{}.{b_recv_op}", b.rust_name), b_nom))
                                }
                                TypeCategory::Record | TypeCategory::ScopedRecord => {
                                    let rec_op =
                                        if target_sig.this_is_mut { "as_mut()" } else { "as_ref()" };
                                    Some((format!("{}.{rec_op}", b.rust_name), b_nom))
                                }
                                _ => None,
                            };
                        }
                    }
                }
            }
            return None;
        }
        this_matches.then(|| (format!("__oxid_this.{this_recv_op}"), self.sig.this_nominal.clone()))
    }

    fn is_direct_oxidized_call(&self, node: Cursor<'tu>) -> bool {
        if node.kind() != K::CALL_EXPR {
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

    fn is_math_builtin_call(&self, node: Cursor<'tu>) -> bool {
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

    fn call_arguments(&self, call_node: Cursor<'tu>) -> Vec<Cursor<'tu>> {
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
    fn peel_capture_expr(mut e: Cursor<'tu>) -> Cursor<'tu> {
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
    fn is_code_ref(e: Cursor<'tu>) -> bool {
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

    /// Whether `decl` is a `rust::fn_mut` parameter of the current function.
    /// Its captures are the caller's obligation
    /// (`caller_obligation:callback_capture`), so it is plain data here.
    fn is_callback_param(&self, decl: Option<Cursor<'tu>>) -> bool {
        decl.and_then(|r| self.env.get(&r.usr()))
            .is_some_and(|b| self.sig.param_infos.iter().any(|(p, _)| p.usr() == b.usr))
    }

    /// Whether `e` reads `this` or a member of it: the pointee of such a
    /// capture is owned by the object, and no frame lifetime describes it.
    fn expr_is_this_rooted(&self, e: Cursor<'tu>) -> bool {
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
    fn borrowed_capture_type(&mut self, held: Type<'tu>) -> String {
        let t = analyzer::strip_ref(held);
        let ct = t.canonical();
        let pointee = if ct.kind() == TK::POINTER {
            Some(ct.pointee())
        } else if analyzer::is_pointer_like(t) && ct.num_template_arguments() > 0 {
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
    fn note_marked_nominal(&mut self, t: Type<'tu>) -> String {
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
    fn composed_shadow(&mut self, t: Type<'tu>) -> Option<String> {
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
    fn member_shadow_type(&mut self, ty: Type<'tu>) -> String {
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
        if analyzer::is_pointer_like(ty) {
            return "CppRawPointer".to_string();
        }
        if ct.kind() == TK::RECORD
            && analyzer::type_decl(ct).is_some_and(|d| !analyzer::is_user_record(d))
            && analyzer::value_is_stateless(ty)
        {
            return "CppPlainData".to_string();
        }
        self.capture_type_for_type(ty, false, false, false, false)
    }

    /// A strong reference to the refcounted `pointee`. Whether a second
    /// owner may live on another sequence is a property of the count, not
    /// of the pointee: `rust::rc_atomic` on the refcount base says so.
    fn rc_shadow(&mut self, pointee: Type<'tu>) -> String {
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
    fn capture_type_for_type(
        &mut self,
        held: Type<'tu>,
        by_ref: bool,
        callback_param: bool,
        this_rooted: bool,
        retained_receiver: bool,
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
            if this_rooted {
                self.nominal_types.insert(nom.clone());
                return format!("CppUnverifiedCapture<{nom}>");
            }
            return self.borrowed_capture_type(held);
        }
        if analyzer::type_has_attr(t, "rust::rc") && !analyzer::is_pointer_like(t) {
            let managed = ct
                .template_argument_type(0)
                .filter(|_| ct.num_template_arguments() > 0)
                .unwrap_or(t);
            return self.rc_shadow(managed);
        }
        if analyzer::type_has_attr(t, "rust::weak") {
            self.nominal_types.insert(nom.clone());
            return format!("CppWeak<{nom}>");
        }
        if analyzer::type_has_attr(t, "rust::fn_mut") {
            if callback_param {
                return "CppPlainData".to_string();
            }
            // A callback held in a local or field has no capture type
            // here: fail closed.
            self.nominal_types.insert(nom.clone());
            return format!("CppUnverifiedCapture<{nom}>");
        }
        if analyzer::type_has_attr(t, "rust::box") {
            let pointee = ct
                .template_argument_type(0)
                .filter(|_| ct.num_template_arguments() > 0);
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
                Some(dt) => self.capture_type_for_type(dt, false, false, this_rooted, false),
            };
            return format!("CppBox<{shadow}, {deleter}>");
        }
        if analyzer::is_plain_data_type(t) {
            return "CppPlainData".to_string();
        }
        if analyzer::is_pointer_like(t) {
            if this_rooted {
                self.nominal_types.insert(nom.clone());
                return format!("CppUnverifiedCapture<{nom}>");
            }
            return self.borrowed_capture_type(held);
        }
        let nom = self.note_marked_nominal(t);
        format!("CppOwned<{nom}>")
    }

    fn lambda_runs_synchronously_on_caller(&self, lambda: Cursor<'tu>) -> bool {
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

    fn ensure_lambdas_translated(&mut self, expr: Cursor<'tu>) -> Result<(), String> {
        for n in walk_without_lambda_bodies(expr) {
            if n.kind() == K::LAMBDA_EXPR && !self.translated_lambdas.contains(&n.key()) {
                self.translate_lambda_expr(n)?;
            }
        }
        Ok(())
    }

    fn translate_lambda_expr(&mut self, lambda: Cursor<'tu>) -> Result<(), String> {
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
            for (l, g) in &self.lock_guards {
                if !g.is_empty() && !self.lock_untracked.contains(l) && !held.contains(l) {
                    held.push(l.clone());
                }
            }
            held
        } else {
            Vec::new()
        };

        let lam_idx = self.companion_rust_fns.len();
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
        );
        child.local_static_info = self.local_static_info.clone();
        child.is_companion = true;
        child.mod_prefix = format!("{}_lam{lam_idx}", self.mod_prefix);
        let (
            child_rust,
            child_externs,
            child_wrappers,
            _ffi_export,
            child_noms,
            child_markers,
            child_upcasts,
        ) = match child.translate() {
            Ok(v) => v,
            Err(e) => {
                self.translated_lambdas.remove(&lambda.key());
                return Err(e);
            }
        };
        self.companion_rust_fns.push(child_rust);
        self.extern_decls.extend(child_externs);
        self.safe_wrappers.extend(child_wrappers);
        self.nominal_types.extend(child_noms);
        for (nom, m) in child_markers {
            self.nominal_markers.entry(nom).or_default().join(m);
        }
        self.upcasts.extend(child_upcasts);
        Ok(())
    }

    /// The entries of a lambda introducer, in source order: `this` /
    /// `*this`, a named capture (with its `&`), or a default capture.
    fn lambda_capture_tuple(&mut self, lambda: Cursor<'tu>) -> String {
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
                IntroducerEntry::Named { by_ref, name } => {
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
            caps.push(self.capture_type_for_type(ft, by_ref, callback_param, this_rooted, false));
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
    fn result_shadow_type(&mut self, callable: Cursor<'tu>) -> Option<String> {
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
        if is_ref || (analyzer::is_pointer_like(rt) && !owning) {
            let nom = self.note_marked_nominal(rt);
            return Some(format!("CppUnverifiedCapture<{nom}>"));
        }
        Some(self.capture_type_for_type(rt, false, false, false, false))
    }

    /// The Rust type standing for one capture of a bind call. `Send` holds
    /// for plain data, for a `CppRc` of a `Send + Sync` pointee, and for a
    /// frame borrow of a plain pointee, which then meets the hand-off's
    /// lifetime bound; everything that aliases the object, a
    /// sequence-affine handle, or a record without a contract is `!Send`.
    /// `retained_receiver` is the receiver slot of a `rust::rc_clone` bind
    /// (see `capture_type_for_type`).
    fn capture_type_of(&mut self, arg: Cursor<'tu>, retained_receiver: bool) -> Result<String, String> {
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
        Ok(self.capture_type_for_type(e.ty(), false, callback_param, this_rooted, retained_receiver))
    }

    /// The capture shadow of a call to a function that declares what the
    /// callback it returns provides (`rust::returns(<bounds>)`): a marker
    /// type with exactly those auto traits, `'static` always (the
    /// declaration requires it). `None` for any other expression.
    fn declared_return_shadow(&mut self, e: Cursor<'tu>) -> Result<Option<String>, String> {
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
    fn local_callback_shadow(&mut self, var: Cursor<'tu>) -> Result<Option<String>, String> {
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
    fn unknown_local_callback(var: Cursor<'tu>, why: &str) -> Result<Option<String>, String> {
        analyzer::note_assumption(format!("unverified_local_callback:{}:{why}", var.spelling()));
        Ok(None)
    }

    fn local_callback_shadow_uncached(&mut self, var: Cursor<'tu>) -> Result<Option<String>, String> {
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
                                "Run" | "Then" | "Reset" | "operator bool" | "is_null" | "IsCancelled" | "MaybeValid"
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
    fn callback_source_shadow(&mut self, src: Cursor<'tu>) -> Result<Option<String>, String> {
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
    fn bind_capture_tuple(&mut self, node: Cursor<'tu>) -> Result<String, String> {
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

    fn translate_expr(&mut self, node: Cursor<'tu>) -> Result<String, String> {
        let k = node.kind();
        let e_ti = classify_type(node.ty())?;
        self.register_type(&e_ti);

        if k == K::CXX_CONST_CAST_EXPR {
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::PAREN_EXPR {
            let ch = node.children();
            if ch.len() != 1 {
                return Err("Malformed PAREN_EXPR".to_string());
            }
            return Ok(format!("({})", self.translate_expr(ch[0])?));
        }

        if k == K::UNEXPOSED_EXPR {
            let ch = expr_children(node);
            if ch.is_empty() {
                return match e_ti.category {
                    TypeCategory::Bool => Ok("false".to_string()),
                    TypeCategory::Int | TypeCategory::Uint => {
                        Ok(format!("(0 as {})", e_ti.rust_scalar_ty))
                    }
                    TypeCategory::Float => Ok(format!("(0.0 as {})", e_ti.rust_scalar_ty)),
                    TypeCategory::Ptr if e_ti.pointee_ty.is_empty() => {
                        Ok(format!("CppPtr::<{}>::null()", e_ti.nominal_ty))
                    }
                    TypeCategory::MutRef if e_ti.pointee_ty.is_empty() => {
                        Ok(format!("CppMut::<{}>::null()", e_ti.nominal_ty))
                    }
                    _ => self.emit_value_thunk(node, &e_ti),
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
                        return Ok("false".to_string());
                    }
                    let r_inner = self.translate_expr(inner)?;
                    return Ok(format!("(!{r_inner}.is_null())"));
                }
                // An integer or enumerator in a boolean context (`if (flags &
                // kBit)`, `!count`, `bool b = n;`): C++'s implicit
                // conversion is a comparison with zero.
                if e_ti.category == TypeCategory::Bool
                    && matches!(inner_ti.category, TypeCategory::Int | TypeCategory::Uint | TypeCategory::Enum)
                {
                    let r_inner = self.translate_expr(inner)?;
                    return Ok(format!("({r_inner} != 0)"));
                }
                if e_ti.category == TypeCategory::Bool && inner_ti.category == TypeCategory::Float {
                    let r_inner = self.translate_expr(inner)?;
                    return Ok(format!("({r_inner} != 0.0)"));
                }
                // A derived-to-base conversion of a pointer or reference: the
                // same object under a base's name, with the borrow it had.
                if matches!(e_ti.category, TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef)
                    && e_ti.category == inner_ti.category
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
                    if !r_inner.ends_with(&format!(".upcast::<{}>()", e_ti.nominal_ty)) {
                        self.upcasts.insert((inner_ti.nominal_ty.clone(), e_ti.nominal_ty.clone()));
                        return Ok(format!("{r_inner}.upcast::<{}>()", e_ti.nominal_ty));
                    }
                    return Ok(r_inner);
                }
                if e_ti.category == TypeCategory::Ptr
                    && matches!(inner.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR)
                {
                    return Ok(format!("CppPtr::<{}>::null()", e_ti.nominal_ty));
                }
                // A string literal decayed to a pointer: static storage, so
                // the pointer the thunk returns is `'static` (below).
                if e_ti.category == TypeCategory::Ptr && inner.kind() == K::STRING_LITERAL {
                    return self.emit_value_thunk(node, &e_ti);
                }
                if e_ti.category == TypeCategory::MutRef
                    && e_ti.pointee_ty.is_empty()
                    && matches!(inner.kind(), K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR)
                {
                    return Ok(format!("CppMut::<{}>::null()", e_ti.nominal_ty));
                }
                if !matches!(e_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord)
                    && matches!(inner_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord)
                {
                    return self.emit_value_thunk(node, &e_ti);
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
                            return self.emit_value_thunk(node, &e_ti);
                        }
                    }
                    let r_inner = self.translate_expr(inner)?;
                    let inner_clean = analyzer::strip_implicit(inner);
                    let as_const = if let Some(base) = r_inner.strip_suffix(".reborrow()") {
                        format!("{base}.as_ptr()")
                    } else if let Some(base) = r_inner.strip_suffix(".into_mut()") {
                        format!("{base}.into_ptr()")
                    } else if inner_clean.kind() == K::DECL_REF_EXPR
                        && inner_clean
                            .referenced()
                            .and_then(|rc| self.env.get(&rc.usr()))
                            .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                        && !self.in_return_expr
                    {
                        format!("{r_inner}.as_ptr()")
                    } else {
                        format!("{r_inner}.into_ptr()")
                    };
                    // `const Base* p = derived;`: one Clang cast adds the
                    // qualifier and names the base.
                    if !e_ti.nominal_ty.is_empty()
                        && e_ti.nominal_ty != inner_ti.nominal_ty
                        && !as_const.ends_with(&format!(".upcast::<{}>()", e_ti.nominal_ty))
                        && (inner_ti.base_nominals.contains(&e_ti.nominal_ty)
                            || (e_ti.pointee_ty.is_empty()
                                && (e_ti.nominal_ty == "CppType_void"
                                    || crate::kernel::is_c_mode())
                                && (!inner_ti.points_to_code
                                    || crate::kernel::is_c_mode())))
                    {
                        self.upcasts.insert((inner_ti.nominal_ty.clone(), e_ti.nominal_ty.clone()));
                        return Ok(format!("{as_const}.upcast::<{}>()", e_ti.nominal_ty));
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
                    TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) && inner_is_scalar
                    && e_ti.rust_scalar_ty != inner_ti.rust_scalar_ty
                {
                    let r_inner = self.translate_expr(inner)?;
                    if inner_ti.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                        return Ok(format!("({r_inner} as u8 as {})", e_ti.rust_scalar_ty));
                    }
                    return Ok(format!("({r_inner} as {})", e_ti.rust_scalar_ty));
                }
                if e_is_scalar != inner_is_scalar {
                    return self.emit_value_thunk(node, &e_ti);
                }
                return self.translate_expr(inner);
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if matches!(
            k,
            K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CSTYLE_CAST_EXPR
                | K::CXX_FUNCTIONAL_CAST_EXPR
        ) {
            let ch = expr_children(node);
            if ch.len() == 1 {
                let sub = ch[0];
                let sub_ti = classify_type(sub.ty())?;
                self.register_type(&sub_ti);
                if matches!(
                    e_ti.category,
                    TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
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
                        if sub_ti.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                            return Ok(format!("({r_sub} as u8 as {})", e_ti.rust_scalar_ty));
                        }
                        return Ok(format!("({r_sub} as {})", e_ti.rust_scalar_ty));
                    }
                    return Ok(r_sub);
                }
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::CXX_BOOL_LITERAL_EXPR {
            let toks = self.tu.tokens(node.extent());
            if let Some(first) = toks.first() {
                if first.spelling == "true" {
                    return Ok("true".to_string());
                }
                if first.spelling == "false" {
                    return Ok("false".to_string());
                }
            }
            if let Some(val) = node.evaluate() {
                return Ok(match val {
                    EvalVal::Int(v) => (v != 0).to_string(),
                    EvalVal::Uint(v) => (v != 0).to_string(),
                    EvalVal::Float(v) => (v != 0.0).to_string(),
                });
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if matches!(k, K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR) {
            if e_ti.category == TypeCategory::MutRef {
                return Ok(format!("CppMut::<{}>::null()", e_ti.nominal_ty));
            }
            if e_ti.category == TypeCategory::Ptr {
                return Ok(format!("CppPtr::<{}>::null()", e_ti.nominal_ty));
            }
            return Ok(format!("(0 as {})", e_ti.rust_scalar_ty));
        }

        if k == K::INIT_LIST_EXPR {
            let ch = expr_children(node);
            if ch.is_empty() {
                match e_ti.category {
                    TypeCategory::Bool => return Ok("false".to_string()),
                    TypeCategory::Int | TypeCategory::Uint => {
                        return Ok(format!("(0 as {})", e_ti.rust_scalar_ty));
                    }
                    TypeCategory::Float => {
                        return Ok(format!("(0.0 as {})", e_ti.rust_scalar_ty));
                    }
                    TypeCategory::Ptr if e_ti.pointee_ty.is_empty() => {
                        return Ok(format!("CppPtr::<{}>::null()", e_ti.nominal_ty));
                    }
                    TypeCategory::MutRef if e_ti.pointee_ty.is_empty() => {
                        return Ok(format!("CppMut::<{}>::null()", e_ti.nominal_ty));
                    }
                    _ => {}
                }
            } else if ch.len() == 1
                && matches!(
                    e_ti.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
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
                    return Ok(format!("({r_sub} as {})", e_ti.rust_scalar_ty));
                }
                return Ok(r_sub);
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::INTEGER_LITERAL {
            if !crate::kernel::is_c_mode() {
                let toks = self.tu.tokens(node.extent());
                if let Some(first) = toks.first() {
                    // C++14 digit separators become Rust's `_`.
                    let raw = first.spelling.trim_end_matches(['u', 'U', 'l', 'L']).replace('\'', "_");
                    if raw.starts_with(|c: char| c.is_ascii_digit()) {
                        return Ok(format!("{raw}{}", e_ti.rust_scalar_ty));
                    }
                }
            }
            if let Some(val) = node.evaluate() {
                return match val {
                    EvalVal::Int(v) => Ok(format!("({v} as {})", e_ti.rust_scalar_ty)),
                    EvalVal::Uint(v) => Ok(format!("({v}u64 as {})", e_ti.rust_scalar_ty)),
                    EvalVal::Float(_) => self.emit_value_thunk(node, &e_ti),
                };
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::FLOATING_LITERAL {
            let toks = self.tu.tokens(node.extent());
            if let Some(first) = toks.first() {
                let mut raw =
                    first.spelling.trim_end_matches(['f', 'F', 'l', 'L']).replace('\'', "_");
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
                    return Ok(format!("{raw}{}", e_ti.rust_scalar_ty));
                }
            }
            if let Some(EvalVal::Float(v)) = node.evaluate() {
                if v.is_finite() {
                    return Ok(format!("({v:?} as {})", e_ti.rust_scalar_ty));
                }
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::CXX_THIS_EXPR {
            if !self.env.contains_key("__this__") {
                return Err("CXX_THIS_EXPR in static function".to_string());
            }
            if self.in_return_expr {
                if e_ti.category == TypeCategory::MutRef {
                    return Ok(if self.sig.this_is_mut {
                        "__oxid_this.into_mut()".to_string()
                    } else {
                        "__oxid_this.reborrow()".to_string()
                    });
                }
                if e_ti.category == TypeCategory::Ptr {
                    return Ok(if self.sig.this_is_mut {
                        "__oxid_this.into_ptr()".to_string()
                    } else {
                        "__oxid_this.as_ptr()".to_string()
                    });
                }
            }
            if e_ti.category == TypeCategory::MutRef {
                return Ok("__oxid_this.reborrow()".to_string());
            }
            return Ok("__oxid_this.as_ptr()".to_string());
        }

        if k == K::DECL_REF_EXPR {
            let r = node
                .referenced()
                .ok_or_else(|| format!("Unresolved DECL_REF_EXPR: {}", node.spelling()))?;
            if r.kind() == K::ENUM_CONSTANT_DECL {
                return Ok(format!("({}i64 as {})", r.enum_value(), e_ti.rust_scalar_ty));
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
                    return self.emit_value_thunk(node, &e_ti);
                }
                return Ok(b.rust_name);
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
                return self.emit_value_thunk(node, &e_ti);
            }
            return Err(format!(
                "Reference to non-local symbol {} ({:?})",
                node.spelling(),
                r.kind()
            ));
        }

        if k == K::UNARY_OPERATOR {
            let ch = node.children();
            if ch.len() != 1 {
                return Err("Malformed UNARY_OPERATOR".to_string());
            }
            let sub = ch[0];
            let op = node.unary_operator_spelling();
            match op.as_str() {
                "!" => {
                    let cond = self.translate_bool_expr(sub)?;
                    if e_ti.category == TypeCategory::Bool {
                        return Ok(format!("(!{cond})"));
                    }
                    return Ok(format!("((!{cond}) as {})", e_ti.rust_scalar_ty));
                }
                "-" => {
                    let r_sub = self.translate_expr(sub)?;
                    if e_ti.category == TypeCategory::Uint {
                        return Ok(format!("({r_sub}).wrapping_neg()"));
                    }
                    return Ok(format!("(-{r_sub})"));
                }
                "+" => return self.translate_expr(sub),
                "~" => {
                    let r_sub = self.translate_expr(sub)?;
                    if let Ok(sub_ti) = classify_type(sub.ty()) {
                        if sub_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                            return Ok(format!("(!({r_sub} as {}))", e_ti.rust_scalar_ty));
                        }
                    }
                    return Ok(format!("(!{r_sub})"));
                }
                _ => return self.emit_value_thunk(node, &e_ti),
            }
        }

        if k == K::BINARY_OPERATOR {
            let ch = node.children();
            if ch.len() != 2 {
                return Err("Malformed BINARY_OPERATOR".to_string());
            }
            let (lhs, rhs) = (ch[0], ch[1]);
            let op = node.binary_operator_spelling();
            if op.is_empty() {
                return self.emit_value_thunk(node, &e_ti);
            }
            if matches!(op.as_str(), "&&" | "||") {
                let r_lhs = self.translate_bool_expr(lhs)?;
                let r_rhs = self.translate_bool_expr(rhs)?;
                if e_ti.category == TypeCategory::Bool {
                    return Ok(format!("({r_lhs} {op} {r_rhs})"));
                }
                return Ok(format!("(({r_lhs} {op} {r_rhs}) as {})", e_ti.rust_scalar_ty));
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
                        || (lhs_ti.category == TypeCategory::MutRef
                            && lhs_ti.pointee_ty.is_empty())));
                let rhs_ok = matches!(
                    rhs_ti.category,
                    TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum
                ) || (ptr_eq
                    && (rhs_ti.category == TypeCategory::Ptr
                        || (rhs_ti.category == TypeCategory::MutRef
                            && rhs_ti.pointee_ty.is_empty())));
                if lhs_ok && rhs_ok {
                    let lhs_is_ptr = lhs_ti.category == TypeCategory::Ptr
                        || (lhs_ti.category == TypeCategory::MutRef
                            && lhs_ti.pointee_ty.is_empty());
                    let rhs_is_ptr = rhs_ti.category == TypeCategory::Ptr
                        || (rhs_ti.category == TypeCategory::MutRef
                            && rhs_ti.pointee_ty.is_empty());
                    if ptr_eq && lhs_is_ptr != rhs_is_ptr {
                        let ptr_expr = if lhs_is_ptr {
                            self.translate_expr(lhs)?
                        } else {
                            self.translate_expr(rhs)?
                        };
                        let cmp_expr = if op == "==" {
                            format!("({ptr_expr}.is_null())")
                        } else {
                            format!("(!{ptr_expr}.is_null())")
                        };
                        if e_ti.category != TypeCategory::Bool {
                            return Ok(format!("({cmp_expr} as {})", e_ti.rust_scalar_ty));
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
                                r_lhs = format!("({r_lhs} as {})", e_ti.rust_scalar_ty);
                            }
                            r_rhs = format!("({r_rhs} as u32)");
                        } else if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
                            if rhs_ti.category == TypeCategory::Bool && lhs_ti.category == TypeCategory::Float {
                                r_rhs = format!("({r_rhs} as u8 as {})", lhs_ti.rust_scalar_ty);
                            } else if lhs_ti.category == TypeCategory::Bool && rhs_ti.category == TypeCategory::Float {
                                r_lhs = format!("({r_lhs} as u8 as {})", rhs_ti.rust_scalar_ty);
                            } else {
                                r_rhs = format!("({r_rhs} as {})", lhs_ti.rust_scalar_ty);
                            }
                        } else {
                            if lhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                                r_lhs = if lhs_ti.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                                    format!("({r_lhs} as u8 as {})", e_ti.rust_scalar_ty)
                                } else {
                                    format!("({r_lhs} as {})", e_ti.rust_scalar_ty)
                                };
                            }
                            if rhs_ti.rust_scalar_ty != e_ti.rust_scalar_ty {
                                r_rhs = if rhs_ti.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                                    format!("({r_rhs} as u8 as {})", e_ti.rust_scalar_ty)
                                } else {
                                    format!("({r_rhs} as {})", e_ti.rust_scalar_ty)
                                };
                            }
                        }
                    }
                    if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                        && e_ti.category != TypeCategory::Bool
                    {
                        return Ok(format!(
                            "(({r_lhs} {op} {r_rhs}) as {})",
                            e_ti.rust_scalar_ty
                        ));
                    }
                    return Ok(format!("({r_lhs} {op} {r_rhs})"));
                }
            }
            return self.emit_value_thunk(node, &e_ti);
        }

        if k == K::CONDITIONAL_OPERATOR {
            if matches!(e_ti.category, TypeCategory::Record | TypeCategory::ScopedRecord) {
                return self.emit_value_thunk(node, &e_ti);
            }
            let ch = node.children();
            if ch.len() != 3 {
                return Err("Malformed CONDITIONAL_OPERATOR".to_string());
            }
            let prev_ret = self.in_return_expr;
            self.in_return_expr = false;
            let r_cond_res = self.translate_bool_expr(ch[0]);
            self.in_return_expr = prev_ret;
            let r_cond = r_cond_res?;
            let mut r_then = self.translate_expr(ch[1])?;
            let mut r_else = self.translate_expr(ch[2])?;
            if matches!(
                e_ti.category,
                TypeCategory::Int
                    | TypeCategory::Uint
                    | TypeCategory::Float
                    | TypeCategory::Enum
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
                        r_then = if t1.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                            format!("({r_then} as u8 as {})", e_ti.rust_scalar_ty)
                        } else {
                            format!("({r_then} as {})", e_ti.rust_scalar_ty)
                        };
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
                        r_else = if t2.category == TypeCategory::Bool && e_ti.category == TypeCategory::Float {
                            format!("({r_else} as u8 as {})", e_ti.rust_scalar_ty)
                        } else {
                            format!("({r_else} as {})", e_ti.rust_scalar_ty)
                        };
                    }
                }
            }
            return Ok(format!("(if {r_cond} {{ {r_then} }} else {{ {r_else} }})"));
        }

        if k == K::CALL_EXPR {
            if self.is_math_builtin_call(node) {
                let arg = self.call_arguments(node)[0];
                let mut r_arg = self.translate_expr(arg)?;
                let arg_ti = classify_type(arg.ty())?;
                let r = node.referenced().unwrap();
                let m = math_builtin_method(&r.spelling()).unwrap();
                if e_ti.category == TypeCategory::Int && m == "abs" {
                    return Ok(format!("(({r_arg}) as {}).wrapping_abs()", e_ti.rust_scalar_ty));
                }
                if e_ti.category == TypeCategory::Uint && m == "abs" {
                    return Ok(format!("(({r_arg}) as {})", e_ti.rust_scalar_ty));
                }
                if e_ti.category == TypeCategory::Float {
                    if arg_ti.category == TypeCategory::Bool {
                        r_arg = format!("({r_arg} as u8)");
                    }
                    return Ok(format!("(({r_arg}) as {}).{m}()", e_ti.rust_scalar_ty));
                }
                return self.emit_value_thunk(node, &e_ti);
            }

            if self.is_direct_oxidized_call(node) {
                let r = node.referenced().unwrap();
                let target_sig = self.sig_by_usr[&r.usr()].clone();
                let mut r_args = Vec::new();
                if target_sig.has_this {
                    let (recv_raw, recv_nom) = self
                        .direct_oxidized_receiver_expr(node, &target_sig)
                        .ok_or_else(|| "Invalid direct oxidized receiver".to_string())?;
                    if self.in_local_ref_init {
                        let recv_base =
                            recv_raw.split('.').next().unwrap_or(&recv_raw).to_string();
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
                    let mut recv_wrapped = if let Some(recv_base) =
                        recv_raw.strip_suffix(".reborrow()").map(str::to_string)
                    {
                        self.wrap_with_same_type_aliases(
                            &recv_base,
                            &recv_nom,
                            recv_raw,
                        )
                    } else {
                        recv_raw
                    };
                    if !recv_nom.is_empty() && recv_nom != target_sig.this_nominal {
                        self.upcasts.insert((recv_nom, target_sig.this_nominal.clone()));
                        recv_wrapped = format!("{recv_wrapped}.upcast::<{}>()", target_sig.this_nominal);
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
                for (i, (arg_node, (_, param_ti))) in
                    raw_args.iter().zip(target_sig.param_infos.iter()).enumerate()
                {
                    // An argument the caller did not write is the callee
                    // declaration's default, an expression of its own.
                    let default_arg = (arg_node.kind() == K::UNEXPOSED_EXPR
                        && arg_node.children().is_empty()
                        && arg_node.extent().start_offset == arg_node.extent().end_offset)
                        .then(|| {
                            target_sig.cursor.canonical().arguments().get(i).and_then(|p| {
                                p.children()
                                    .into_iter()
                                    .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF) && !c.kind().is_attribute())
                                    .last()
                            })
                        })
                        .flatten();
                    let arg_clean = analyzer::strip_implicit(*arg_node);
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
                        (None, Some(ref_name)) => ref_name,
                        (None, None) => self.translate_expr(*arg_node)?,
                    };
                    if param_ti.category == TypeCategory::MutRef {
                        let base_arg = r_arg
                            .strip_suffix(".as_ptr()")
                            .or_else(|| r_arg.strip_suffix(".as_const()"))
                            .unwrap_or(&r_arg);
                        if base_arg.ends_with(".into_mut()") {
                            r_args.push(base_arg.to_string());
                        } else if let Some(rb_base) = base_arg.strip_suffix(".reborrow()") {
                            r_args.push(self.wrap_with_same_type_aliases(
                                rb_base,
                                &param_ti.nominal_ty,
                                base_arg.to_string(),
                            ));
                        } else {
                            let arg_clean = analyzer::strip_implicit(*arg_node);
                            let already_mut_rval = (self.is_direct_oxidized_call(arg_clean)
                                && arg_clean
                                    .referenced()
                                    .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                    .is_some_and(|tsig| {
                                        tsig.ret_info.category == TypeCategory::MutRef
                                    }))
                                || (base_arg.starts_with("CppMut::<")
                                    && base_arg.ends_with("::null()"))
                                || base_arg.ends_with(".as_mut()")
                                || (base_arg.contains("::call___oxid_thunk_")
                                    && classify_type(arg_node.ty())
                                        .is_ok_and(|t| t.category == TypeCategory::MutRef));
                            let is_mut_decl_in_ret = (self.in_return_expr
                                || crate::kernel::dealloc_arg_index(&r.spelling())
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
                                || (!base_arg.ends_with(".reborrow()")
                                    && !base_arg.ends_with(".into_mut()")
                                    && classify_type(arg_node.ty()).is_ok_and(|t| {
                                        matches!(
                                            t.category,
                                            TypeCategory::Record
                                                | TypeCategory::ScopedRecord
                                                | TypeCategory::RvalueRef
                                        )
                                    }));
                            if already_mut_rval {
                                r_args.push(base_arg.to_string());
                            } else if is_mut_decl_in_ret {
                                r_args.push(format!("{base_arg}.into_mut()"));
                            } else {
                                let reborrow_expr = if is_scoped_or_owned_decl {
                                    format!("{base_arg}.as_mut()")
                                } else {
                                    format!("{base_arg}.reborrow()")
                                };
                                r_args.push(self.wrap_with_same_type_aliases(
                                    base_arg,
                                    &param_ti.nominal_ty,
                                    reborrow_expr,
                                ));
                            }
                        }
                    } else if param_ti.category == TypeCategory::ConstRef {
                        let base_arg = r_arg
                            .strip_suffix(".as_ptr()")
                            .or_else(|| r_arg.strip_suffix(".reborrow()"))
                            .unwrap_or(&r_arg);
                        if base_arg.ends_with(".as_const()")
                            || base_arg.ends_with(".into_const()")
                            || base_arg.ends_with(".as_ref()")
                        {
                            r_args.push(base_arg.to_string());
                        } else {
                            let arg_clean = analyzer::strip_implicit(*arg_node);
                            let decl_cat = (arg_clean.kind() == K::DECL_REF_EXPR)
                                .then(|| arg_clean.referenced())
                                .flatten()
                                .and_then(|rc| self.env.get(&rc.usr()))
                                .map(|b| b.type_info.category);
                            if decl_cat == Some(TypeCategory::MutRef) {
                                r_args.push(format!("{base_arg}.as_const()"));
                            } else if matches!(
                                decl_cat,
                                Some(
                                    TypeCategory::ScopedRecord
                                        | TypeCategory::Record
                                        | TypeCategory::RvalueRef
                                )
                            ) {
                                r_args.push(format!("{base_arg}.as_ref()"));
                            } else {
                                r_args.push(r_arg);
                            }
                        }
                    } else if param_ti.category == TypeCategory::Ptr {
                        if r_arg.ends_with(".into_ptr()") || r_arg.ends_with(".as_ptr()") {
                            r_args.push(r_arg);
                        } else {
                            let arg_clean = analyzer::strip_implicit(*arg_node);
                            if self.is_direct_oxidized_call(arg_clean)
                                && arg_clean
                                    .referenced()
                                    .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                    .is_some_and(|tsig| {
                                        tsig.ret_info.category == TypeCategory::MutRef
                                    })
                            {
                                r_args.push(format!("{r_arg}.into_ptr()"));
                            } else if arg_clean.kind() == K::DECL_REF_EXPR
                                && arg_clean
                                    .referenced()
                                    .and_then(|rc| self.env.get(&rc.usr()))
                                    .is_some_and(|b| b.type_info.category == TypeCategory::MutRef)
                            {
                                if self.in_return_expr {
                                    r_args.push(format!("{r_arg}.into_ptr()"));
                                } else {
                                    r_args.push(format!("{r_arg}.as_ptr()"));
                                }
                            } else {
                                r_args.push(r_arg);
                            }
                        }
                    } else if crate::kernel::is_c_mode()
                        && matches!(
                            param_ti.category,
                            TypeCategory::Int
                                | TypeCategory::Uint
                                | TypeCategory::Float
                                | TypeCategory::Enum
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
                                r_args.push(format!("({r_arg} as {})", param_ti.rust_scalar_ty));
                            } else {
                                r_args.push(r_arg);
                            }
                        } else {
                            r_args.push(r_arg);
                        }
                    } else {
                        r_args.push(r_arg);
                    }
                    if matches!(
                        param_ti.category,
                        TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                    ) && !param_ti.nominal_ty.is_empty()
                        && default_arg.is_none()
                    {
                        let arg_nom_bases: Option<(String, BTreeSet<String>, bool)> =
                            if arg_clean.kind() == K::DECL_REF_EXPR
                                && !r_args
                                    .last()
                                    .is_some_and(|s| s.contains("::call___oxid_thunk_"))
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
                                        classify_type(arg_node.ty()).ok().map(|t| {
                                            (t.nominal_ty, t.base_nominals, t.points_to_code)
                                        })
                                    })
                            } else if arg_clean.kind() == K::CXX_THIS_EXPR {
                                Some((
                                    self.sig.this_nominal.clone(),
                                    self.sig.this_base_nominals.clone(),
                                    false,
                                ))
                            } else if self.is_direct_oxidized_call(arg_clean) {
                                arg_clean
                                    .referenced()
                                    .and_then(|rc| self.sig_by_usr.get(&rc.usr()))
                                    .map(|s| {
                                        (
                                            s.ret_info.nominal_ty.clone(),
                                            s.ret_info.base_nominals.clone(),
                                            s.ret_info.points_to_code,
                                        )
                                    })
                            } else {
                                classify_type(arg_node.ty()).ok().map(|t| {
                                    (t.nominal_ty, t.base_nominals, t.points_to_code)
                                })
                            };
                        if let Some((arg_nom, arg_bases, pts_code)) = arg_nom_bases {
                            if !arg_nom.is_empty()
                                && arg_nom != param_ti.nominal_ty
                                && !r_args.last().is_some_and(|s| {
                                    s.ends_with(&format!(".upcast::<{}>()", param_ti.nominal_ty))
                                })
                                && (arg_bases.contains(&param_ti.nominal_ty)
                                    || (param_ti.pointee_ty.is_empty()
                                        && ((matches!(
                                            param_ti.category,
                                            TypeCategory::Ptr | TypeCategory::MutRef
                                        )
                                            && param_ti.nominal_ty == "CppType_void"
                                            && (!pts_code || crate::kernel::is_c_mode()))
                                            || (crate::kernel::is_c_mode()
                                                && matches!(
                                                    param_ti.category,
                                                    TypeCategory::Ptr | TypeCategory::MutRef
                                                )))))
                            {
                                self.upcasts.insert((arg_nom, param_ti.nominal_ty.clone()));
                                if let Some(last) = r_args.last_mut() {
                                    *last = format!("{last}.upcast::<{}>()", param_ti.nominal_ty);
                                }
                            }
                        }
                    }
                }
                // A callee that requires a lock held receives the caller's
                // guard of it, for the call's duration. The guard is of a
                // lock member of `this`; a callee on another object needs
                // that object's lock, which no guard here is.
                let num_val_args = raw_args.len();
                for lock in &target_sig.locks_required {
                    let same_this = !target_sig.has_this
                        || r_args.first().is_some_and(|r| r.starts_with("__oxid_this"));
                    if !same_this {
                        return Err(format!(
                            "thread_safety:call_requires_lock_of_other_object:{}:{lock}",
                            target_sig.qname
                        ));
                    }
                    let Some((_, guard)) =
                        self.lock_guards.iter().rev().find(|(l, g)| l == lock && !g.is_empty())
                    else {
                        return Err(format!(
                            "thread_safety:call_without_required_lock:{}:{lock}",
                            target_sig.qname
                        ));
                    };
                    analyzer::note_assumption(format!("check:lock_passed({}:{lock})", target_sig.qname));
                    r_args.push(format!("{guard}.held_section()"));
                }
                if target_sig.has_this && target_sig.this_is_mut && num_val_args > 0 {
                    let recv_base = r_args[0].split('.').next().unwrap_or("");
                    let mut bindings = Vec::new();
                    let mut call_args = vec![r_args[0].clone()];
                    for (idx, a) in r_args[1..=num_val_args].iter().enumerate() {
                        let param_ti = &target_sig.param_infos[idx].1;
                        let is_owned_val = !matches!(
                            param_ti.category,
                            TypeCategory::MutRef
                                | TypeCategory::ConstRef
                                | TypeCategory::Ptr
                                | TypeCategory::ScopedRecord
                        ) && param_ti.pointee_ty.is_empty()
                            && !param_ti.is_borrowed_view
                            && !a.contains("__oxid_guard_tmp")
                            && !recv_base.is_empty()
                            && a.contains(recv_base);
                        if is_owned_val {
                            let tmp = format!("__oxid_arg_{idx}");
                            bindings.push(format!("let {tmp} = {a};"));
                            call_args.push(tmp);
                        } else {
                            call_args.push(a.clone());
                        }
                    }
                    if !bindings.is_empty() {
                        call_args.extend(r_args[1 + num_val_args..].iter().cloned());
                        return Ok(format!(
                            "{{ {} {}({}) }}",
                            bindings.join(" "),
                            target_sig.rust_symbol,
                            call_args.join(", ")
                        ));
                    }
                }
                return Ok(format!("{}({})", target_sig.rust_symbol, r_args.join(", ")));
            }

            return self.emit_value_thunk(node, &e_ti);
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

    fn is_do_while_zero(&self, stmt: Cursor<'tu>) -> bool {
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

    fn stmt_expr_needs_block_lowering(&self, node: Cursor<'tu>) -> bool {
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

    fn translate_stmt_expr_stmt(
        &mut self,
        node: Cursor<'tu>,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        let pad = "    ".repeat(indent);
        let Some(comp) = node.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) else {
            return Err("Malformed STMT_EXPR".to_string());
        };
        let outer: HashSet<String> = self.env.keys().cloned().collect();
        let lock_guards_at_entry = self.lock_guards.len();
        let prev_goto_targets = std::mem::take(&mut self.goto_targets);
        let prev_bwd_flags = std::mem::take(&mut self.bwd_jump_flags);
        let prev_hoisted = std::mem::take(&mut self.hoisted_vars);
        let prev_labeled_depth = std::mem::replace(&mut self.labeled_block_depth, 0);
        let body_res = self.translate_compound(comp, indent + 1);
        self.labeled_block_depth = prev_labeled_depth;
        self.hoisted_vars = prev_hoisted;
        self.bwd_jump_flags = prev_bwd_flags;
        self.goto_targets = prev_goto_targets;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        let mut out = vec![format!("{pad}{{")];
        out.extend(body_res?);
        out.push(format!("{pad}}}"));
        Ok(out)
    }

    fn translate_stmt_expr_expr(
        &mut self,
        node: Cursor<'tu>,
        e_ti: &TypeInfo,
    ) -> Result<String, String> {
        if e_ti.category == TypeCategory::Void {
            let lines = self.translate_stmt_expr_stmt(node, 1)?;
            return Ok(lines.join("\n"));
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
        let res: Result<String, String> = (|| {
            let mut lines = vec!["{".to_string()];
            for &s in prefix_stmts {
                lines.extend(self.translate_stmt(s, 2)?);
            }
            let tail = if e_ti.category == TypeCategory::Bool {
                self.translate_bool_expr(last_stmt)?
            } else {
                self.translate_expr(last_stmt)?
            };
            lines.push(format!("        {tail}"));
            lines.push("    }".to_string());
            Ok(lines.join("\n"))
        })();
        self.labeled_block_depth = prev_labeled_depth;
        self.goto_targets = prev_goto_targets;
        self.lock_guards.truncate(lock_guards_at_entry);
        self.env.retain(|u, _| outer.contains(u));
        self.aliased_ref_binding_usrs.retain(|u| outer.contains(u));
        res
    }

    fn refs_stmt_expr_local(&self, root: Cursor<'tu>, sub: Cursor<'tu>) -> bool {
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

    fn has_external_call_outside(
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

    fn proper_subtree_has_external_call(&self, node: Cursor<'tu>) -> bool {
        let nk = node.key();
        node.walk().into_iter().any(|c| {
            c.key() != nk
                && c.kind() == K::CALL_EXPR
                && analyzer::classify_call(c, self.sig.owner, self.fx).is_some()
        })
    }

    fn call_ref_return_type_info(n: Cursor<'_>) -> Option<TypeInfo> {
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

    fn find_lifted_subexprs(
        &self,
        root: Cursor<'tu>,
    ) -> (Vec<Cursor<'tu>>, HashSet<CursorKey>) {
        let mut lifted = Vec::new();
        let mut lifted_keys = HashSet::new();
        self.visit_lifted(root, root, &mut lifted, &mut lifted_keys);
        (lifted, lifted_keys)
    }

    fn standalone_lambda_is_handed(&self, lam: Cursor<'tu>) -> bool {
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

    fn visit_lifted(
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

    fn extract_direct_alias_source(&self, mut expr: Cursor<'tu>) -> Option<String> {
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

    fn call_duplicate_mut_sources(&self, call_node: Cursor<'tu>) -> Vec<String> {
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
    fn bounded_bind_keys(&self, expr: Cursor<'tu>) -> Vec<CursorKey> {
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

    fn build_thunk_components(&mut self, expr: Cursor<'tu>) -> Result<Vec<ThunkParam>, String> {
        // Inside a bind's own thunk the enclosing call has set the keys.
        let keys = if self.binds_in_progress.is_empty() {
            self.bounded_bind_keys(expr)
        } else {
            Vec::new()
        };
        analyzer::set_bounded_bind_calls(&keys);
        let result = self.build_thunk_components_inner(expr);
        analyzer::clear_bounded_bind_calls(&keys);
        result
    }

    fn tracked_member_base_usr(&self, member_ref: Cursor<'tu>) -> Option<String> {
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

    fn check_other_guarded_field(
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
        let enclosing_lam = {
            let mut anc = analyzer::parent_of(&self.parents, n);
            let mut found = None;
            while let Some(a) = anc {
                if a.kind() == K::LAMBDA_EXPR {
                    found = Some(a);
                    break;
                }
                if a.key() == expr.key() {
                    break;
                }
                anc = analyzer::parent_of(&self.parents, a);
            }
            found
        };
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
        if self.lock_untracked.contains(&lock) || self.lock_untracked.contains(&lock_key) {
            return Err(format!("thread_safety:lock_state_not_tracked:{fname}"));
        }
        let Some((_, guard)) = self
            .lock_guards
            .iter()
            .rev()
            .find(|(l, _)| *l == lock_key)
            .filter(|(_, g)| !g.is_empty())
        else {
            return Err(format!("thread_safety:guarded_field_without_lock:{fname}"));
        };
        analyzer::note_assumption(format!("lock_held:{lock}"));
        if !self.lock_guards_for_result.contains(guard) {
            self.lock_guards_for_result.push(guard.clone());
        }
        Ok(())
    }

    /// The `rust::lock` field named in `expr` (a guard or release local's
    /// initializer, or a constructor call): the bare field name on `this`,
    /// or `<base_usr>::<field>` on a tracked local or parameter.
    fn lock_field_named_by(&self, expr: Cursor<'tu>) -> Option<String> {
        expr.walk().into_iter().find_map(|n| {
            if n.kind() != K::MEMBER_REF_EXPR {
                return None;
            }
            if let Some(f) = analyzer::own_field_ref(n, self.sig.owner)
                .or_else(|| {
                    n.referenced()
                        .filter(|r| r.kind() == K::FIELD_DECL && n.children().is_empty())
                })
                .filter(|f| analyzer::type_has_attr(f.ty(), "rust::lock"))
            {
                return Some(f.spelling());
            }
            let f = n
                .referenced()
                .filter(|r| r.kind() == K::FIELD_DECL && analyzer::type_has_attr(r.ty(), "rust::lock"))?;
            let base_usr = self.tracked_member_base_usr(n)?;
            Some(format!("{base_usr}::{}", f.spelling()))
        })
    }

    /// A `rust::lock_guard` constructed over a lock the caller says it
    /// already holds (`AutoLock(lock, AlreadyAcquired)`): a tag type nested
    /// in the guard class as a second argument. The guard then asserts
    /// rather than acquires, and the holding is a precondition this
    /// function does not establish.
    fn is_guard_over_acquired_lock(call: Cursor<'tu>) -> bool {
        let Some(ctor) = call.referenced() else {
            return false;
        };
        let cls = analyzer::owning_class(ctor);
        if ctor.kind() != K::CONSTRUCTOR || !analyzer::decl_has_attr(cls, "rust::lock_guard") {
            return false;
        }
        analyzer::call_args(call).into_iter().skip(1).any(|a| {
            analyzer::type_decl(analyzer::strip_ref(a.ty()).canonical())
                .and_then(|d| d.semantic_parent())
                .zip(cls)
                .is_some_and(|(p, c)| p.usr() == c.usr())
        })
    }

    /// `call` yields access that lasts only to the end of the full
    /// expression: a member of a `rust::guard` object that is a prvalue
    /// (`box_.BorrowMut().get()`, the guard's `operator->` inside
    /// `box_->Read()`), or any member of a `rust::weak` value (`weak.get()`,
    /// `weak->`, `*weak`: the pointee is resolved for this use and nothing
    /// pins it afterwards; a raw pointer copied out has lost the check).
    fn is_guard_temporary_call(call: Cursor<'tu>) -> bool {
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
    fn weak_resolution_across_call(&self, expr: Cursor<'tu>) -> Option<String> {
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
    fn expr_is_pure_read_projection(expr: Cursor<'tu>, lifted_keys: &HashSet<CursorKey>) -> bool {
        let mut stack = vec![expr];
        while let Some(n) = stack.pop() {
            if n.key() != expr.key() && lifted_keys.contains(&n.key()) {
                continue;
            }
            match n.kind() {
                K::LAMBDA_EXPR => continue,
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

    fn is_pure_read_projection_callee(callee: Cursor<'tu>) -> bool {
        let cls = analyzer::owning_class(callee);
        let name = callee.spelling();
        if callee.kind() == K::CONSTRUCTOR {
            return analyzer::decl_has_attr(cls, "gsl::Pointer")
                || analyzer::decl_has_attr(cls, "rust::raw_ptr")
                || analyzer::decl_has_attr(cls, "rust::weak");
        }
        if matches!(callee.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION)
            && !callee.is_static_method()
        {
            let trusted_container = callee.is_in_system_header()
                || cls.is_some_and(|c| c.is_in_system_header())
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
                    cn.ends_with("map") || cn.ends_with("Map")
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

    fn build_thunk_components_inner(&mut self, expr: Cursor<'tu>) -> Result<Vec<ThunkParam>, String> {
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
                &|u| env.contains_key(u),
            )
        };

        let mut used_bindings: Vec<(LocalBinding, String)> = Vec::new();
        let mut seen_usrs: HashSet<String> = HashSet::new();
        let mut mutated_binding_usrs: HashSet<String> = HashSet::new();
        let mut borrowed_scalar_usrs: HashSet<String> = HashSet::new();
        let mut duplicate_call_sources: HashSet<String> = HashSet::new();
        let mut needs_this = false;
        let mut has_external_call = false;
        let mut has_self_mut_call = false;
        let mut has_scott_meyers_mut = false;
        let mut accessed_fields: BTreeMap<String, (bool, bool, bool)> = BTreeMap::new();
        let mut accessed_ptr_fields: HashSet<String> = HashSet::new();
        let mut scalar_fields: HashSet<String> = HashSet::new();

        let mut has_lifted_field_ref = false;
        // `GUARDED_BY` fields read while their non-reentrant lock is held:
        // no caller code can reassign them during an external call, since
        // doing so needs the same lock.
        let mut lock_held_fields: HashSet<String> = HashSet::new();
        let mut result_checks: Vec<String> = Vec::new();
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
                let mut rust_expr = rust_expr_res?;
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
                        ti.rust_type_with_lt("'_").replace('"', "'"),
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
                (ti, rust_expr)
            } else if self.is_direct_oxidized_call(sub_node) {
                let mut ti = classify_type(sub_node.ty())?;
                if let Some(r) = sub_node.referenced() {
                    if let Some(tsig) = self.sig_by_usr.get(&r.usr()) {
                        ti = tsig.ret_info.clone();
                    }
                }
                self.register_type(&ti);
                let rust_expr = self.translate_expr(sub_node)?;
                (ti, rust_expr)
            } else if let Some(mut ti) = Self::call_ref_return_type_info(sub_node) {
                // A reference read through a guard temporary is consumed
                // within this full expression, where the guard is alive;
                // the cell behind it cannot be reset by the consumer.
                let through_guard = sub_node
                    .walk()
                    .into_iter()
                    .any(|n| n.kind() == K::CALL_EXPR && Self::is_guard_temporary_call(n));
                has_lifted_field_ref |= !through_guard;
                if !(sub_mutated && ti.category == TypeCategory::MutRef) {
                    ti.category = TypeCategory::ConstRef;
                }
                self.register_type(&ti);
                let prev_ref_init = self.in_local_ref_init;
                let prev_lifted = self.in_lifted_sub;
                let prev_guard_init = self.in_guard_local_init;
                self.in_local_ref_init = true;
                self.in_lifted_sub = true;
                self.in_guard_local_init = prev_guard_init || through_guard;
                let rust_expr_res = self.emit_value_thunk(sub_node, &ti);
                self.in_guard_local_init = prev_guard_init;
                self.in_lifted_sub = prev_lifted;
                self.in_local_ref_init = prev_ref_init;
                (ti, rust_expr_res?)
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
                let rust_expr = self.translate_expr(sub_node)?;
                (ti, rust_expr)
            };
            let sub_usr = format!("__lifted_sub_{idx}");
            if sub_mutated {
                mutated_binding_usrs.insert(sub_usr.clone());
            }
            used_bindings.push((
                LocalBinding {
                    rust_name: sub_rust.clone(),
                    type_info: sub_ti,
                    is_this: false,
                    usr: sub_usr,
                },
                sub_rust,
            ));
        }

        for n in expr.walk() {
            let access = match n.kind() {
                K::CALL_EXPR => analyzer::shared_owner_mutable_access(n),
                K::MEMBER_REF_EXPR => analyzer::shared_owner_field_write(n, &self.parents),
                _ => None,
            };
            if let Some(access) = access {
                let under_lock = self.lock_guards.iter().any(|(_, g)| !g.is_empty());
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
                    has_external_call = true;
                    if kind == "self_mut" {
                        has_self_mut_call = true;
                    }
                }
                for dup_src in self.call_duplicate_mut_sources(n) {
                    duplicate_call_sources.insert(dup_src.clone());
                    if dup_src == "__this__" {
                        has_self_mut_call = true;
                        needs_this = true;
                    } else {
                        mutated_binding_usrs.insert(dup_src);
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
                        result_checks.push(format!("require_send_value::<{shadow}>();"));
                    }
                }
            }
            if n.kind() == K::STMT_EXPR {
                let mut local_scalar_usrs: HashSet<String> = HashSet::new();
                for inner in walk_without_lambda_bodies(n) {
                    if inner.kind() == K::VAR_DECL
                        && inner.storage_class() != StorageClass::STATIC
                        && !inner.is_thread_local()
                        && !self.env.contains_key(&inner.usr())
                    {
                        let ck = inner.ty().canonical().kind();
                        if matches!(
                            ck,
                            TK::RECORD
                                | TK::CONSTANTARRAY
                                | TK::VARIABLEARRAY
                                | TK::INCOMPLETEARRAY
                        ) && !analyzer::is_non_owning_type(inner.ty())
                        {
                            self.saw_guard_temporary = true;
                        } else if !matches!(ck, TK::POINTER | TK::NULLPTR) {
                            local_scalar_usrs.insert(inner.usr());
                        } else {
                            let du = inner.usr();
                            if walk_without_lambda_bodies(n).into_iter().any(|rn| {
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
                    && walk_without_lambda_bodies(n).into_iter().any(|rn| {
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
            if n.kind() == K::CXX_CONST_CAST_EXPR {
                match self.check_scott_meyers_const_cast(n)? {
                    None => {}
                    Some(true) => {
                        needs_this = true;
                        has_self_mut_call = true;
                        has_scott_meyers_mut = true;
                    }
                    Some(false) => {
                        result_checks.push("require_const_cast_mutable::<()>();".to_string());
                    }
                }
            }
            if n.kind() == K::CXX_THIS_EXPR {
                needs_this = true;
            } else if n.kind() == K::MEMBER_REF_EXPR && self.sig.has_this {
                if let Some(f) = analyzer::own_field_ref(n, self.sig.owner) {
                    needs_this = true;
                    let fname = f.spelling();
                    if let Some(lock) = analyzer::guarded_by_lock(f) {
                        let enclosing_lam = {
                            let mut anc = analyzer::parent_of(&self.parents, n);
                            let mut found = None;
                            while let Some(a) = anc {
                                if a.kind() == K::LAMBDA_EXPR {
                                    found = Some(a);
                                    break;
                                }
                                if a.key() == expr.key() {
                                    break;
                                }
                                anc = analyzer::parent_of(&self.parents, a);
                            }
                            found
                        };
                        if let Some(lam) = enclosing_lam {
                            if self.translated_lambdas.contains(&lam.key()) {
                                if self.lambda_runs_synchronously_on_caller(lam) {
                                    if let Some((_, guard)) = self
                                        .lock_guards
                                        .iter()
                                        .rev()
                                        .find(|(l, _)| *l == lock)
                                        .filter(|(_, g)| !g.is_empty())
                                    {
                                        lock_held_fields.insert(fname.clone());
                                        if !self.lock_guards_for_result.contains(guard) {
                                            self.lock_guards_for_result.push(guard.clone());
                                        }
                                    }
                                }
                            } else {
                                if !self.lambda_runs_synchronously_on_caller(lam) {
                                    return Err(format!(
                                        "thread_safety:guarded_field_without_lock:{fname}"
                                    ));
                                }
                                if self.lock_untracked.contains(&lock) {
                                    return Err(format!(
                                        "thread_safety:lock_state_not_tracked:{fname}"
                                    ));
                                }
                                let Some((_, guard)) = self
                                    .lock_guards
                                    .iter()
                                    .rev()
                                    .find(|(l, _)| *l == lock)
                                    .filter(|(_, g)| !g.is_empty())
                                else {
                                    return Err(format!(
                                        "thread_safety:guarded_field_without_lock:{fname}"
                                    ));
                                };
                                analyzer::note_assumption(format!("lock_held:{lock}"));
                                lock_held_fields.insert(fname.clone());
                                if !self.lock_guards_for_result.contains(guard) {
                                    self.lock_guards_for_result.push(guard.clone());
                                }
                            }
                        } else if matches!(self.fn_cursor.kind(), K::CONSTRUCTOR | K::DESTRUCTOR) {
                            analyzer::note_assumption("lock_exclusive:ctor_dtor");
                            lock_held_fields.insert(fname.clone());
                        } else {
                            if self.lock_untracked.contains(&lock) {
                                return Err(format!(
                                    "thread_safety:lock_state_not_tracked:{fname}"
                                ));
                            }
                            let Some((_, guard)) = self
                                .lock_guards
                                .iter()
                                .rev()
                                .find(|(l, _)| *l == lock)
                                .filter(|(_, g)| !g.is_empty())
                            else {
                                return Err(format!(
                                    "thread_safety:guarded_field_without_lock:{fname}"
                                ));
                            };
                            analyzer::note_assumption(format!("lock_held:{lock}"));
                            lock_held_fields.insert(fname.clone());
                            if !self.lock_guards_for_result.contains(guard) {
                                self.lock_guards_for_result.push(guard.clone());
                            }
                        }
                    }
                    let (mutate, reassign, deref) = analyzer::field_use(n, f, &self.parents);
                    let is_ptr_slot =
                        analyzer::non_owning_ptr(f) || analyzer::is_unique_ptr_type(f.ty());
                    if is_ptr_slot {
                        accessed_ptr_fields.insert(fname.clone());
                    }
                    let fk = f.ty().canonical().kind();
                    if (2..=23).contains(&fk.0) || fk == TK::ENUM {
                        scalar_fields.insert(fname.clone());
                    }
                    let entry = accessed_fields
                        .entry(fname)
                        .or_insert((false, false, false));
                    entry.0 |= mutate;
                    entry.1 |= reassign;
                    entry.2 |= deref;
                } else {
                    let mc = n.children();
                    let is_member = n.referenced().is_some_and(|r| {
                        (r.kind() == K::CXX_METHOD && !r.is_static_method())
                            || r.kind() == K::FIELD_DECL
                    });
                    if mc.is_empty() && is_member {
                        needs_this = true;
                    } else if let Some(&mc0) = mc.first() {
                        if analyzer::strip_implicit(mc0).kind() == K::CXX_THIS_EXPR {
                            needs_this = true;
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
                        if seen_usrs.insert(u.clone()) {
                            used_bindings.push((b.clone(), b.rust_name.clone()));
                        }
                        let by_ref = analyzer::strip_up(&self.parents, n)
                            .filter(|l| l.kind() == K::LAMBDA_EXPR)
                            .is_some_and(|l| analyzer::lambda_captures_decl_by_ref(l, r));
                        if by_ref && !analyzer::is_const_type(r.ty()) {
                            mutated_binding_usrs.insert(u.clone());
                            borrowed_scalar_usrs.insert(u);
                        }
                    }
                }
            } else if n.kind() == K::DECL_REF_EXPR {
                if let Some(r) = n.referenced() {
                    let u = r.usr();
                    if let Some(b) = self.env.get(&u) {
                        if seen_usrs.insert(u.clone()) {
                            used_bindings.push((b.clone(), b.rust_name.clone()));
                        }
                        let is_borrowed_scalar_here =
                            analyzer::scalar_decl_ref_is_borrowed(n, &self.parents)
                                || ((self.in_local_ref_init || self.in_return_expr)
                                    && analyzer::strip_implicit(expr).key() == n.key());
                        let enclosing_lam = {
                            let mut anc = analyzer::parent_of(&self.parents, n);
                            let mut found = None;
                            while let Some(a) = anc {
                                if a.kind() == K::LAMBDA_EXPR {
                                    found = Some(a);
                                    break;
                                }
                                if a.key() == expr.key() {
                                    break;
                                }
                                anc = analyzer::parent_of(&self.parents, a);
                            }
                            found
                        };
                        let captured_mut_by_ref = enclosing_lam.is_some_and(|lam| {
                            analyzer::lambda_captures_decl_by_ref(lam, r)
                                && !analyzer::is_const_type(r.ty())
                        });
                        if is_borrowed_scalar_here || captured_mut_by_ref {
                            borrowed_scalar_usrs.insert(u.clone());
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
                            || (self.in_mut_ret_thunk
                                && !b.type_info.is_cpp_const_ref
                                && (!is_scalar_cat || is_borrowed_scalar_here));
                        if let Some(up) = analyzer::strip_up(&self.parents, n) {
                            if up.kind() == K::MEMBER_REF_EXPR {
                                if let Some(m) = up.referenced() {
                                    if self
                                        .sig_by_usr
                                        .get(&m.usr())
                                        .is_some_and(|msig| msig.this_is_mut)
                                    {
                                        decl_mutated = true;
                                    }
                                }
                            }
                        }
                        if decl_mutated {
                            mutated_binding_usrs.insert(u);
                        }
                    } else if analyzer::is_nonlocal_var_decl(r)
                        && !r.is_thread_local()
                        && !analyzer::is_safe_static_var(r)
                    {
                        let (mentions_local, acc, is_local_static) =
                            if let Some(&(ml, la)) = self.local_static_info.get(&u) {
                                (ml, la, true)
                            } else if r
                                .semantic_parent()
                                .is_some_and(|p| analyzer::is_func_kind(p.kind()))
                            {
                                (
                                    false,
                                    analyzer::var_static_access_in_scope(
                                        self.fn_cursor,
                                        Some(self.fn_cursor),
                                        r,
                                    ),
                                    true,
                                )
                            } else {
                                (
                                    false,
                                    self.tu_static_access
                                        .get(&u)
                                        .copied()
                                        .unwrap_or(analyzer::StaticAccess::Uncertain),
                                    false,
                                )
                            };
                        let returns_mut_from_static = self.sig.ret_info.category
                            == TypeCategory::MutRef
                            && Self::expr_projects_from_decl(self.fn_cursor, expr, &u)
                            && (self.in_return_expr
                                || Self::fn_returns_projection_from_decl(self.fn_cursor, &u));
                        let r_in_main_cc = r
                            .location()
                            .file
                            .as_deref()
                            .map(analyzer::lex_normpath)
                            .as_deref()
                            == Some(self.abs_path);
                        if returns_mut_from_static {
                            result_checks
                                .push("require_const_cast_mutable::<()>();".to_string());
                        } else if !is_local_static
                            && !analyzer::is_const_type(r.ty())
                            && (!r.is_tu_local_linkage() || !r_in_main_cc)
                        {
                            return Err(format!(
                                "external_mutable_static:{}",
                                r.spelling()
                            ));
                        } else if matches!(
                            acc,
                            analyzer::StaticAccess::SlotMutable
                                | analyzer::StaticAccess::PointeeMutable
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
                                    analyzer::note_assumption(format!(
                                        "sync_static:{}",
                                        r.spelling()
                                    ));
                                }
                                analyzer::StaticSyncCheck::NotSync => {
                                    result_checks
                                        .push("require_sync_value::<*mut ()>();".to_string());
                                }
                                analyzer::StaticSyncCheck::Undecided => {
                                    return Err(format!(
                                        "unverified_sync_static:{}",
                                        r.spelling()
                                    ));
                                }
                            }
                        } else {
                            return Err(format!("uncertain_static_access:{}", r.spelling()));
                        }
                    }
                }
            }
        }

        let had_aliased_local_ref = self.has_aliased_local_ref;
        let prev_aliased_usrs = self.aliased_ref_binding_usrs.clone();

        if self.in_local_ref_init {
            if needs_this && !self.in_guard_local_init {
                self.borrowed_source_rust_names.insert("__oxid_this".to_string());
            }
            for (b, _) in &used_bindings {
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
                && !accessed_fields.is_empty()
                && accessed_ptr_fields.is_empty()
                && accessed_fields.keys().all(|f| {
                    !self.sig.mutated_fields.contains(f)
                        && !self.sig.reassigned_fields.contains(f)
                });
            if !is_pure_readonly_own_field_ref {
                if needs_this && !self.in_guard_local_init {
                    self.has_aliased_local_ref = true;
                }
                if self.in_interior_ref_init {
                    for (b, _) in &used_bindings {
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

        if has_external_call && (had_aliased_local_ref || !prev_aliased_usrs.is_empty()) {
            for u in &prev_aliased_usrs {
                if let Some(b) = self.env.get(u) {
                    if seen_usrs.insert(u.clone()) {
                        used_bindings.push((b.clone(), b.rust_name.clone()));
                    }
                    if matches!(
                        b.type_info.category,
                        TypeCategory::MutRef | TypeCategory::ScopedRecord
                    ) {
                        mutated_binding_usrs.insert(u.clone());
                    }
                }
            }
        }

        let has_delete_this_hazard = expr.kind() == K::CXX_DELETE_EXPR && needs_this;
        let has_escape_hazard = self.sig.has_this && escaping.contains("__this__");
        let has_call_on_reassigned_field = has_external_call
            && accessed_fields.iter().any(|(f, &(mutate, reassign, _))| {
                !scalar_fields.contains(f)
                    && self.sig.reassigned_fields.contains(f)
                    && !lock_held_fields.contains(f)
                    && ((accessed_ptr_fields.contains(f) && !reassign) || (!mutate && !reassign))
            });
        let has_unverified_rawptr = accessed_fields
            .iter()
            .any(|(fname, (_, _, deref))| *deref && self.sig.unverified_rawptr_fields.contains(fname));
        for (fname, (_, _, deref)) in &accessed_fields {
            if let (true, Some(basis)) = (*deref, self.sig.rawptr_field_basis.get(fname)) {
                analyzer::note_assumption(*basis);
            }
        }

        let has_active_this_borrow = had_aliased_local_ref
            || self.borrowed_source_rust_names.contains("__oxid_this")
            || has_lifted_field_ref;
        let ext_call_mutates_this = has_self_mut_call
            || (has_external_call
                && has_active_this_borrow
                && (!self.sig.mutated_fields.is_empty()
                    || !self.sig.reassigned_fields.is_empty()
                    || had_aliased_local_ref
                    || has_lifted_field_ref));

        if self.sig.has_this
            && (needs_this
                || ext_call_mutates_this
                || has_delete_this_hazard
                || has_escape_hazard
                || has_call_on_reassigned_field
                || has_unverified_rawptr)
        {
            if let Some(this_b) = self.env.get("__this__") {
                // Lifted sub-expressions returning owned values evaluate before
                // the exclusive `this` borrow so their temporary borrows end first.
                let pos = used_bindings
                    .iter()
                    .position(|(b, _)| {
                        !(b.usr.starts_with("__lifted_sub_")
                            && !matches!(
                                b.type_info.category,
                                TypeCategory::Ptr | TypeCategory::ConstRef | TypeCategory::MutRef
                            ))
                    })
                    .unwrap_or(used_bindings.len());
                used_bindings.insert(pos, (this_b.clone(), "__oxid_this".to_string()));
            }
        }

        let any_field_mutated = accessed_fields.values().any(|&(m, r, _)| m || r);
        let is_pure_read_projection = self.in_local_ref_init
            && Self::expr_is_pure_read_projection(expr, &lifted_keys);
        let mut_ret_mutates_this = self.in_mut_ret_thunk
            && (any_field_mutated
                || has_scott_meyers_mut
                || !self.in_local_ref_init
                || accessed_ptr_fields.is_empty());

        let mut thunk_params = Vec::new();

        for (b, r_arg) in used_bindings {
            let idx = thunk_params.len();
            let ti = &b.type_info;
            if b.is_this {
                if has_delete_this_hazard {
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppOwned<{}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.into_raw()"),
                        caller_rust_expr: "__oxid_this.reborrow()".to_string(),
                    });
                } else if has_escape_hazard {
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppMut<'static, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.raw()"),
                        caller_rust_expr: "__oxid_this.reborrow()".to_string(),
                    });
                } else if has_call_on_reassigned_field {
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppRef<'a{idx}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.raw()"),
                        caller_rust_expr: "__oxid_this.as_const()".to_string(),
                    });
                    let idx2 = thunk_params.len();
                    if self.sig.this_is_mut {
                        let reborrow_expr = self.wrap_with_same_type_aliases(
                            "__oxid_this",
                            &self.sig.this_nominal,
                            "__oxid_this.reborrow()".to_string(),
                        );
                        thunk_params.push(ThunkParam {
                            extern_rust_ty: "usize".to_string(),
                            wrapper_rust_ty: format!("CppMut<'a{idx2}, {}>", self.sig.this_nominal),
                            wrapper_to_raw: format!("p{idx2}.raw()"),
                            caller_rust_expr: reborrow_expr,
                        });
                    } else {
                        thunk_params.push(Self::reentrant_const_this_param(idx2, &self.sig.this_nominal));
                    }
                } else if !self.sig.this_is_mut
                    && ext_call_mutates_this
                    && !any_field_mutated
                    && !mut_ret_mutates_this
                {
                    thunk_params.push(Self::reentrant_const_this_param(idx, &self.sig.this_nominal));
                } else if self.in_local_ref_init
                    && !mut_ret_mutates_this
                    && !(self.in_guard_local_init && any_field_mutated)
                    && ((!any_field_mutated && !ext_call_mutates_this) || is_pure_read_projection)
                {
                    let caller_expr = if self.in_return_expr {
                        "__oxid_this.as_const()".to_string()
                    } else {
                        "__oxid_this.borrow_const()".to_string()
                    };
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppRef<'a{idx}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.raw()"),
                        caller_rust_expr: caller_expr,
                    });
                } else if self.in_lock_guard_init
                    && !self.sig.this_is_mut
                    && any_field_mutated
                    && !ext_call_mutates_this
                    && !mut_ret_mutates_this
                    && accessed_fields.iter().filter(|(_, (m, r, _))| *m || *r).all(|(fname, _)| {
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
                } else if any_field_mutated || ext_call_mutates_this || mut_ret_mutates_this {
                    let caller_expr = if self.in_return_expr && self.sig.this_is_mut {
                        "__oxid_this.into_mut()".to_string()
                    } else {
                        self.wrap_with_same_type_aliases(
                            "__oxid_this",
                            &self.sig.this_nominal,
                            "__oxid_this.reborrow()".to_string(),
                        )
                    };
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppMut<'a{idx}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.raw()"),
                        caller_rust_expr: caller_expr,
                    });
                } else {
                    let caller_expr = if self.in_return_expr && self.sig.this_is_mut {
                        "__oxid_this.into_const()".to_string()
                    } else {
                        "__oxid_this.as_const()".to_string()
                    };
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppRef<'a{idx}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx}.raw()"),
                        caller_rust_expr: caller_expr,
                    });
                }

                if duplicate_call_sources.contains("__this__") {
                    let idx_d = thunk_params.len();
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppMut<'a{idx_d}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx_d}.raw()"),
                        caller_rust_expr: "__oxid_this.reborrow()".to_string(),
                    });
                }

                if has_unverified_rawptr {
                    let idx_u = thunk_params.len();
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: "usize".to_string(),
                        wrapper_rust_ty: format!("CppPtr<'a{idx_u}, {}>", self.sig.this_nominal),
                        wrapper_to_raw: format!("p{idx_u}.raw()"),
                        caller_rust_expr: "__oxid_this.unverified_rawptr()".to_string(),
                    });
                }
            } else {
                let is_mutated_binding = !b.usr.is_empty() && mutated_binding_usrs.contains(&b.usr);
                let is_borrowed_scalar = !b.usr.is_empty()
                    && !b.usr.starts_with("__lifted_sub_")
                    && borrowed_scalar_usrs.contains(&b.usr);
                let is_invalidated_alias =
                    has_external_call && !b.usr.is_empty() && prev_aliased_usrs.contains(&b.usr);
                let is_escaping = !b.usr.is_empty() && escaping.contains(&b.usr);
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
                        let is_local_scalar =
                            !b.usr.is_empty() && !b.usr.starts_with("__lifted_sub_");
                        if is_local_scalar && is_mutated_binding {
                            (
                                format!("&'a{idx} mut {}", ti.rust_scalar_ty),
                                format!("*p{idx}"),
                                format!("&mut {r_arg}"),
                            )
                        } else if is_local_scalar && is_borrowed_scalar {
                            (
                                format!("&'a{idx} {}", ti.rust_scalar_ty),
                                format!("*p{idx}"),
                                format!("&{r_arg}"),
                            )
                        } else {
                            (
                                ti.rust_scalar_ty.clone(),
                                format!("p{idx}"),
                                r_arg,
                            )
                        }
                    }
                    TypeCategory::Ptr => {
                        if is_mutated_binding {
                            let reborrow_expr = format!("{r_arg}.reborrow()");
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                self.wrap_with_same_type_aliases(
                                    &b.rust_name,
                                    &ti.nominal_ty,
                                    reborrow_expr,
                                ),
                            )
                        } else if is_invalidated_alias {
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.borrow_exclusive()"),
                            )
                        } else if self.in_local_ref_init {
                            let const_expr = if self.in_return_expr {
                                format!("{r_arg}.as_const()")
                            } else {
                                format!("{r_arg}.borrow_const()")
                            };
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                const_expr,
                            )
                        } else {
                            (
                                format!("CppPtr<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                r_arg,
                            )
                        }
                    }
                    TypeCategory::ConstRef => {
                        if is_mutated_binding {
                            let reborrow_expr = format!("{r_arg}.reborrow()");
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                self.wrap_with_same_type_aliases(
                                    &b.rust_name,
                                    &ti.nominal_ty,
                                    reborrow_expr,
                                ),
                            )
                        } else if is_invalidated_alias {
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.borrow_exclusive()"),
                            )
                        } else {
                            let const_expr = if self.in_local_ref_init && !self.in_return_expr {
                                format!("{r_arg}.borrow_const()")
                            } else {
                                format!("{r_arg}.as_const()")
                            };
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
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
                            || (self.in_local_ref_init && is_pure_read_projection))
                            && !self.in_mut_ret_thunk
                            && !is_lifted_rval
                            && !is_deallocated
                        {
                            let caller_expr = if self.in_return_expr && is_mut_binding {
                                format!("{r_arg}.into_const()")
                            } else {
                                format!("{r_arg}.as_const()")
                            };
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                caller_expr,
                            )
                        } else if is_lifted_rval {
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                r_arg,
                            )
                        } else if (self.in_return_expr || is_deallocated) && is_mut_binding {
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.into_mut()"),
                            )
                        } else {
                            let reborrow_expr = format!("{r_arg}.reborrow()");
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                self.wrap_with_same_type_aliases(
                                    &b.rust_name,
                                    &ti.nominal_ty,
                                    reborrow_expr,
                                ),
                            )
                        }
                    }
                    TypeCategory::RvalueRef | TypeCategory::Record | TypeCategory::ScopedRecord
                        if ti.bound_captures.is_some() && b.usr.starts_with("__lifted_sub_") =>
                    {
                        (ti.rust_type_with_lt(""), format!("p{idx}.into_raw()"), r_arg)
                    }
                    TypeCategory::RvalueRef | TypeCategory::Record => {
                        if expr_moves_usr(expr, &b.usr) {
                            (
                                format!("CppOwned<{}>", ti.nominal_ty),
                                format!("p{idx}.into_raw()"),
                                r_arg,
                            )
                        } else if is_mutated_binding
                            && !(self.in_local_ref_init
                                && !self.in_mut_ret_thunk
                                && is_pure_read_projection)
                        {
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.as_mut()"),
                            )
                        } else {
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.as_ref()"),
                            )
                        }
                    }
                    TypeCategory::ScopedRecord => {
                        if expr_moves_usr(expr, &b.usr) && !ti.is_borrowed_view {
                            (
                                format!("CppOwned<{}>", ti.nominal_ty),
                                format!("p{idx}.into_raw()"),
                                format!("{r_arg}.into_owned()"),
                            )
                        } else if ti.is_borrowed_view
                            && (!is_mutated_binding
                                || (self.in_local_ref_init && is_pure_read_projection)
                                || self.in_return_expr)
                        {
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.view_ref()"),
                            )
                        } else if is_mutated_binding
                            && !(self.in_local_ref_init
                                && !self.in_mut_ret_thunk
                                && is_pure_read_projection)
                        {
                            (
                                format!("CppMut<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.as_mut()"),
                            )
                        } else {
                            (
                                format!("CppRef<'a{idx}, {}>", ti.nominal_ty),
                                format!("p{idx}.raw()"),
                                format!("{r_arg}.as_ref()"),
                            )
                        }
                    }
                    TypeCategory::Void => ("()".to_string(), "()".to_string(), r_arg),
                };

                thunk_params.push(ThunkParam {
                    extern_rust_ty: ti.rust_scalar_ty.clone(),
                    wrapper_rust_ty,
                    wrapper_to_raw,
                    caller_rust_expr,
                });

                if !b.usr.is_empty() && duplicate_call_sources.contains(&b.usr) {
                    let idx_d = thunk_params.len();
                    let (dup_wrap_ty, dup_to_raw, dup_caller_expr) = match ti.category {
                        TypeCategory::Bool
                        | TypeCategory::Int
                        | TypeCategory::Uint
                        | TypeCategory::Float
                        | TypeCategory::Enum => (
                            format!("&'a{idx_d} mut {}", ti.rust_scalar_ty),
                            format!("*p{idx_d}"),
                            format!("&mut {}", b.rust_name),
                        ),
                        TypeCategory::ScopedRecord
                        | TypeCategory::Record
                        | TypeCategory::RvalueRef => (
                            format!("CppMut<'a{idx_d}, {}>", ti.nominal_ty),
                            format!("p{idx_d}.raw()"),
                            format!("{}.as_mut()", b.rust_name),
                        ),
                        _ => (
                            format!("CppMut<'a{idx_d}, {}>", ti.nominal_ty),
                            format!("p{idx_d}.raw()"),
                            format!("{}.reborrow()", b.rust_name),
                        ),
                    };
                    thunk_params.push(ThunkParam {
                        extern_rust_ty: ti.rust_scalar_ty.clone(),
                        wrapper_rust_ty: dup_wrap_ty,
                        wrapper_to_raw: dup_to_raw,
                        caller_rust_expr: dup_caller_expr,
                    });
                }
            }
        }

        self.thunk_result_checks = result_checks;
        Ok(thunk_params)
    }

    /// Prefixes the result checks collected for the thunk just built.
    fn with_result_checks(&mut self, call: String) -> String {
        let checks = std::mem::take(&mut self.thunk_result_checks);
        if checks.is_empty() {
            call
        } else {
            format!("{{ {} {call} }}", checks.join(" "))
        }
    }

    fn emit_value_thunk(&mut self, expr: Cursor<'tu>, ret_ti: &TypeInfo) -> Result<String, String> {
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
        let prev_mut_ret = self.in_mut_ret_thunk;
        self.in_mut_ret_thunk = ret_ti.category == TypeCategory::MutRef;
        let prev_guard_temp = self.saw_guard_temporary;
        self.saw_guard_temporary = false;
        let prev_lock_guards = std::mem::take(&mut self.lock_guards_for_result);
        let params = self.build_thunk_components(expr);
        let saw_guard_temporary = self.saw_guard_temporary;
        self.saw_guard_temporary = prev_guard_temp;
        let lock_guards_for_result =
            std::mem::replace(&mut self.lock_guards_for_result, prev_lock_guards);
        self.in_mut_ret_thunk = prev_mut_ret;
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
            for guard in lock_guards_for_result {
                let idx = params.len();
                params.push(ThunkParam {
                    extern_rust_ty: "usize".to_string(),
                    wrapper_rust_ty: format!("CppRef<'a{idx}, CppLockHeld>"),
                    wrapper_to_raw: format!("p{idx}.raw()"),
                    caller_rust_expr: format!("{guard}.lock_held()"),
                });
            }
        }
        if saw_guard_temporary && !self.in_lifted_sub && lt_result {
            // The result borrows a guard that dies with this expression:
            // a block-scoped stand-in makes `rustc` say so (E0597) at the
            // first use of the result outside it.
            let idx = params.len();
            params.push(ThunkParam {
                extern_rust_ty: "usize".to_string(),
                wrapper_rust_ty: format!("CppMut<'a{idx}, CppGuardTemporary>"),
                wrapper_to_raw: format!("p{idx}.raw()"),
                caller_rust_expr: "{ let mut __oxid_guard_tmp = CppGuardTemporary; __oxid_guard_tmp.borrow_mut() }".to_string(),
            });
        }
        let thunk_idx = self.next_thunk_idx();
        let thunk_name = format!("__oxid_thunk_{}_{thunk_idx}", self.mod_prefix);

        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();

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
        let mut params_carry_ret_lt = false;

        for (i, p) in params.iter().enumerate() {
            extern_p.push(format!("p{i}: {}", p.extern_rust_ty));
            let w_ty = if tie_params_to_ret {
                p.wrapper_rust_ty.replace(&format!("'a{i}"), "'a_ret")
            } else {
                p.wrapper_rust_ty.clone()
            };
            if w_ty.contains(&format!("'a{i}")) {
                lts.push(format!("'a{i}"));
            } else if w_ty.contains("'a_ret") {
                params_carry_ret_lt = true;
                if !lts.iter().any(|x| x == "'a_ret") {
                    lts.push("'a_ret".to_string());
                }
            }
            wrapper_p.push(format!("p{i}: {w_ty}"));
            forward_p.push(p.wrapper_to_raw.clone());
            if i > 0
                && crate::kernel::is_c_mode()
                && !w_ty.contains('\'')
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

        if is_lt_ret && !lts.iter().any(|x| x == "'a_ret") {
            lts.push("'a_ret".to_string());
        }
        let ret_lt = "'a_ret";
        let lt_decl = if lts.is_empty() { String::new() } else { format!("<{}>", lts.join(", ")) };

        let raw_call = format!("unsafe {{ {thunk_name}({}) }}", forward_p.join(", "));
        let (extern_ret_part, wrapper_ret_part, wrapper_ret_expr) = match ret_ti.category {
            _ if ret_ti.bound_captures.is_some() => (
                " -> usize".to_string(),
                format!(" -> {}", ret_ti.rust_type_with_lt("")),
                format!("unsafe {{ CppBound::from_raw({thunk_name}({})) }}", forward_p.join(", ")),
            ),
            TypeCategory::Void if analyzer::expr_diverges(expr) => (
                " -> !".to_string(),
                " -> !".to_string(),
                raw_call,
            ),
            TypeCategory::Void => (
                String::new(),
                String::new(),
                format!("{raw_call};"),
            ),
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float => (
                format!(" -> {}", ret_ti.rust_scalar_ty),
                format!(" -> {}", ret_ti.rust_scalar_ty),
                raw_call,
            ),
            TypeCategory::Enum => (
                " -> i32".to_string(),
                " -> i32".to_string(),
                raw_call,
            ),
            TypeCategory::Ptr => (
                " -> usize".to_string(),
                format!(" -> CppPtr<{ret_lt}, {}>", ret_ti.nominal_ty),
                format!("unsafe {{ CppPtr::from_raw({thunk_name}({})) }}", forward_p.join(", ")),
            ),
            TypeCategory::ConstRef => (
                " -> usize".to_string(),
                format!(" -> CppRef<{ret_lt}, {}>", ret_ti.nominal_ty),
                format!("unsafe {{ CppRef::from_raw({thunk_name}({})) }}", forward_p.join(", ")),
            ),
            TypeCategory::MutRef => (
                " -> usize".to_string(),
                format!(" -> CppMut<{ret_lt}, {}>", ret_ti.nominal_ty),
                format!("unsafe {{ CppMut::from_raw({thunk_name}({})) }}", forward_p.join(", ")),
            ),
            TypeCategory::Record if self_contained_rec => (
                " -> usize".to_string(),
                format!(" -> CppOwned<{}>", ret_ti.nominal_ty),
                format!("unsafe {{ CppOwned::from_raw({thunk_name}({})) }}", forward_p.join(", ")),
            ),
            TypeCategory::ScopedRecord | TypeCategory::Record => (
                " -> usize".to_string(),
                format!(" -> CppScopedRecord<{ret_lt}, {}>", ret_ti.nominal_ty),
                format!(
                    "unsafe {{ CppScopedRecord::from_raw({thunk_name}({})) }}",
                    forward_p.join(", ")
                ),
            ),
            other => return Err(format!("Unexpected return category {other:?}")),
        };

        self.extern_decls
            .push(format!("        fn {thunk_name}({}){extern_ret_part};", extern_p.join(", ")));

        let wrapper_lines = vec![
            format!(
                "    pub fn call_{thunk_name}{lt_decl}({}){wrapper_ret_part} {{",
                wrapper_p.join(", ")
            ),
            format!("        {wrapper_ret_expr}"),
            "    }".to_string(),
        ];
        self.safe_wrappers.push(wrapper_lines.join("\n"));

        // A lifetime no parameter pins would be inferred freely (and could
        // satisfy `'static`); pin it to the function's scope.
        let turbofish = if is_lt_ret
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
            let args: Vec<&str> = lts
                .iter()
                .map(|lt| if lt == "'a_ret" { ret_pin } else { "_" })
                .collect();
            format!("::<{}>", args.join(", "))
        } else {
            String::new()
        };
        Ok(self.with_result_checks(format!(
            "super::{}_ffi::call_{thunk_name}{turbofish}({})",
            self.module_name,
            caller_p.join(", ")
        )))
    }

    fn emit_record_out_thunk(
        &mut self,
        expr: Cursor<'tu>,
        out_rust_var: &str,
    ) -> Result<String, String> {
        let is_borrowed_ret = self.sig.ret_info.is_borrowed_view;
        let prev_ret = self.in_return_expr;
        let prev_guard_temp = self.saw_guard_temporary;
        if is_borrowed_ret {
            self.in_return_expr = true;
            self.saw_guard_temporary = false;
        }
        let prev_lock_guards = std::mem::take(&mut self.lock_guards_for_result);
        let params_res = self.build_thunk_components(expr);
        let saw_guard_temporary = self.saw_guard_temporary;
        self.saw_guard_temporary = prev_guard_temp;
        self.in_return_expr = prev_ret;
        let lock_guards_for_result =
            std::mem::replace(&mut self.lock_guards_for_result, prev_lock_guards);
        let mut params = params_res?;
        if is_borrowed_ret {
            for guard in lock_guards_for_result {
                let idx = params.len();
                params.push(ThunkParam {
                    extern_rust_ty: "usize".to_string(),
                    wrapper_rust_ty: format!("CppRef<'a{idx}, CppLockHeld>"),
                    wrapper_to_raw: format!("p{idx}.raw()"),
                    caller_rust_expr: format!("{guard}.lock_held()"),
                });
            }
            if saw_guard_temporary && !self.in_lifted_sub {
                let idx = params.len();
                params.push(ThunkParam {
                    extern_rust_ty: "usize".to_string(),
                    wrapper_rust_ty: format!("CppMut<'a{idx}, CppGuardTemporary>"),
                    wrapper_to_raw: format!("p{idx}.raw()"),
                    caller_rust_expr:
                        "{ let mut __oxid_guard_tmp = CppGuardTemporary; __oxid_guard_tmp.borrow_mut() }"
                            .to_string(),
                });
            }
        }
        let thunk_idx = self.next_thunk_idx();
        let thunk_name = format!("__oxid_thunk_{}_{thunk_idx}", self.mod_prefix);
        let out_idx = params.len();
        let ret_nom = self.sig.ret_info.nominal_ty.clone();
        let out_lt = if is_borrowed_ret {
            "'a_out".to_string()
        } else {
            format!("'a{out_idx}")
        };
        params.push(ThunkParam {
            extern_rust_ty: "usize".to_string(),
            wrapper_rust_ty: format!("CppUninitSlot<{out_lt}, {ret_nom}>"),
            wrapper_to_raw: format!("p{out_idx}.into_raw()"),
            caller_rust_expr: out_rust_var.to_string(),
        });

        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();

        for (i, p) in params.iter().enumerate() {
            extern_p.push(format!("p{i}: {}", p.extern_rust_ty));
            let w_ty = if is_borrowed_ret && i < out_idx {
                p.wrapper_rust_ty.replace(&format!("'a{i}"), "'a_out")
            } else {
                p.wrapper_rust_ty.clone()
            };
            if w_ty.contains("'a_out") {
                if !lts.iter().any(|x| x == "'a_out") {
                    lts.push("'a_out".to_string());
                }
            } else if w_ty.contains(&format!("'a{i}")) {
                lts.push(format!("'a{i}"));
            }
            wrapper_p.push(format!("p{i}: {w_ty}"));
            forward_p.push(p.wrapper_to_raw.clone());
            if i > 0
                && crate::kernel::is_c_mode()
                && !w_ty.contains('\'')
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
        push_bound_capture_lt(&mut lts, &params);
        let lt_decl = if lts.is_empty() { String::new() } else { format!("<{}>", lts.join(", ")) };

        self.extern_decls
            .push(format!("        fn {thunk_name}({});", extern_p.join(", ")));
        let wrapper_lines = vec![
            format!("    pub fn call_{thunk_name}{lt_decl}({}) {{", wrapper_p.join(", ")),
            format!("        unsafe {{ {thunk_name}({}) }}", forward_p.join(", ")),
            "    }".to_string(),
        ];
        self.safe_wrappers.push(wrapper_lines.join("\n"));

        Ok(self.with_result_checks(format!(
            "super::{}_ffi::call_{thunk_name}({})",
            self.module_name,
            caller_p.join(", ")
        )))
    }

    fn emit_local_record_init_thunk(
        &mut self,
        decl: Cursor<'tu>,
        v_ti: &TypeInfo,
        slot_name: &str,
        is_non_owning_record: bool,
    ) -> Result<String, String> {
        let inits = expr_children(decl);
        let init_node = if inits.len() == 1 { inits[0] } else { decl };
        self.emit_record_slot_init_from_expr(init_node, v_ti, slot_name, is_non_owning_record)
    }

    fn emit_record_slot_init_from_expr(
        &mut self,
        init_node: Cursor<'tu>,
        v_ti: &TypeInfo,
        slot_name: &str,
        is_non_owning_record: bool,
    ) -> Result<String, String> {
        let prev_ref_init = self.in_local_ref_init;
        if is_non_owning_record {
            self.in_local_ref_init = true;
        }
        let params_res = self.build_thunk_components(init_node);
        self.in_local_ref_init = prev_ref_init;
        let mut params = params_res?;
        // A `rust::lock_release` local suspends its guard's section for its
        // own scope: it holds the guard's `CppLockHeld` exclusively, and
        // nothing else of the frame.
        let mut release_param_idx = None;
        if let Some(guard) = self.releasing_lock_guard.take() {
            let idx = params.len();
            release_param_idx = Some(idx);
            params.push(ThunkParam {
                extern_rust_ty: "usize".to_string(),
                wrapper_rust_ty: format!("CppMut<'a{idx}, CppLockHeld>"),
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
            extern_rust_ty: "usize".to_string(),
            wrapper_rust_ty: format!("CppSlotBorrow<'a{slot_idx}, {rec_nom}>"),
            wrapper_to_raw: format!("p{slot_idx}.raw()"),
            caller_rust_expr: format!("{slot_name}.borrow_slot()"),
        });

        let mut extern_p = Vec::new();
        let mut wrapper_p = Vec::new();
        let mut forward_p = Vec::new();
        let mut caller_p = Vec::new();
        let mut lts = Vec::new();
        let mut has_borrow_lt = false;

        for (i, p) in params.iter().enumerate() {
            extern_p.push(format!("p{i}: {}", p.extern_rust_ty));
            let w_ty = if (is_non_owning_record && i < slot_idx) || release_param_idx == Some(i) {
                p.wrapper_rust_ty.replace(&format!("'a{i}"), "'a_borrow")
            } else {
                p.wrapper_rust_ty.clone()
            };
            if w_ty.contains("'a_borrow") {
                if !has_borrow_lt {
                    has_borrow_lt = true;
                    lts.push("'a_borrow".to_string());
                }
            } else if w_ty.contains(&format!("'a{i}")) {
                lts.push(format!("'a{i}"));
            }
            wrapper_p.push(format!("p{i}: {w_ty}"));
            forward_p.push(p.wrapper_to_raw.clone());
            if i > 0
                && crate::kernel::is_c_mode()
                && !w_ty.contains('\'')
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
        push_bound_capture_lt(&mut lts, &params);
        let lt_decl = if lts.is_empty() { String::new() } else { format!("<{}>", lts.join(", ")) };
        let scoped_rec_lt = if has_borrow_lt {
            "'a_borrow".to_string()
        } else {
            format!("'a{slot_idx}")
        };

        self.extern_decls
            .push(format!("        fn {thunk_name}({}) -> usize;", extern_p.join(", ")));
        self.extern_decls
            .push(format!("        fn {drop_thunk_name}(__oxid_slot: usize);"));
        let wrapper_lines = vec![
            format!(
                "    pub fn call_{thunk_name}{lt_decl}({}) -> (CppSlotDropGuard<'a{slot_idx}, {rec_nom}>, CppScopedRecord<{scoped_rec_lt}, {rec_nom}>) {{",
                wrapper_p.join(", ")
            ),
            format!(
                "        unsafe {{ let __slot_raw = p{slot_idx}.raw(); let __ptr_raw = {thunk_name}({}); (CppSlotDropGuard::from_raw(__slot_raw, {drop_thunk_name}), CppScopedRecord::from_raw(__ptr_raw)) }}",
                forward_p.join(", ")
            ),
            "    }".to_string(),
        ];
        self.safe_wrappers.push(wrapper_lines.join("\n"));

        Ok(self.with_result_checks(format!(
            "super::{}_ffi::call_{thunk_name}({})",
            self.module_name,
            caller_p.join(", ")
        )))
    }
}

pub fn emit_oxid_runtime_mod() -> String {
    r#"pub mod oxid_runtime {
    use core::marker::PhantomData;

    /// `Derived: CppUpcast<Base>` is written by the translator for each
    /// derived-to-base conversion Clang checked, and is what `upcast` asks.
    pub trait CppUpcast<Base> {}
    impl<T> CppUpcast<T> for T {}

    /// What `CppPtr::reborrow` and `CppPtr::into_mut` ask of the pointee:
    /// a `CppPtr` is the shared view a const method's `T*` result is, and
    /// no type implements this, so a mutation through such a view is a
    /// rustc rejection that names it (`mutation_through_const_view`).
    pub trait CppMutableThroughConstView {}

    #[repr(transparent)]
    pub struct CppPtr<'a, T>(usize, PhantomData<&'a T>);
    impl<'a, T> Copy for CppPtr<'a, T> {}
    impl<'a, T> Clone for CppPtr<'a, T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }
    impl<'a, 'b, T, U> PartialEq<CppPtr<'b, U>> for CppPtr<'a, T> {
        #[inline]
        fn eq(&self, other: &CppPtr<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, T> Eq for CppPtr<'a, T> {}
    impl<'a, T> CppPtr<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppPtr(raw, PhantomData) }
        #[inline]
        pub fn null() -> Self { CppPtr(0, PhantomData) }
        #[inline]
        pub fn raw(self) -> usize { self.0 }
        #[inline]
        pub fn is_null(self) -> bool { self.0 == 0 }
        #[inline]
        pub fn as_const(self) -> CppRef<'a, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_exclusive(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn upcast<U>(self) -> CppPtr<'a, U> where T: CppUpcast<U> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'a, T> where T: CppMutableThroughConstView { CppMut(self.0, PhantomData) }
        #[inline]
        pub fn into_mut(self) -> CppMut<'a, T> where T: CppMutableThroughConstView { CppMut(self.0, PhantomData) }
        #[inline]
        pub fn as_ptr(self) -> CppPtr<'a, T> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn into_ptr(self) -> CppPtr<'a, T> { self }
    }

    #[repr(transparent)]
    pub struct CppRef<'a, T>(usize, PhantomData<&'a T>);
    impl<'a, T> Copy for CppRef<'a, T> {}
    impl<'a, T> Clone for CppRef<'a, T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }
    impl<'a, T> CppRef<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppRef(raw, PhantomData) }
        #[inline]
        pub fn raw(self) -> usize { self.0 }
        #[inline]
        pub fn as_const(self) -> CppRef<'a, T> { self }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn borrow_exclusive(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> { self }
        #[inline]
        pub fn upcast<U>(self) -> CppRef<'a, U> where T: CppUpcast<U> { CppRef(self.0, PhantomData) }
        /// A shared reference reborrows as shared. Passing the result where a
        /// `CppMut` is required is the const-correctness verdict (E0308
        /// `expected CppMut, found CppRef`).
        #[inline]
        pub fn reborrow(&mut self) -> CppRef<'_, T> { CppRef(self.0, PhantomData) }
        #[inline]
        pub fn as_ptr(self) -> CppPtr<'a, T> { CppPtr(self.0, PhantomData) }
        #[inline]
        pub fn unverified_rawptr(&self) -> CppUnverifiedPtr<T> {
            CppUnverifiedPtr(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppMut<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, 'b, T, U> PartialEq<CppPtr<'b, U>> for CppMut<'a, T> {
        #[inline]
        fn eq(&self, other: &CppPtr<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, 'b, T, U> PartialEq<CppMut<'b, U>> for CppPtr<'a, T> {
        #[inline]
        fn eq(&self, other: &CppMut<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, 'b, T, U> PartialEq<CppMut<'b, U>> for CppMut<'a, T> {
        #[inline]
        fn eq(&self, other: &CppMut<'b, U>) -> bool {
            self.0 == other.0
        }
    }
    impl<'a, T> Eq for CppMut<'a, T> {}
    impl<'a, T> CppMut<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppMut(raw, PhantomData) }
        #[inline]
        pub fn null() -> Self { CppMut(0, PhantomData) }
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
        #[inline]
        pub fn is_null(&self) -> bool { self.0 == 0 }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn into_mut(self) -> CppMut<'a, T> {
            self
        }
        #[inline]
        pub fn upcast<U>(self) -> CppMut<'a, U> where T: CppUpcast<U> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn as_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn borrow_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn into_const(self) -> CppRef<'a, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_ptr(&self) -> CppPtr<'_, T> {
            CppPtr(self.0, PhantomData)
        }
        #[inline]
        pub fn into_ptr(self) -> CppPtr<'a, T> {
            CppPtr(self.0, PhantomData)
        }
        #[inline]
        pub fn unverified_rawptr(&self) -> CppUnverifiedPtr<T> {
            CppUnverifiedPtr(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppOwned<T>(usize, PhantomData<T>);
    impl<T> CppOwned<T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppOwned(raw, PhantomData) }
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
        #[inline]
        pub fn as_ref(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppUninitSlot<'a, T>(usize, PhantomData<fn(&'a mut T) -> &'a mut T>);
    impl<'a, T> CppUninitSlot<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppUninitSlot(raw, PhantomData) }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
    }

    #[repr(transparent)]
    pub struct CppLocalSlot<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, T> CppLocalSlot<'a, T> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppLocalSlot(raw, PhantomData) }
        #[inline]
        pub fn borrow_slot(&mut self) -> CppSlotBorrow<'_, T> {
            CppSlotBorrow(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppSlotBorrow<'a, T>(usize, PhantomData<&'a mut T>);
    impl<'a, T> CppSlotBorrow<'a, T> {
        #[inline]
        pub fn raw(&self) -> usize { self.0 }
    }

    pub struct CppSlotDropGuard<'a, T> {
        slot: usize,
        drop_fn: unsafe extern "C" fn(usize),
        _marker: PhantomData<&'a mut T>,
    }
    impl<'a, T> CppSlotDropGuard<'a, T> {
        #[inline]
        pub unsafe fn from_raw(
            slot: usize,
            drop_fn: unsafe extern "C" fn(usize),
        ) -> Self {
            CppSlotDropGuard { slot, drop_fn, _marker: PhantomData }
        }
    }
    impl<'a, T> Drop for CppSlotDropGuard<'a, T> {
        #[inline]
        fn drop(&mut self) {
            unsafe { (self.drop_fn)(self.slot) };
        }
    }

    /// A local record, alive until its `CppSlotDropGuard` runs. `'a` is
    /// invariant so that it cannot be shortened below the guard's: a bound
    /// that must outlive the record (`require_send_scoped`) then reaches
    /// the guard's drop point.
    #[repr(transparent)]
    pub struct CppScopedRecord<'a, T>(usize, PhantomData<fn(&'a mut T) -> &'a mut T>);
    impl<'a, T> CppScopedRecord<'a, T> {
        #[inline]
        pub unsafe fn from_raw(ptr: usize) -> Self {
            CppScopedRecord(ptr, PhantomData)
        }
        #[inline]
        pub fn as_ref(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_const(&self) -> CppRef<'_, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn view_ref(&self) -> CppRef<'a, T> {
            CppRef(self.0, PhantomData)
        }
        #[inline]
        pub fn as_mut(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn reborrow(&mut self) -> CppMut<'_, T> {
            CppMut(self.0, PhantomData)
        }
        #[inline]
        pub fn into_owned(self) -> CppOwned<T> {
            CppOwned(self.0, PhantomData)
        }
        #[inline]
        pub fn lock_held(&self) -> CppRef<'_, CppLockHeld> {
            CppRef(self.0, PhantomData)
        }
        /// The held section as a callee requiring the lock receives it:
        /// borrowed from this guard, so it ends with the guard.
        #[inline]
        pub fn held_section(&self) -> CppScopedRecord<'_, CppLockHeld> {
            CppScopedRecord(self.0, PhantomData)
        }
        #[inline]
        pub fn lock_released(&mut self) -> CppMut<'_, CppLockHeld> {
            CppMut(self.0, PhantomData)
        }
    }

    #[repr(transparent)]
    pub struct CppUnverifiedPtr<T>(usize, PhantomData<*mut T>);
    impl<T> Copy for CppUnverifiedPtr<T> {}
    impl<T> Clone for CppUnverifiedPtr<T> {
        #[inline]
        fn clone(&self) -> Self { *self }
    }

    /// A callback built by a bind call, carrying its captures as `C`:
    /// `Send` exactly when every capture is.
    #[repr(transparent)]
    pub struct CppBound<C>(usize, PhantomData<C>);
    impl<C> CppBound<C> {
        #[inline]
        pub unsafe fn from_raw(raw: usize) -> Self { CppBound(raw, PhantomData) }
        #[inline]
        pub fn into_raw(self) -> usize { self.0 }
    }

    /// Shared ownership of a refcounted object (`scoped_refptr` / a bound
    /// `this`). `K` is the kind of count: with `CppAtomicRefCount` the
    /// handle is `Send` and `Sync` when the pointee is `Send + Sync`, as
    /// for `Arc`; with the default `CppLocalRefCount` it is neither, as
    /// for `Rc`, whatever the pointee promises.
    pub struct CppRc<T, K = CppLocalRefCount>(PhantomData<*const T>, PhantomData<K>);
    pub struct CppAtomicRefCount;
    pub struct CppLocalRefCount;
    unsafe impl<T: Send + Sync> Send for CppRc<T, CppAtomicRefCount> {}
    unsafe impl<T: Send + Sync> Sync for CppRc<T, CppAtomicRefCount> {}

    /// A `WeakPtr`: resolved on the sequence that issued it, so never
    /// `Send`.
    pub struct CppWeak<T>(PhantomData<*mut T>);

    /// An owned value whose layout reaches no code, pointer or user type.
    pub struct CppPlainData;

    /// A pointer, reference or pointer wrapper held by a composed record:
    /// it aliases something the record does not own, so the record is
    /// neither `Send` nor `Sync` through it, as a Rust struct holding a raw
    /// pointer is.
    pub struct CppRawPointer(PhantomData<*mut ()>);

    /// A capture that aliases the caller's frame or has no contract: never
    /// `Send`.
    pub struct CppUnverifiedCapture<T>(PhantomData<*mut T>);

    /// A callback returned by a `rust::returns_send_callback` function
    /// (`base::BindPostTask`): a relay that holds the target runner and
    /// delivers the inner callback to it, run or unrun, given an inner
    /// callback that is itself `Send + 'static` (the parameter's own
    /// bound). The contract promises `Send + 'static` of the relay and
    /// nothing about sharing it: `Cell` keeps it `!Sync`.
    pub struct CppRelayedCallback(PhantomData<std::cell::Cell<()>>);

    /// A callback whose producer declares `rust::returns(Send + Sync +
    /// 'static)`, and one that declares `rust::returns('static)` (`!Send`,
    /// `!Sync`).
    pub struct CppProvidedSendSync(PhantomData<()>);
    pub struct CppProvidedStatic(PhantomData<*const ()>);
    /// `rust::returns(Sync + 'static)`: shareable, not movable to another
    /// thread (`MutexGuard` is `Sync` and `!Send`).
    pub struct CppProvidedSyncStatic(PhantomData<std::sync::MutexGuard<'static, ()>>);

    /// The check of a returned value against the function's own
    /// `rust::returns` declaration; its name in a diagnostic identifies a
    /// refuted return contract (`name_diagnostics`).
    pub fn require_returns_none<F>(f: F) -> F { f }
    pub fn require_returns_send<F: Send>(f: F) -> F { f }
    pub fn require_returns_sync<F: Sync>(f: F) -> F { f }
    pub fn require_returns_static<F: 'static>(f: F) -> F { f }
    pub fn require_returns_send_sync<F: Send + Sync>(f: F) -> F { f }
    pub fn require_returns_send_static<F: Send + 'static>(f: F) -> F { f }
    pub fn require_returns_sync_static<F: Sync + 'static>(f: F) -> F { f }
    pub fn require_returns_send_sync_static<F: Send + Sync + 'static>(f: F) -> F { f }

    /// An owning pointer wrapper (`std::unique_ptr<T, D>`) moved into a
    /// capture: `Send` when the pointee and the deleter are.
    pub struct CppBox<T, D = CppPlainData>(PhantomData<(T, D)>);

    /// A `rust::guard` object that lives only to the end of a full
    /// expression. A pointer or reference taken through it borrows this
    /// stand-in, which is declared in a block around the call.
    pub struct CppGuardTemporary;

    /// The critical section a `rust::lock_guard` local opens: a borrow a
    /// pointer read from a `GUARDED_BY` field carries, so that it ends with
    /// the guard.
    pub struct CppLockHeld;
    impl CppGuardTemporary {
        #[inline]
        pub fn borrow_mut(&mut self) -> CppMut<'_, CppGuardTemporary> {
            CppMut(self as *mut _ as usize, PhantomData)
        }
    }

    /// The task boundary: a callback handed to code outside the TU may run
    /// or be dropped on another sequence at any later time.
    #[inline]
    pub fn require_send<F: Send + 'static>(f: F) -> F { f }

    /// A callback handed to a callee whose parameter carries a
    /// retention-only contract (`noescape`): it may run on another thread,
    /// but not after the call returns, so the frame may be borrowed.
    #[inline]
    pub fn require_send_for_call<F: Send>(f: F) -> F { f }

    /// A callback handed to a `rust::reply_on_origin` parameter: run or
    /// dropped on the calling sequence at a later time, and only
    /// transported through other sequences in between, so `Send` is not
    /// required but nothing of the frame may be borrowed.
    #[inline]
    pub fn require_origin_reply<F: 'static>(f: F) -> F { f }

    /// The value a task returns to the origin sequence
    /// (`rust::result_to_origin`) crosses sequences once.
    #[inline]
    pub fn require_send_value<T: Send>() {}

    #[inline]
    pub fn require_sync_value<T: Sync>() {}

    #[inline]
    pub fn require_const_cast_mutable<T: CppMutableThroughConstView>() {}

    /// The capture bound a callee declares with `rust::requires(...)`: one
    /// identity function per subset of `Send`, `Sync` and `'static`, so the
    /// generated code names exactly what the declaration said.
    #[inline]
    pub fn require_declared_none<F>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send<F: Send>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_sync<F: Sync>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_static<F: 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_sync<F: Send + Sync>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_static<F: Send + 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_sync_static<F: Sync + 'static>(f: F) -> F { f }
    #[inline]
    pub fn require_declared_send_sync_static<F: Send + Sync + 'static>(f: F) -> F { f }

    /// A callback posted to a `rust::join_on_drop` local: it may run on
    /// another thread until that local is destroyed, so every borrow must
    /// outlive the local. `&mut` keeps `'env` invariant, as
    /// `std::thread::Scope` does.
    #[inline]
    pub fn require_send_scoped<'env, T, F: Send + 'env>(
        _scope: &mut CppScopedRecord<'env, T>,
        f: F,
    ) -> F { f }

    #[inline]
    pub fn keep_alive<T>(_val: T) {}

    #[inline]
    pub fn alias_mut<'a, T, U>(primary: CppMut<'a, T>, _peer: &mut U) -> CppMut<'a, T> {
        primary
    }
}"#
    .to_string()
}

static RUSTC_VERIFY_COUNTER: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

pub fn verify_module_with_rustc_detailed(
    config: &RunConfig,
    module_name: &str,
    rust_code: &str,
    ffi_code: &str,
) -> Result<(bool, String, String), String> {
    let seq = RUSTC_VERIFY_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let base_dir = config.work_dir.clone().unwrap_or_else(std::env::temp_dir);
    let tmp_dir = base_dir.join(format!(
        "oxid_verify_{}_{}_{}",
        std::process::id(),
        module_name,
        seq
    ));
    fs::create_dir_all(&tmp_dir).map_err(|e| e.to_string())?;
    let rs_path = tmp_dir.join(format!("{module_name}.rs"));
    let lib_path = tmp_dir.join("__oxid_crate_root.rs");
    let rmeta_path = tmp_dir.join(format!("lib{module_name}.rmeta"));
    fs::write(&rs_path, rust_code).map_err(|e| e.to_string())?;
    let runtime_mod = emit_oxid_runtime_mod();
    let lib_content = format!(
        "#![allow(non_snake_case, dead_code, unused_imports, unused_mut)]\n{runtime_mod}\npub mod {module_name};\n{ffi_code}\n"
    );
    fs::write(&lib_path, &lib_content).map_err(|e| e.to_string())?;
    let rustc_bin = config.resolve_rustc_bin();
    let output = std::process::Command::new(&rustc_bin)
        .args([
            "--edition=2024",
            "--crate-type=rlib",
            "--emit=metadata",
            "--error-format=json",
            lib_path.to_str().unwrap(),
            "-o",
            rmeta_path.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("Failed to invoke rustc ({}): {e}", rustc_bin.display()))?;
    let _ = fs::remove_dir_all(&tmp_dir);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stderr, lib_content))
}

fn extract_rustc_error_codes(stderr: &str) -> Vec<String> {
    let mut err_codes = BTreeSet::new();
    for line in stderr.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with('{') || !trimmed.contains("\"level\":\"error\"") {
            continue;
        }
        if let Some(c_pos) = trimmed.find("\"code\":{\"code\":\"") {
            let after = &trimmed[c_pos + "\"code\":{\"code\":\"".len()..];
            if let Some(end_q) = after.find('"') {
                err_codes.insert(after[..end_q].to_string());
            }
        }
    }
    err_codes.into_iter().collect()
}

fn to_reports(
    funcs: &[analyzer::AnalyzedFunc<'_>],
    abs_path: &str,
    sym_table: &FuncSymbolTable,
) -> Vec<FunctionReport> {
    funcs
        .iter()
        .map(|f| {
            let returns_callback = analyzer::type_has_attr(
                analyzer::strip_ref(f.cursor.result_type()),
                "rust::fn_mut",
            );
            let in_main_file = f
                .cursor
                .location()
                .file
                .as_deref()
                .map(analyzer::lex_normpath)
                .as_deref()
                == Some(abs_path);
            let usr = f.cursor.usr();
            let rust_symbol = sym_table
                .get(&usr)
                .map(str::to_string)
                .unwrap_or_else(|| sanitize_ident(&f.qname));
            FunctionReport {
                name: f.qname.clone(),
                usr,
                rust_symbol,
                line: f.cursor.location().line,
                in_main_file,
                assumptions: Vec::new(),
                verification: String::new(),
                obligations: Vec::new(),
                contracts: Vec::new(),
                checks: Vec::new(),
                attempted_checks: Vec::new(),
                guarantees: if returns_callback {
                    vec!["callback_capture".to_string()]
                } else {
                    Vec::new()
                },
                hand_offs: Vec::new(),
                call_sites: Vec::new(),
                requirements: Vec::new(),
            }
        })
        .collect()
}

/// Assumptions every verdict rests on, independent of the function body:
/// the generated model is checked as if the object graph were touched by
/// one sequence at a time, and FFI entry parameters (`this`, references,
/// pointers) are taken to be valid for the duration of the call.
const MODEL_ASSUMPTIONS: [&str; 2] = ["single_sequence_execution", "ffi_entry_axiom"];

/// Checks `rustc` performs on every translated body.
const MODEL_CHECKS: [&str; 2] = ["borrow_lifetime", "exclusive_access"];

/// Fills each function report's tags and verification from the notes the
/// translation recorded and the result's verdict.
fn finish_reports(res: &mut OxidationResult) {
    let noted = analyzer::take_assumptions();
    for f in &mut res.functions {
        let mut tags: BTreeSet<String> =
            MODEL_ASSUMPTIONS.iter().map(|t| t.to_string()).collect();
        if let Some(n) = noted.get(&f.usr) {
            tags.extend(n.iter().cloned());
        }
        let mut checks: BTreeSet<String> = BTreeSet::new();
        checks.extend(tags.iter().filter_map(|t| t.strip_prefix("check:")).map(str::to_string));
        tags.retain(|t| !t.starts_with("check:"));
        f.obligations = tags
            .iter()
            .filter(|t| t.starts_with("caller_obligation:") || t.starts_with("producer_obligation:"))
            .cloned()
            .collect();
        f.contracts = tags.iter().filter(|t| t.starts_with("contract:")).cloned().collect();
        f.hand_offs = tags
            .iter()
            .filter_map(|t| t.strip_prefix("hand_off:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("hand_off:"));
        f.call_sites = tags
            .iter()
            .filter_map(|t| t.strip_prefix("call_site:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("call_site:"));
        f.requirements = tags
            .iter()
            .filter_map(|t| t.strip_prefix("record:"))
            .map(str::to_string)
            .collect();
        tags.retain(|t| !t.starts_with("record:"));
        f.verification = if let Some(v) = res.excluded.get(&f.usr) {
            v.clone()
        } else if res.verified_usrs.contains(&f.usr) {
            if f.obligations.is_empty() { "unconditional" } else { "conditional" }.to_string()
        } else {
            // The loop accounts for every function; this is a module that
            // never came out clean.
            format!("not_verified:{}", res.reason.split('|').next().unwrap_or("no_clean_run"))
        };
        // Only a verified body's checks held; the model checks were asked
        // of every body some rustc run read, and of no other.
        let verified = matches!(f.verification.as_str(), "unconditional" | "conditional");
        let mut checks: Vec<String> = checks.into_iter().collect();
        if verified || res.rendered_usrs.contains(&f.usr) {
            for c in MODEL_CHECKS {
                if !checks.iter().any(|x| x == c) {
                    checks.insert(0, c.to_string());
                }
            }
        }
        if verified {
            f.checks = checks;
            f.attempted_checks = Vec::new();
        } else {
            f.guarantees.clear();
            f.checks = Vec::new();
            f.attempted_checks = checks;
        }
        f.assumptions = tags.into_iter().collect();
    }
}

/// Functions whose recorded `depends` rest on a contract the TU refuted:
/// a callee excluded with `rejected:contract_mismatch:` (its body needs
/// more than its declaration states) refutes the declaration every
/// caller checked against, and a requirement derived from a callee's
/// body (`basis: body`) falls with that callee. Read from the current
/// notes, to a fixpoint; returns the new exclusions.
fn unresolved_by_contract(
    excluded: &HashMap<String, String>,
    qname_of: &HashMap<String, String>,
) -> Vec<(String, String)> {
    let notes = {
        let n = analyzer::take_assumptions();
        analyzer::merge_notes(n.clone());
        n
    };
    // usr -> [(callee usr, basis, slot)]
    let deps: HashMap<&String, Vec<(String, String, String)>> = notes
        .iter()
        .map(|(usr, set)| {
            let d = set
                .iter()
                .filter_map(|n| crate::diag::parse_json(n.strip_prefix("record:")?))
                .filter(|j| j.get("subject").and_then(crate::diag::Json::as_str) == Some("depends"))
                .filter_map(|j| {
                    Some((
                        j.get("usr").and_then(crate::diag::Json::as_str)?.to_string(),
                        j.get("basis").and_then(crate::diag::Json::as_str)?.to_string(),
                        j.get("slot").and_then(crate::diag::Json::as_str).unwrap_or("parameter").to_string(),
                    ))
                })
                .collect();
            (usr, d)
        })
        .collect();
    // A callee whose body refuted its parameter declaration, and one whose
    // body refuted its return declaration; each refutes only its own slot.
    let refuted_params: HashSet<&String> =
        excluded.iter().filter(|(_, v)| v.starts_with("rejected:contract_mismatch:")).map(|(u, _)| u).collect();
    let refuted_returns: HashSet<&String> =
        excluded.iter().filter(|(_, v)| v.starts_with("rejected:returns_refuted:")).map(|(u, _)| u).collect();
    let mut unresolved: HashMap<String, String> = HashMap::new();
    loop {
        let mut added = false;
        for (usr, d) in &deps {
            if excluded.contains_key(*usr) || unresolved.contains_key(*usr) {
                continue;
            }
            let hit = d.iter().find(|(callee, basis, slot)| {
                (slot == "return" && refuted_returns.contains(callee))
                    || (slot != "return" && refuted_params.contains(callee))
                    || (basis == "body" && unresolved.contains_key(callee))
            });
            if let Some((callee, _, _)) = hit {
                let name = qname_of.get(callee).cloned().unwrap_or_else(|| callee.clone());
                unresolved.insert((*usr).clone(), format!("not_verified:callee_contract_mismatch:{name}"));
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    unresolved.into_iter().collect()
}

/// Verifies one function at a time: a function the translator cannot
/// express, or that rustc rejects, is taken out (its callers reach it
/// through a thunk, as they reach any callee outside the module) and the
/// rest is rendered and checked again, until a clean rustc run or nothing
/// is left. Each verdict is then final for its function: `unconditional`
/// or `conditional` for a function present in a clean run, `rejected:<codes>`
/// for one named by rustc or by a translator verdict,
/// `not_verified:<why>` for one the translator could not express or that
/// reaches a mutable static.
pub fn oxidize_file_per_function(
    tu: &TranslationUnit<'_>,
    abs_path: &str,
    module_name: &str,
    config: &RunConfig,
) -> OxidationResult {
    crate::config::with_profile(config.profile, || {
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
    let fx = analyzer::compute_tu_effects(&all_funcs);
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

/// What selects the `PhantomData` payload of a record's `CppType_*`
/// shadow, and so its auto traits: the `rust::send` / `rust::sync` markers
/// on its own declaration, or, for an unmarked ordinary value type, the
/// tuple of its members' shadows (`FunctionTranslator::composed_shadow`).
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct NominalMarker {
    pub send: bool,
    pub sync: bool,
    pub composed: Option<String>,
}

impl NominalMarker {
    fn join(&mut self, other: NominalMarker) {
        self.send |= other.send;
        self.sync |= other.sync;
        if self.composed.is_none() {
            self.composed = other.composed;
        }
    }

    /// A marked record: `*mut ()` is neither; `Cell<()>` is `Send` only;
    /// `MutexGuard` is `Sync` only; `()` is both. An unmarked record is
    /// its composed member tuple when it has one, else `*mut ()`.
    fn phantom(&self) -> String {
        match (self.send, self.sync, &self.composed) {
            (false, false, Some(c)) => c.clone(),
            (false, false, None) => "*mut ()".to_string(),
            (true, false, _) => "core::cell::Cell<()>".to_string(),
            (false, true, _) => "std::sync::MutexGuard<'static, ()>".to_string(),
            (true, true, _) => "()".to_string(),
        }
    }
}

/// One function of the callback contract graph: a Rust type `Fn_*` with
/// one `CanCall<(C0, ..)>` impl whose generic parameters are the function's
/// callback slots (`analyzer::callback_slots`). A slot's condition is its
/// declared `rust::requires` bound when there is one, else what the body
/// hands the value to: bounds for consumers outside the TU (leaves), and
/// `Fn_callee: CanCall<..>` for a TU-local callee it is forwarded into
/// (edges). rustc then composes the conditions through the graph, and a
/// declared slot whose body needs more than the declaration is a type
/// error in the generated impl.
#[derive(Clone, Debug)]
pub struct ContractFn {
    pub qname: String,
    pub rust_symbol: String,
    pub cpp_line: u32,
    pub type_name: String,
    /// Parameter index of each slot, in slot order.
    pub slots: Vec<usize>,
    /// Per slot: the declared bound, if any.
    pub declared: Vec<Option<analyzer::Bounds>>,
    /// Per slot: the bounds its consumers outside the TU require.
    pub leaf: Vec<analyzer::Bounds>,
    /// Per slot: (callee USR, callee parameter index) it is forwarded to.
    pub edges: Vec<Vec<(String, usize)>>,
    /// Part of a cycle: no impl is emitted and the slot falls back to the
    /// fixpoint's requirement (`unresolved:callback_contract_cycle`).
    pub in_cycle: bool,
}

/// Builds the contract graph of the TU's functions with callback slots.
fn contract_graph<'tu>(
    ordered_sigs: &[OxidizedFuncSig<'tu>],
    fx: &analyzer::TuEffects,
    module_name: &str,
) -> HashMap<String, ContractFn> {
    let prefix = format!("__oxidized_{module_name}_");
    let mut graph: HashMap<String, ContractFn> = HashMap::new();
    for sig in ordered_sigs {
        let slots = analyzer::callback_slots(sig.cursor);
        if slots.is_empty() {
            continue;
        }
        let usr = sig.cursor.usr();
        let mut hash: u64 = 1469598103934665603;
        for b in usr.bytes() {
            hash ^= b as u64;
            hash = hash.wrapping_mul(1099511628211);
        }
        let type_name = format!("Fn_{}_{:08x}", sanitize_ident(&sig.qname), hash as u32);
        let parents = analyzer::build_parents(sig.cursor);
        let params = sig.cursor.arguments();
        let owner = if sig.cursor.kind() != K::FUNCTION_DECL { analyzer::owning_class(sig.cursor) } else { None };
        let mut declared = Vec::new();
        let mut leaf = Vec::new();
        let mut edges = Vec::new();
        for &i in &slots {
            let p = params[i];
            declared.push(analyzer::effective_param_requires(sig.cursor, i).ok().flatten());
            let mut bounds = analyzer::Bounds::default();
            let mut fwd: Vec<(String, usize)> = Vec::new();
            for use_ in sig.cursor.walk() {
                if use_.kind() != K::DECL_REF_EXPR
                    || !use_.referenced().is_some_and(|r| r.usr() == p.usr())
                {
                    continue;
                }
                let report = analyzer::callback_value_is_handed(sig.cursor, &parents, use_, owner, fx);
                for (callee, idx) in &report.forwards {
                    if fx.local_fns.contains(callee) && !fwd.contains(&(callee.clone(), *idx)) {
                        fwd.push((callee.clone(), *idx));
                    }
                }
                for (h, site) in &report.consumers {
                    let is_edge = site
                        .as_ref()
                        .is_some_and(|s| fx.local_fns.contains(&s.callee_usr) && fwd.contains(&(s.callee_usr.clone(), s.param_index)));
                    if !is_edge {
                        bounds = bounds.union(analyzer::Requirement::of(h).bounds);
                    }
                }
            }
            leaf.push(bounds);
            edges.push(fwd);
        }
        let short_sym = sig
            .rust_symbol
            .strip_prefix(&prefix)
            .unwrap_or(&sig.rust_symbol)
            .to_string();
        graph.insert(
            usr,
            ContractFn {
                qname: sig.qname.clone(),
                rust_symbol: short_sym,
                cpp_line: sig.cursor.location().line,
                type_name,
                slots,
                declared,
                leaf,
                edges,
                in_cycle: false,
            },
        );
    }
    // Cycles: a function that reaches itself through edges gets no impl.
    let usrs: Vec<String> = graph.keys().cloned().collect();
    for start in &usrs {
        let mut stack: Vec<String> = graph[start].edges.iter().flatten().map(|(u, _)| u.clone()).collect();
        let mut seen: HashSet<String> = HashSet::new();
        while let Some(u) = stack.pop() {
            if &u == start {
                graph.get_mut(start).unwrap().in_cycle = true;
                break;
            }
            if !seen.insert(u.clone()) {
                continue;
            }
            if let Some(f) = graph.get(&u) {
                stack.extend(f.edges.iter().flatten().map(|(v, _)| v.clone()));
            }
        }
    }
    graph
}

fn bounds_clause(b: analyzer::Bounds) -> String {
    let mut parts = Vec::new();
    if b.send {
        parts.push("Send");
    }
    if b.sync {
        parts.push("Sync");
    }
    if b.static_ {
        parts.push("'static");
    }
    parts.join(" + ")
}

/// The Rust of the contract graph: the `CanCall` trait, `need`, one type
/// and impl per function (none for a cycle member).
fn render_contract_graph(graph: &HashMap<String, ContractFn>) -> Vec<String> {
    let mut out = vec![
        "    /// The callback contract graph: `Fn_f: CanCall<(C0, ..)>` holds when".to_string(),
        "    /// captures of types `C0, ..` may be handed to `f`'s callback slots.".to_string(),
        "    pub trait CanCall<Env> { fn verify() {} }".to_string(),
        "    pub fn need<F: CanCall<Env>, Env>() {}".to_string(),
    ];
    let mut names: Vec<&String> = graph.keys().collect();
    names.sort();
    for usr in names {
        let f = &graph[usr];
        out.push(format!("    pub struct {};", f.type_name));
        if f.in_cycle {
            continue;
        }
        let generics: Vec<String> = (0..f.slots.len()).map(|k| format!("C{k}")).collect();
        let env = format!("({},)", generics.join(", "));
        let mut header_bounds = Vec::new();
        let mut where_clauses = Vec::new();
        let mut body = Vec::new();
        for (k, g) in generics.iter().enumerate() {
            let edge_terms: Vec<String> = f.edges[k]
                .iter()
                .filter_map(|(callee, idx)| {
                    let c = graph.get(callee)?;
                    if c.in_cycle {
                        return None;
                    }
                    let j = c.slots.iter().position(|s| s == idx)?;
                    let callee_env: Vec<String> =
                        (0..c.slots.len()).map(|m| if m == j { g.clone() } else { "()".to_string() }).collect();
                    Some(format!("{}: CanCall<({},)>", c.type_name, callee_env.join(", ")))
                })
                .collect();
            match f.declared[k] {
                Some(d) => {
                    // The declaration is the impl's premise; what the body
                    // needs is asserted inside it, so a declaration weaker
                    // than its body is a type error here.
                    let clause = bounds_clause(d);
                    header_bounds.push(if clause.is_empty() { g.clone() } else { format!("{g}: {clause}") });
                    let leaf = bounds_clause(f.leaf[k]);
                    if !leaf.is_empty() {
                        body.push(format!("fn __leaf_{k}<T: {leaf}>() {{}} __leaf_{k}::<{g}>();"));
                    }
                    for t in &edge_terms {
                        let (ty, rest) = t.split_once(": CanCall<").unwrap();
                        let env = rest.trim_end_matches('>');
                        body.push(format!("need::<{ty}, {env}>();"));
                    }
                }
                None => {
                    let leaf = bounds_clause(f.leaf[k]);
                    header_bounds.push(if leaf.is_empty() { g.clone() } else { format!("{g}: {leaf}") });
                    where_clauses.extend(edge_terms);
                }
            }
        }
        let where_part = if where_clauses.is_empty() {
            String::new()
        } else {
            format!(" where {}", where_clauses.join(", "))
        };
        out.push(format!("    {} {}", crate::diag::OXID_FN_MARKER, f.rust_symbol));
        out.push(format!("    {} {}", crate::diag::CPP_LINE_MARKER, f.cpp_line));
        out.push(format!(
            "    impl<{}> CanCall<{env}> for {}{where_part} {{ fn verify() {{ {} }} }}",
            header_bounds.join(", "),
            f.type_name,
            body.join(" ")
        ));
    }
    out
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
    let mut all_extern_decls = Vec::new();
    let mut all_safe_wrappers = Vec::new();
    let mut all_ffi_exports = Vec::new();
    let mut all_rust_fns = Vec::new();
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
        );
        let (
            rust_fn_code,
            extern_decls,
            safe_wrappers,
            ffi_export,
            nominal_types,
            nominal_markers,
            upcasts,
        ) = translator.translate().map_err(|e| FnError {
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
        all_extern_decls.extend(extern_decls);
        all_safe_wrappers.extend(safe_wrappers);
        all_rust_fns.push(rust_fn_code);
        all_nominal_types.extend(nominal_types);
        for (nom, m) in nominal_markers {
            all_nominal_markers.entry(nom).or_default().join(m);
        }
        all_upcasts.extend(upcasts);

        if is_in_main_cc && !sig.qname.contains("#inst") {
            all_ffi_exports.push(ffi_export);
        }
    }

    let mut rust_parts = vec![
        "// Automatically generated by //tools/oxidizable.".to_string(),
        "#![forbid(unsafe_code)]".to_string(),
        "#![allow(non_snake_case, non_camel_case_types, unused_variables, unused_parens, dead_code, unused_imports, unused_mut, unreachable_code, unused_labels)]".to_string(),
        format!("use super::{module_name}_ffi::{{*, oxid_runtime::*}};"),
    ];
    rust_parts.extend(all_rust_fns);
    let rust_code = format!("{}\n", rust_parts.join("\n\n"));

    let mut ffi_parts = vec![
        "#[allow(non_snake_case, non_camel_case_types, dead_code, clashing_extern_declarations, unused_imports, unused_mut)]".to_string(),
        format!("pub mod {module_name}_ffi {{"),
        "    pub use super::oxid_runtime;".to_string(),
        "    use self::oxid_runtime::*;".to_string(),
    ];
    for (derived, base) in &all_upcasts {
        all_nominal_types.insert(derived.clone());
        all_nominal_types.insert(base.clone());
    }
    for nom in &all_nominal_types {
        let marker = all_nominal_markers.get(nom).cloned().unwrap_or_default();
        ffi_parts.push(format!(
            "    pub struct {nom}(pub core::marker::PhantomData<{}>);",
            marker.phantom()
        ));
    }
    for (derived, base) in &all_upcasts {
        if derived != base {
            ffi_parts.push(format!("    impl CppUpcast<{base}> for {derived} {{}}"));
        }
    }
    if !contracts.is_empty() {
        ffi_parts.extend(render_contract_graph(&contracts));
    }
    if !all_extern_decls.is_empty() {
        ffi_parts.push("    unsafe extern \"C\" {".to_string());
        ffi_parts.extend(all_extern_decls);
        ffi_parts.push("    }".to_string());
        ffi_parts.extend(all_safe_wrappers);
    }
    ffi_parts.extend(all_ffi_exports);
    ffi_parts.push("}".to_string());
    let ffi_code = format!("{}\n", ffi_parts.join("\n"));

    Ok((rust_code, ffi_code))
}
