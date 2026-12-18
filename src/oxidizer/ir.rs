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

//! Typed Rust IR for shadow types, expressions, statements, functions, FFI
//! boundary declarations, safe thunk wrappers, and module rendering.

use std::fmt;

use super::types::{TypeCategory, TypeInfo};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Lifetime {
    Static,
    Scope,
    Elided,
    Param(usize),
    Named(&'static str),
}

impl Lifetime {
    pub(super) const RET: Self = Self::Named("a_ret");
    pub(super) const OUT: Self = Self::Named("a_out");
    pub(super) const BORROW: Self = Self::Named("a_borrow");
    pub(super) const SLOT: Self = Self::Named("a_slot");
    pub(super) const ELEM: Self = Self::Named("a_elem");
}

impl fmt::Display for Lifetime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static => f.write_str("'static"),
            Self::Scope => f.write_str("'s"),
            Self::Elided => f.write_str("'_"),
            Self::Param(idx) => write!(f, "'a{idx}"),
            Self::Named(name) => write!(f, "'{name}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RustType {
    Unit,
    Never,
    Scalar(String),
    Ref {
        lt: Lifetime,
        mutable: bool,
        inner: Box<RustType>,
    },
    CppPtr {
        lt: Lifetime,
        nominal: String,
    },
    CppRef {
        lt: Lifetime,
        nominal: String,
    },
    CppMut {
        lt: Lifetime,
        nominal: String,
    },
    CppOwned {
        nominal: String,
    },
    CppScopedRecord {
        lt: Lifetime,
        nominal: String,
    },
    CppLocalSlot {
        lt: Lifetime,
        nominal: String,
    },
    CppUninitSlot {
        lt: Lifetime,
        nominal: String,
    },
    CppSlotBorrow {
        lt: Lifetime,
        nominal: String,
    },
    CppSlotDropGuard {
        lt: Lifetime,
        nominal: String,
    },
    CppBound {
        captures: String,
    },
    Tuple {
        elems: Vec<RustType>,
        trailing_comma: bool,
    },
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_ident_token(text: &str, ident: &str) -> bool {
    if ident.is_empty() {
        return false;
    }
    let bytes = text.as_bytes();
    let mut start = 0;
    while let Some(pos) = text[start..].find(ident) {
        let abs = start + pos;
        let end = abs + ident.len();
        let before_ok = abs == 0
            || (!is_ident_byte(bytes[abs - 1])
                && bytes[abs - 1] != b'.'
                && bytes[abs - 1] != b'\''
                && !(abs >= 2 && &bytes[abs - 2..abs] == b"::"));
        let after_ok = (end == bytes.len() || !is_ident_byte(bytes[end]))
            && !(end + 2 <= bytes.len() && &bytes[end..end + 2] == b"::");
        if before_ok && after_ok {
            return true;
        }
        start = abs + text[abs..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn raw_has_mut_borrow(text: &str) -> bool {
    text.contains("&mut")
        || contains_ident_token(text, "alias_mut")
        || [
            ".reborrow(",
            ".as_mut(",
            ".into_mut(",
            ".borrow_mut(",
            ".borrow_exclusive(",
            ".unverified_rawptr(",
            ".borrow_slot(",
        ]
        .iter()
        .any(|m| text.contains(m))
}

fn contains_lifetime_token(text: &str, needle: &str) -> bool {
    let bytes = text.as_bytes();
    let mut start = 0;
    while let Some(pos) = text[start..].find(needle) {
        let abs = start + pos;
        let end = abs + needle.len();
        let boundary_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if boundary_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn replace_lifetime_token(text: &str, from: &str, to: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < text.len() {
        if text[i..].starts_with(from) {
            let end = i + from.len();
            let boundary_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
            if boundary_ok {
                out.push_str(to);
                i = end;
                continue;
            }
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

impl RustType {
    pub(super) fn scalar(name: impl Into<String>) -> Self {
        Self::Scalar(name.into())
    }

    pub(super) fn usize_ty() -> Self {
        Self::Scalar("usize".to_string())
    }

    pub(super) fn bool_ty() -> Self {
        Self::Scalar("bool".to_string())
    }

    pub(super) fn i32_ty() -> Self {
        Self::Scalar("i32".to_string())
    }

    pub(super) fn reference(lt: Lifetime, mutable: bool, inner: RustType) -> Self {
        Self::Ref { lt, mutable, inner: Box::new(inner) }
    }

    pub(super) fn cpp_ptr(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppPtr { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_ref(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppRef { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_mut(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppMut { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_owned(nominal: impl Into<String>) -> Self {
        Self::CppOwned { nominal: nominal.into() }
    }

    pub(super) fn cpp_scoped_record(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppScopedRecord { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_local_slot(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppLocalSlot { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_uninit_slot(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppUninitSlot { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_slot_borrow(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppSlotBorrow { lt, nominal: nominal.into() }
    }

    pub(super) fn cpp_slot_drop_guard(lt: Lifetime, nominal: impl Into<String>) -> Self {
        Self::CppSlotDropGuard { lt, nominal: nominal.into() }
    }

    pub(super) fn from_type_info(ti: &TypeInfo, lt: Lifetime) -> Self {
        match ti.category {
            TypeCategory::Void => Self::Unit,
            TypeCategory::Bool
            | TypeCategory::Int
            | TypeCategory::Uint
            | TypeCategory::Float
            | TypeCategory::Enum => Self::Scalar(ti.rust_scalar_ty.clone()),
            TypeCategory::Ptr if ti.points_to_code => {
                Self::cpp_ptr(Lifetime::Static, ti.nominal_ty.clone())
            }
            TypeCategory::Ptr => Self::cpp_ptr(lt, ti.nominal_ty.clone()),
            TypeCategory::ConstRef => Self::cpp_ref(lt, ti.nominal_ty.clone()),
            TypeCategory::MutRef => Self::cpp_mut(lt, ti.nominal_ty.clone()),
            TypeCategory::RvalueRef | TypeCategory::Record | TypeCategory::ScopedRecord
                if ti.bound_captures.is_some() =>
            {
                Self::CppBound {
                    captures: ti.bound_captures.clone().unwrap_or_default(),
                }
            }
            TypeCategory::RvalueRef | TypeCategory::Record => {
                Self::cpp_owned(ti.nominal_ty.clone())
            }
            TypeCategory::ScopedRecord => Self::cpp_scoped_record(lt, ti.nominal_ty.clone()),
        }
    }

    pub(super) fn rebind_lifetime(&self, from: &Lifetime, to: &Lifetime) -> Self {
        let map_lt = |lt: &Lifetime| if lt == from { to.clone() } else { lt.clone() };
        match self {
            Self::Unit | Self::Never | Self::Scalar(_) | Self::CppOwned { .. } => self.clone(),
            Self::Ref { lt, mutable, inner } => Self::Ref {
                lt: map_lt(lt),
                mutable: *mutable,
                inner: Box::new(inner.rebind_lifetime(from, to)),
            },
            Self::CppPtr { lt, nominal } => {
                Self::CppPtr { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppRef { lt, nominal } => {
                Self::CppRef { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppMut { lt, nominal } => {
                Self::CppMut { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppScopedRecord { lt, nominal } => {
                Self::CppScopedRecord { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppLocalSlot { lt, nominal } => {
                Self::CppLocalSlot { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppUninitSlot { lt, nominal } => {
                Self::CppUninitSlot { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppSlotBorrow { lt, nominal } => {
                Self::CppSlotBorrow { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppSlotDropGuard { lt, nominal } => {
                Self::CppSlotDropGuard { lt: map_lt(lt), nominal: nominal.clone() }
            }
            Self::CppBound { captures } => Self::CppBound {
                captures: replace_lifetime_token(captures, &from.to_string(), &to.to_string()),
            },
            Self::Tuple { elems, trailing_comma } => Self::Tuple {
                elems: elems.iter().map(|e| e.rebind_lifetime(from, to)).collect(),
                trailing_comma: *trailing_comma,
            },
        }
    }

    pub(super) fn contains_lifetime(&self, target: &Lifetime) -> bool {
        match self {
            Self::Unit | Self::Never | Self::Scalar(_) | Self::CppOwned { .. } => false,
            Self::Ref { lt, inner, .. } => lt == target || inner.contains_lifetime(target),
            Self::CppPtr { lt, .. }
            | Self::CppRef { lt, .. }
            | Self::CppMut { lt, .. }
            | Self::CppScopedRecord { lt, .. }
            | Self::CppLocalSlot { lt, .. }
            | Self::CppUninitSlot { lt, .. }
            | Self::CppSlotBorrow { lt, .. }
            | Self::CppSlotDropGuard { lt, .. } => lt == target,
            Self::CppBound { captures } => contains_lifetime_token(captures, &target.to_string()),
            Self::Tuple { elems, .. } => elems.iter().any(|e| e.contains_lifetime(target)),
        }
    }

    pub(super) fn has_any_lifetime(&self) -> bool {
        match self {
            Self::Unit | Self::Never | Self::Scalar(_) | Self::CppOwned { .. } => false,
            Self::Ref { .. }
            | Self::CppPtr { .. }
            | Self::CppRef { .. }
            | Self::CppMut { .. }
            | Self::CppScopedRecord { .. }
            | Self::CppLocalSlot { .. }
            | Self::CppUninitSlot { .. }
            | Self::CppSlotBorrow { .. }
            | Self::CppSlotDropGuard { .. } => true,
            Self::CppBound { captures } => captures.contains('\''),
            Self::Tuple { elems, .. } => elems.iter().any(Self::has_any_lifetime),
        }
    }
}

impl fmt::Display for RustType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit => f.write_str("()"),
            Self::Never => f.write_str("!"),
            Self::Scalar(s) => f.write_str(s),
            Self::Ref { lt, mutable: true, inner } => write!(f, "&{lt} mut {inner}"),
            Self::Ref { lt, mutable: false, inner } => write!(f, "&{lt} {inner}"),
            Self::CppPtr { lt, nominal } => write!(f, "CppPtr<{lt}, {nominal}>"),
            Self::CppRef { lt, nominal } => write!(f, "CppRef<{lt}, {nominal}>"),
            Self::CppMut { lt, nominal } => write!(f, "CppMut<{lt}, {nominal}>"),
            Self::CppOwned { nominal } => write!(f, "CppOwned<{nominal}>"),
            Self::CppScopedRecord { lt, nominal } => {
                write!(f, "CppScopedRecord<{lt}, {nominal}>")
            }
            Self::CppLocalSlot { lt, nominal } => write!(f, "CppLocalSlot<{lt}, {nominal}>"),
            Self::CppUninitSlot { lt, nominal } => write!(f, "CppUninitSlot<{lt}, {nominal}>"),
            Self::CppSlotBorrow { lt, nominal } => write!(f, "CppSlotBorrow<{lt}, {nominal}>"),
            Self::CppSlotDropGuard { lt, nominal } => {
                write!(f, "CppSlotDropGuard<{lt}, {nominal}>")
            }
            Self::CppBound { captures } => write!(f, "CppBound<{captures}>"),
            Self::Tuple { elems, trailing_comma } => {
                f.write_str("(")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{e}")?;
                }
                if *trailing_comma {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FnParam {
    pub(super) mutable: bool,
    pub(super) name: String,
    pub(super) ty: RustType,
}

impl FnParam {
    pub(super) fn immutable(name: impl Into<String>, ty: RustType) -> Self {
        Self { mutable: false, name: name.into(), ty }
    }

    pub(super) fn mutable(name: impl Into<String>, ty: RustType) -> Self {
        Self { mutable: true, name: name.into(), ty }
    }
}

impl fmt::Display for FnParam {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.mutable {
            write!(f, "mut {}: {}", self.name, self.ty)
        } else {
            write!(f, "{}: {}", self.name, self.ty)
        }
    }
}

fn join_display<T: fmt::Display>(items: &[T], sep: &str) -> String {
    items.iter().map(ToString::to_string).collect::<Vec<_>>().join(sep)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ExternFnDecl {
    pub(super) name: String,
    pub(super) params: Vec<FnParam>,
    pub(super) ret: Option<RustType>,
}

impl ExternFnDecl {
    pub(super) fn render(&self) -> String {
        let params = join_display(&self.params, ", ");
        match &self.ret {
            Some(ret) => format!("        fn {}({params}) -> {ret};", self.name),
            None => format!("        fn {}({params});", self.name),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ProjectionElem {
    pub(super) wrapper_ty: Option<&'static str>,
    pub(super) callee: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum WrapperBody {
    DirectCall {
        callee: String,
        args: Vec<String>,
        trailing_semi: bool,
    },
    WrappedCall {
        wrapper_ty: &'static str,
        callee: String,
        args: Vec<String>,
    },
    SlotInitCall {
        slot_param: String,
        init_callee: String,
        args: Vec<String>,
        drop_callee: String,
    },
    ProjectionTuple {
        raw_param: String,
        elems: Vec<ProjectionElem>,
    },
}

impl WrapperBody {
    fn render(&self) -> String {
        match self {
            Self::DirectCall { callee, args, trailing_semi } => {
                let semi = if *trailing_semi { ";" } else { "" };
                format!("unsafe {{ {callee}({}) }}{semi}", args.join(", "))
            }
            Self::WrappedCall { wrapper_ty, callee, args } => {
                format!("unsafe {{ {wrapper_ty}::from_raw({callee}({})) }}", args.join(", "))
            }
            Self::SlotInitCall { slot_param, init_callee, args, drop_callee } => {
                format!(
                    "unsafe {{ let __slot_raw = {slot_param}.raw(); let __ptr_raw = {init_callee}({}); (CppSlotDropGuard::from_raw(__slot_raw, {drop_callee}), CppScopedRecord::from_raw(__ptr_raw)) }}",
                    args.join(", ")
                )
            }
            Self::ProjectionTuple { raw_param, elems } => {
                let rendered: Vec<String> = elems
                    .iter()
                    .map(|e| match e.wrapper_ty {
                        Some(w) => format!("{w}::from_raw({}(__raw))", e.callee),
                        None => format!("{}(__raw)", e.callee),
                    })
                    .collect();
                format!(
                    "unsafe {{ let __raw = {raw_param}.raw(); ({},) }}",
                    rendered.join(", ")
                )
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SafeWrapperFn {
    pub(super) name: String,
    pub(super) lifetimes: Vec<Lifetime>,
    pub(super) params: Vec<FnParam>,
    pub(super) ret: Option<RustType>,
    pub(super) where_outlives: Option<(Lifetime, Lifetime)>,
    pub(super) body: WrapperBody,
}

impl SafeWrapperFn {
    pub(super) fn render(&self) -> String {
        let lt_decl = if self.lifetimes.is_empty() {
            String::new()
        } else {
            format!("<{}>", join_display(&self.lifetimes, ", "))
        };
        let params = join_display(&self.params, ", ");
        let ret_part = match &self.ret {
            Some(ret) => format!(" -> {ret}"),
            None => String::new(),
        };
        let where_part = match &self.where_outlives {
            Some((a, b)) => format!(" where {a}: {b}"),
            None => String::new(),
        };
        format!(
            "    pub fn {}{lt_decl}({params}){ret_part}{where_part} {{\n        {}\n    }}",
            self.name,
            self.body.render()
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FfiExportFn {
    pub(super) symbol: String,
    pub(super) module_name: String,
    pub(super) params: Vec<FnParam>,
    pub(super) ret: Option<RustType>,
    pub(super) call_args: Vec<String>,
    pub(super) unwrap_ret: bool,
}

impl FfiExportFn {
    pub(super) fn render(&self) -> String {
        let params = join_display(&self.params, ", ");
        let ret_part = match &self.ret {
            Some(ret) => format!(" -> {ret}"),
            None => String::new(),
        };
        let call_expr = format!(
            "super::{}::{}({})",
            self.module_name,
            self.symbol,
            self.call_args.join(", ")
        );
        let body = if self.unwrap_ret { format!("{call_expr}.raw()") } else { call_expr };
        format!(
            "    #[unsafe(no_mangle)]\n    pub extern \"C\" fn {}({params}){ret_part} {{\n        {body}\n    }}",
            self.symbol
        )
    }
}

pub(super) struct FfiModule {
    pub(super) module_name: String,
    pub(super) nominal_structs: Vec<(String, String)>,
    pub(super) upcasts: Vec<(String, String)>,
    pub(super) contract_lines: Vec<String>,
    pub(super) extern_decls: Vec<ExternFnDecl>,
    pub(super) safe_wrappers: Vec<SafeWrapperFn>,
    pub(super) ffi_exports: Vec<FfiExportFn>,
}

impl FfiModule {
    pub(super) fn render(&self) -> String {
        let mut parts = vec![
            "#[allow(non_snake_case, non_camel_case_types, dead_code, clashing_extern_declarations, unused_imports, unused_mut)]".to_string(),
            format!("pub mod {}_ffi {{", self.module_name),
            "    pub use super::oxid_runtime;".to_string(),
            "    use self::oxid_runtime::*;".to_string(),
        ];
        for (nom, phantom) in &self.nominal_structs {
            parts.push(format!(
                "    pub struct {nom}(pub core::marker::PhantomData<{phantom}>);"
            ));
        }
        for (derived, base) in &self.upcasts {
            if derived != base {
                parts.push(format!("    impl CppUpcast<{base}> for {derived} {{}}"));
            }
        }
        parts.extend(self.contract_lines.iter().cloned());
        if !self.extern_decls.is_empty() {
            parts.push("    unsafe extern \"C\" {".to_string());
            parts.extend(self.extern_decls.iter().map(ExternFnDecl::render));
            parts.push("    }".to_string());
            parts.extend(self.safe_wrappers.iter().map(SafeWrapperFn::render));
        }
        parts.extend(self.ffi_exports.iter().map(FfiExportFn::render));
        parts.push("}".to_string());
        format!("{}\n", parts.join("\n"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RustExpr {
    Ident(String),
    BoolLit(bool),
    Literal(String),
    NullPtr {
        is_mut: bool,
        nominal: String,
    },
    Paren(Box<RustExpr>),
    Unary {
        op: UnaryOp,
        expr: Box<RustExpr>,
    },
    Binary {
        lhs: Box<RustExpr>,
        op: String,
        rhs: Box<RustExpr>,
    },
    Cast {
        expr: Box<RustExpr>,
        ty: RustType,
    },
    Ref {
        mutable: bool,
        expr: Box<RustExpr>,
    },
    MethodCall {
        receiver: Box<RustExpr>,
        method: String,
        turbofish: Vec<String>,
        args: Vec<RustExpr>,
    },
    Call {
        callee: String,
        turbofish: Vec<String>,
        args: Vec<RustExpr>,
    },
    IfExpr {
        cond: Box<RustExpr>,
        then_expr: Box<RustExpr>,
        else_expr: Box<RustExpr>,
    },
    InlineBlock {
        stmts: Vec<String>,
        tail: Box<RustExpr>,
    },
    BlockExpr {
        prefix: Vec<RustStmt>,
        tail: Option<Box<RustExpr>>,
        base_indent: usize,
    },
    Raw(String),
}

impl RustExpr {
    pub(super) fn ident(name: impl Into<String>) -> Self {
        Self::Ident(name.into())
    }

    pub(super) fn literal(lit: impl Into<String>) -> Self {
        Self::Literal(lit.into())
    }

    pub(super) fn null_ptr(is_mut: bool, nominal: impl Into<String>) -> Self {
        Self::NullPtr { is_mut, nominal: nominal.into() }
    }

    pub(super) fn paren(self) -> Self {
        Self::Paren(Box::new(self))
    }

    pub(super) fn not(self) -> Self {
        Self::Unary { op: UnaryOp::Not, expr: Box::new(self) }
    }

    pub(super) fn neg(self) -> Self {
        Self::Unary { op: UnaryOp::Neg, expr: Box::new(self) }
    }

    pub(super) fn binary(self, op: impl Into<String>, rhs: RustExpr) -> Self {
        Self::Binary { lhs: Box::new(self), op: op.into(), rhs: Box::new(rhs) }
    }

    pub(super) fn cast(self, ty: RustType) -> Self {
        Self::Cast { expr: Box::new(self), ty }
    }

    pub(super) fn cast_scalar_paren(
        self,
        src_is_bool: bool,
        dst_cat: TypeCategory,
        dst_scalar_ty: &str,
    ) -> Self {
        if src_is_bool && dst_cat == TypeCategory::Float {
            self.cast(RustType::scalar("u8"))
                .cast(RustType::scalar(dst_scalar_ty))
                .paren()
        } else {
            self.cast(RustType::scalar(dst_scalar_ty)).paren()
        }
    }

    pub(super) fn ref_mut(self) -> Self {
        Self::Ref { mutable: true, expr: Box::new(self) }
    }

    pub(super) fn method(self, name: impl Into<String>) -> Self {
        Self::MethodCall {
            receiver: Box::new(self),
            method: name.into(),
            turbofish: Vec::new(),
            args: Vec::new(),
        }
    }

    pub(super) fn upcast(self, nominal: impl Into<String>) -> Self {
        Self::MethodCall {
            receiver: Box::new(self),
            method: "upcast".to_string(),
            turbofish: vec![nominal.into()],
            args: Vec::new(),
        }
    }

    pub(super) fn call(callee: impl Into<String>, args: Vec<RustExpr>) -> Self {
        Self::Call { callee: callee.into(), turbofish: Vec::new(), args }
    }

    pub(super) fn call_turbofish(
        callee: impl Into<String>,
        turbofish: Vec<String>,
        args: Vec<RustExpr>,
    ) -> Self {
        Self::Call { callee: callee.into(), turbofish, args }
    }

    pub(super) fn strip_no_arg_method(&self, target: &str) -> Option<&RustExpr> {
        match self {
            Self::MethodCall { receiver, method, turbofish, args }
                if method == target && turbofish.is_empty() && args.is_empty() =>
            {
                Some(receiver)
            }
            _ => None,
        }
    }

    pub(super) fn ends_with_no_arg_method(&self, target: &str) -> bool {
        self.strip_no_arg_method(target).is_some()
    }

    pub(super) fn ends_with_upcast(&self, nominal: &str) -> bool {
        matches!(
            self,
            Self::MethodCall { method, turbofish, args, .. }
                if method == "upcast"
                    && args.is_empty()
                    && turbofish.len() == 1
                    && turbofish[0] == nominal
        )
    }

    pub(super) fn is_mut_null(&self) -> bool {
        matches!(self, Self::NullPtr { is_mut: true, .. })
    }

    /// Evaluates `bindings` before `tail`. When `check_both_orders` is true
    /// and 2+ bindings exist, emits both forward and reverse orders under
    /// `if any_order()` so `rustc` rejects UAFs across unsequenced operands.
    pub(super) fn eval_bindings(
        bindings: Vec<(String, RustExpr)>,
        tail: RustExpr,
        check_both_orders: bool,
    ) -> Self {
        debug_assert!(!bindings.is_empty());
        let stmts = if !check_both_orders || bindings.len() == 1 {
            bindings
                .into_iter()
                .map(|(name, expr)| format!("let {name} = {expr};"))
                .collect()
        } else {
            let vars: Vec<&str> = bindings.iter().map(|(n, _)| n.as_str()).collect();
            let tuple = format!("({})", vars.join(", "));
            let fwd = bindings
                .iter()
                .map(|(n, e)| format!("let {n} = {e};"))
                .collect::<Vec<_>>()
                .join(" ");
            let rev = bindings
                .iter()
                .rev()
                .map(|(n, e)| format!("let {n} = {e};"))
                .collect::<Vec<_>>()
                .join(" ");
            vec![format!(
                "let {tuple} = if any_order() {{ {fwd} {tuple} }} else {{ {rev} {tuple} }};"
            )]
        };
        Self::InlineBlock { stmts, tail: Box::new(tail) }
    }

    pub(super) fn is_borrow_free_value(&self) -> bool {
        match self {
            Self::Ident(_) | Self::BoolLit(_) | Self::Literal(_) | Self::NullPtr { .. } => true,
            Self::Paren(e) | Self::Unary { expr: e, .. } | Self::Cast { expr: e, .. } => {
                e.is_borrow_free_value()
            }
            Self::Binary { lhs, rhs, .. } => {
                lhs.is_borrow_free_value() && rhs.is_borrow_free_value()
            }
            _ => false,
        }
    }

    /// Base identifier of a receiver expression, peering through method chains
    /// and `alias_mut(primary, &mut peer)` wrappers to the primary receiver.
    pub(super) fn receiver_ident(&self) -> Option<&str> {
        match self {
            Self::Ident(name) => Some(name.as_str()),
            Self::MethodCall { receiver, .. } => receiver.receiver_ident(),
            Self::Call { callee, args, .. } if callee == "alias_mut" => {
                args.first().and_then(Self::receiver_ident)
            }
            _ => None,
        }
    }

    pub(super) fn references_ident(&self, target: &str) -> bool {
        if target.is_empty() {
            return false;
        }
        match self {
            Self::Ident(name) => name == target,
            Self::BoolLit(_) | Self::Literal(_) | Self::NullPtr { .. } => false,
            Self::Paren(e)
            | Self::Unary { expr: e, .. }
            | Self::Cast { expr: e, .. }
            | Self::Ref { expr: e, .. } => e.references_ident(target),
            Self::Binary { lhs, rhs, .. } => {
                lhs.references_ident(target) || rhs.references_ident(target)
            }
            Self::MethodCall { receiver, args, .. } => {
                receiver.references_ident(target)
                    || args.iter().any(|a| a.references_ident(target))
            }
            Self::Call { callee, args, .. } => {
                callee == target || args.iter().any(|a| a.references_ident(target))
            }
            Self::IfExpr { cond, then_expr, else_expr } => {
                cond.references_ident(target)
                    || then_expr.references_ident(target)
                    || else_expr.references_ident(target)
            }
            Self::InlineBlock { stmts, tail } => {
                stmts.iter().any(|s| contains_ident_token(s, target))
                    || tail.references_ident(target)
            }
            Self::BlockExpr { prefix, tail, .. } => {
                prefix.iter().any(|s| s.references_ident(target))
                    || tail.as_deref().is_some_and(|t| t.references_ident(target))
            }
            Self::Raw(s) => contains_ident_token(s, target),
        }
    }

    pub(super) fn has_mut_borrow(&self) -> bool {
        match self {
            Self::Ident(_) | Self::BoolLit(_) | Self::Literal(_) | Self::NullPtr { .. } => false,
            Self::Ref { mutable: true, .. } | Self::BlockExpr { .. } => true,
            Self::Ref { mutable: false, expr: e }
            | Self::Paren(e)
            | Self::Unary { expr: e, .. }
            | Self::Cast { expr: e, .. } => e.has_mut_borrow(),
            Self::Binary { lhs, rhs, .. } => lhs.has_mut_borrow() || rhs.has_mut_borrow(),
            Self::MethodCall { receiver, method, args, .. } => {
                matches!(
                    method.as_str(),
                    "reborrow"
                        | "as_mut"
                        | "into_mut"
                        | "borrow_mut"
                        | "borrow_exclusive"
                        | "unverified_rawptr"
                        | "borrow_slot"
                ) || receiver.has_mut_borrow()
                    || args.iter().any(Self::has_mut_borrow)
            }
            Self::Call { callee, args, .. } => {
                callee == "alias_mut" || args.iter().any(Self::has_mut_borrow)
            }
            Self::IfExpr { cond, then_expr, else_expr } => {
                cond.has_mut_borrow() || then_expr.has_mut_borrow() || else_expr.has_mut_borrow()
            }
            Self::InlineBlock { stmts, tail } => {
                stmts.iter().any(|s| raw_has_mut_borrow(s)) || tail.has_mut_borrow()
            }
            Self::Raw(s) => raw_has_mut_borrow(s),
        }
    }

    pub(super) fn contains_no_arg_method(&self, target: &str) -> bool {
        match self {
            Self::MethodCall { receiver, method, turbofish, args } => {
                (method == target && turbofish.is_empty() && args.is_empty())
                    || receiver.contains_no_arg_method(target)
                    || args.iter().any(|a| a.contains_no_arg_method(target))
            }
            Self::Call { args, .. } => args.iter().any(|a| a.contains_no_arg_method(target)),
            Self::Paren(e)
            | Self::Unary { expr: e, .. }
            | Self::Cast { expr: e, .. }
            | Self::Ref { expr: e, .. } => e.contains_no_arg_method(target),
            Self::Binary { lhs, rhs, .. } => {
                lhs.contains_no_arg_method(target) || rhs.contains_no_arg_method(target)
            }
            Self::IfExpr { cond, then_expr, else_expr } => {
                cond.contains_no_arg_method(target)
                    || then_expr.contains_no_arg_method(target)
                    || else_expr.contains_no_arg_method(target)
            }
            Self::InlineBlock { stmts, tail } => {
                let needle = format!(".{target}()");
                stmts.iter().any(|s| s.contains(&needle)) || tail.contains_no_arg_method(target)
            }
            Self::BlockExpr { prefix, tail, .. } => {
                let needle = format!(".{target}()");
                render_stmts(prefix, 0).iter().any(|l| l.contains(&needle))
                    || tail.as_deref().is_some_and(|t| t.contains_no_arg_method(target))
            }
            Self::Raw(s) => s.contains(&format!(".{target}()")),
            Self::Ident(_) | Self::BoolLit(_) | Self::Literal(_) | Self::NullPtr { .. } => false,
        }
    }

    pub(super) fn contains_thunk_call(&self) -> bool {
        match self {
            Self::Call { callee, args, .. } => {
                callee.contains("::call___oxid_thunk_")
                    || args.iter().any(Self::contains_thunk_call)
            }
            Self::MethodCall { receiver, args, .. } => {
                receiver.contains_thunk_call() || args.iter().any(Self::contains_thunk_call)
            }
            Self::Paren(e) | Self::Unary { expr: e, .. } | Self::Cast { expr: e, .. }
            | Self::Ref { expr: e, .. } => e.contains_thunk_call(),
            Self::Binary { lhs, rhs, .. } => lhs.contains_thunk_call() || rhs.contains_thunk_call(),
            Self::IfExpr { cond, then_expr, else_expr } => {
                cond.contains_thunk_call()
                    || then_expr.contains_thunk_call()
                    || else_expr.contains_thunk_call()
            }
            Self::InlineBlock { stmts, tail } => {
                stmts.iter().any(|s| s.contains("::call___oxid_thunk_"))
                    || tail.contains_thunk_call()
            }
            Self::BlockExpr { prefix, tail, .. } => {
                render_stmts(prefix, 0)
                    .iter()
                    .any(|l| l.contains("::call___oxid_thunk_"))
                    || tail.as_deref().is_some_and(Self::contains_thunk_call)
            }
            Self::Raw(s) => s.contains("::call___oxid_thunk_"),
            Self::Ident(_) | Self::BoolLit(_) | Self::Literal(_) | Self::NullPtr { .. } => false,
        }
    }
}

impl fmt::Display for RustExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ident(name) | Self::Literal(name) | Self::Raw(name) => f.write_str(name),
            Self::BoolLit(true) => f.write_str("true"),
            Self::BoolLit(false) => f.write_str("false"),
            Self::NullPtr { is_mut: true, nominal } => write!(f, "CppMut::<{nominal}>::null()"),
            Self::NullPtr { is_mut: false, nominal } => write!(f, "CppPtr::<{nominal}>::null()"),
            Self::Paren(inner) => write!(f, "({inner})"),
            Self::Unary { op: UnaryOp::Not, expr } => write!(f, "!{expr}"),
            Self::Unary { op: UnaryOp::Neg, expr } => write!(f, "-{expr}"),
            Self::Binary { lhs, op, rhs } => write!(f, "{lhs} {op} {rhs}"),
            Self::Cast { expr, ty } => write!(f, "{expr} as {ty}"),
            Self::Ref { mutable: true, expr } => write!(f, "&mut {expr}"),
            Self::Ref { mutable: false, expr } => write!(f, "&{expr}"),
            Self::MethodCall { receiver, method, turbofish, args } => {
                write!(f, "{receiver}.{method}")?;
                if !turbofish.is_empty() {
                    write!(f, "::<{}>", turbofish.join(", "))?;
                }
                write!(f, "({})", join_display(args, ", "))
            }
            Self::Call { callee, turbofish, args } => {
                f.write_str(callee)?;
                if !turbofish.is_empty() {
                    write!(f, "::<{}>", turbofish.join(", "))?;
                }
                write!(f, "({})", join_display(args, ", "))
            }
            Self::IfExpr { cond, then_expr, else_expr } => {
                write!(f, "if {cond} {{ {then_expr} }} else {{ {else_expr} }}")
            }
            Self::InlineBlock { stmts, tail } => {
                write!(f, "{{ {} {tail} }}", stmts.join(" "))
            }
            Self::BlockExpr { prefix, tail: None, base_indent } => {
                f.write_str(&render_stmts(prefix, *base_indent).join("\n"))
            }
            Self::BlockExpr { prefix, tail: Some(tail), base_indent } => {
                f.write_str(&render_block_expr(prefix, &tail.to_string(), *base_indent))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LetPattern {
    Ident {
        mutable: bool,
        name: String,
    },
    Tuple {
        elems: Vec<(bool, String)>,
        trailing_comma: bool,
    },
}

impl LetPattern {
    pub(super) fn ident(name: impl Into<String>) -> Self {
        Self::Ident { mutable: false, name: name.into() }
    }

    pub(super) fn mut_ident(name: impl Into<String>) -> Self {
        Self::Ident { mutable: true, name: name.into() }
    }

    pub(super) fn pair(first: (bool, impl Into<String>), second: (bool, impl Into<String>)) -> Self {
        Self::Tuple {
            elems: vec![(first.0, first.1.into()), (second.0, second.1.into())],
            trailing_comma: false,
        }
    }
}

impl fmt::Display for LetPattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ident { mutable: true, name } => write!(f, "mut {name}"),
            Self::Ident { mutable: false, name } => f.write_str(name),
            Self::Tuple { elems, trailing_comma } => {
                f.write_str("(")?;
                for (i, (mutable, name)) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    if *mutable {
                        write!(f, "mut {name}")?;
                    } else {
                        f.write_str(name)?;
                    }
                }
                if *trailing_comma {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum InlineStmt {
    AssignBool {
        lhs: String,
        value: bool,
    },
    Break {
        label: Option<String>,
    },
    Continue {
        label: Option<String>,
    },
}

impl fmt::Display for InlineStmt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AssignBool { lhs, value } => write!(f, "{lhs} = {value};"),
            Self::Break { label: None } => f.write_str("break;"),
            Self::Break { label: Some(lbl) } => write!(f, "break '{lbl};"),
            Self::Continue { label: None } => f.write_str("continue;"),
            Self::Continue { label: Some(lbl) } => write!(f, "continue '{lbl};"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RustStmt {
    LineMarker(u32),
    Block(Vec<RustStmt>),
    LabeledBlock {
        label: String,
        body: Vec<RustStmt>,
    },
    InlineBlock(Vec<InlineStmt>),
    If {
        cond: RustExpr,
        then_body: Vec<RustStmt>,
        else_body: Option<Vec<RustStmt>>,
    },
    InlineIf {
        cond: RustExpr,
        body: Vec<InlineStmt>,
    },
    While {
        label: Option<String>,
        cond: RustExpr,
        body: Vec<RustStmt>,
    },
    Loop {
        label: Option<String>,
        body: Vec<RustStmt>,
    },
    Let {
        pattern: LetPattern,
        ty: Option<RustType>,
        init: Option<RustExpr>,
    },
    Assign {
        lhs: String,
        op: String,
        rhs: RustExpr,
    },
    Return(Option<RustExpr>),
    Break {
        label: Option<String>,
    },
    Continue {
        label: Option<String>,
    },
    Assert(RustExpr),
    Expr(RustExpr),
    Unreachable,
}

impl RustStmt {
    pub(super) fn references_ident(&self, target: &str) -> bool {
        match self {
            Self::LineMarker(_) | Self::Break { .. } | Self::Continue { .. } | Self::Unreachable => {
                false
            }
            Self::Block(body) | Self::LabeledBlock { body, .. } | Self::Loop { body, .. } => {
                body.iter().any(|s| s.references_ident(target))
            }
            Self::InlineBlock(body) => body
                .iter()
                .any(|s| matches!(s, InlineStmt::AssignBool { lhs, .. } if lhs == target)),
            Self::If { cond, then_body, else_body } => {
                cond.references_ident(target)
                    || then_body.iter().any(|s| s.references_ident(target))
                    || else_body
                        .as_deref()
                        .is_some_and(|b| b.iter().any(|s| s.references_ident(target)))
            }
            Self::InlineIf { cond, body } => {
                cond.references_ident(target)
                    || body
                        .iter()
                        .any(|s| matches!(s, InlineStmt::AssignBool { lhs, .. } if lhs == target))
            }
            Self::While { cond, body, .. } => {
                cond.references_ident(target) || body.iter().any(|s| s.references_ident(target))
            }
            Self::Let { init, .. } => init.as_ref().is_some_and(|e| e.references_ident(target)),
            Self::Assign { lhs, rhs, .. } => lhs == target || rhs.references_ident(target),
            Self::Return(expr) => expr.as_ref().is_some_and(|e| e.references_ident(target)),
            Self::Assert(expr) | Self::Expr(expr) => expr.references_ident(target),
        }
    }
    pub(super) fn assign(
        lhs: impl Into<String>,
        op: impl Into<String>,
        rhs: RustExpr,
    ) -> Self {
        Self::Assign { lhs: lhs.into(), op: op.into(), rhs }
    }

    pub(super) fn render_into(&self, indent: usize, out: &mut Vec<String>) {
        let pad = "    ".repeat(indent);
        match self {
            Self::LineMarker(line) => {
                out.push(format!("{pad}{}{line}", crate::diag::CPP_LINE_MARKER));
            }
            Self::Block(body) => {
                out.push(format!("{pad}{{"));
                for s in body {
                    s.render_into(indent + 1, out);
                }
                out.push(format!("{pad}}}"));
            }
            Self::LabeledBlock { label, body } => {
                out.push(format!("{pad}'{label}: {{"));
                for s in body {
                    s.render_into(indent + 1, out);
                }
                out.push(format!("{pad}}}"));
            }
            Self::InlineBlock(body) => {
                out.push(format!("{pad}{{ {} }}", join_display(body, " ")));
            }
            Self::If { cond, then_body, else_body } => {
                out.push(format!("{pad}if {cond} {{"));
                for s in then_body {
                    s.render_into(indent + 1, out);
                }
                if let Some(el) = else_body {
                    out.push(format!("{pad}}} else {{"));
                    for s in el {
                        s.render_into(indent + 1, out);
                    }
                }
                out.push(format!("{pad}}}"));
            }
            Self::InlineIf { cond, body } => {
                out.push(format!("{pad}if {cond} {{ {} }}", join_display(body, " ")));
            }
            Self::While { label, cond, body } => {
                let pfx = label.as_deref().map(|l| format!("'{l}: ")).unwrap_or_default();
                out.push(format!("{pad}{pfx}while {cond} {{"));
                for s in body {
                    s.render_into(indent + 1, out);
                }
                out.push(format!("{pad}}}"));
            }
            Self::Loop { label, body } => {
                let pfx = label.as_deref().map(|l| format!("'{l}: ")).unwrap_or_default();
                out.push(format!("{pad}{pfx}loop {{"));
                for s in body {
                    s.render_into(indent + 1, out);
                }
                out.push(format!("{pad}}}"));
            }
            Self::Let { pattern, ty, init } => {
                let mut s = format!("{pad}let {pattern}");
                if let Some(ty) = ty {
                    s.push_str(&format!(": {ty}"));
                }
                if let Some(init) = init {
                    s.push_str(&format!(" = {init}"));
                }
                s.push(';');
                out.push(s);
            }
            Self::Assign { lhs, op, rhs } => {
                out.push(format!("{pad}{lhs} {op} {rhs};"));
            }
            Self::Return(None) => {
                out.push(format!("{pad}return;"));
            }
            Self::Return(Some(expr)) => {
                out.push(format!("{pad}return {expr};"));
            }
            Self::Break { label: None } => {
                out.push(format!("{pad}break;"));
            }
            Self::Break { label: Some(lbl) } => {
                out.push(format!("{pad}break '{lbl};"));
            }
            Self::Continue { label: None } => {
                out.push(format!("{pad}continue;"));
            }
            Self::Continue { label: Some(lbl) } => {
                out.push(format!("{pad}continue '{lbl};"));
            }
            Self::Assert(cond) => {
                out.push(format!("{pad}assert!({cond});"));
            }
            Self::Expr(expr) => {
                out.push(format!("{pad}{expr};"));
            }
            Self::Unreachable => {
                out.push(format!("{pad}unreachable!();"));
            }
        }
    }
}

pub(super) fn render_stmts(stmts: &[RustStmt], indent: usize) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts {
        s.render_into(indent, &mut out);
    }
    out
}

pub(super) fn render_block_expr(prefix: &[RustStmt], tail: &str, indent: usize) -> String {
    let mut lines = vec!["{".to_string()];
    for s in prefix {
        s.render_into(indent + 1, &mut lines);
    }
    lines.push(format!("{}{tail}", "    ".repeat(indent + 1)));
    lines.push(format!("{}}}", "    ".repeat(indent)));
    lines.join("\n")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RustFn {
    pub(super) is_pub: bool,
    pub(super) name: String,
    pub(super) params: Vec<FnParam>,
    pub(super) ret: Option<RustType>,
    pub(super) body: Vec<RustStmt>,
}

impl RustFn {
    pub(super) fn render(&self) -> String {
        let vis = if self.is_pub { "pub " } else { "" };
        let params = join_display(&self.params, ", ");
        let ret_annot = match &self.ret {
            Some(ty) => format!(" -> {ty}"),
            None => String::new(),
        };
        let mut lines = vec![format!("{vis}fn {}<'s>({params}){ret_annot} {{", self.name)];
        for s in &self.body {
            s.render_into(1, &mut lines);
        }
        lines.push("}".to_string());
        lines.join("\n")
    }
}

pub(super) struct RustModule {
    pub(super) module_name: String,
    pub(super) fns: Vec<RustFn>,
}

impl RustModule {
    pub(super) fn render(&self) -> String {
        let mut parts = vec![
            "// Automatically generated by //tools/oxidizable.".to_string(),
            "#![forbid(unsafe_code)]".to_string(),
            "#![allow(non_snake_case, non_camel_case_types, unused_variables, unused_parens, dead_code, unused_imports, unused_mut, unreachable_code, unused_labels)]".to_string(),
            format!("use super::{}_ffi::{{*, oxid_runtime::*}};", self.module_name),
        ];
        parts.extend(self.fns.iter().map(RustFn::render));
        format!("{}\n", parts.join("\n\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rebind_lifetime_is_structural_and_ignores_nominal_names() {
        let ty = RustType::cpp_ref(Lifetime::Param(0), "CppType_a0_Widget");
        let rebound = ty.rebind_lifetime(&Lifetime::Param(0), &Lifetime::RET);
        assert_eq!(rebound.to_string(), "CppRef<'a_ret, CppType_a0_Widget>");
        assert!(rebound.contains_lifetime(&Lifetime::RET));
        assert!(!rebound.contains_lifetime(&Lifetime::Param(0)));
        assert!(rebound.has_any_lifetime());
    }

    #[test]
    fn rebind_lifetime_respects_token_boundaries_in_bound_captures() {
        let ty = RustType::CppBound {
            captures: "(CppRef<'a_ret, Foo>, CppRef<'a_ret2, Bar>)".to_string(),
        };
        assert!(ty.contains_lifetime(&Lifetime::RET));
        assert!(!ty.contains_lifetime(&Lifetime::Param(1)));
        let rebound = ty.rebind_lifetime(&Lifetime::RET, &Lifetime::OUT);
        assert_eq!(
            rebound.to_string(),
            "CppBound<(CppRef<'a_out, Foo>, CppRef<'a_ret2, Bar>)>"
        );
    }

    #[test]
    fn render_extern_wrapper_and_ffi_module() {
        let module = FfiModule {
            module_name: "demo".to_string(),
            nominal_structs: vec![("CppType_Foo".to_string(), "*mut ()".to_string())],
            upcasts: vec![
                ("CppType_Sub".to_string(), "CppType_Foo".to_string()),
                ("CppType_Foo".to_string(), "CppType_Foo".to_string()),
            ],
            contract_lines: Vec::new(),
            extern_decls: vec![ExternFnDecl {
                name: "__oxid_thunk_demo_0_0".to_string(),
                params: vec![FnParam::immutable("p0", RustType::usize_ty())],
                ret: Some(RustType::usize_ty()),
            }],
            safe_wrappers: vec![SafeWrapperFn {
                name: "call___oxid_thunk_demo_0_0".to_string(),
                lifetimes: vec![Lifetime::RET],
                params: vec![FnParam::immutable(
                    "p0",
                    RustType::cpp_ref(Lifetime::RET, "CppType_Foo"),
                )],
                ret: Some(RustType::cpp_ref(Lifetime::RET, "CppType_Foo")),
                where_outlives: None,
                body: WrapperBody::WrappedCall {
                    wrapper_ty: "CppRef",
                    callee: "__oxid_thunk_demo_0_0".to_string(),
                    args: vec!["p0.raw()".to_string()],
                },
            }],
            ffi_exports: vec![FfiExportFn {
                symbol: "__oxidized_demo_f".to_string(),
                module_name: "demo".to_string(),
                params: vec![FnParam::immutable("x", RustType::i32_ty())],
                ret: Some(RustType::i32_ty()),
                call_args: vec!["x".to_string()],
                unwrap_ret: false,
            }],
        };
        let rendered = module.render();
        assert!(rendered.contains("pub mod demo_ffi {"));
        assert!(rendered.contains("    pub struct CppType_Foo(pub core::marker::PhantomData<*mut ()>);"));
        assert!(rendered.contains("    impl CppUpcast<CppType_Foo> for CppType_Sub {}"));
        assert!(!rendered.contains("impl CppUpcast<CppType_Foo> for CppType_Foo"));
        assert!(rendered.contains("        fn __oxid_thunk_demo_0_0(p0: usize) -> usize;"));
        assert!(rendered.contains("    pub fn call___oxid_thunk_demo_0_0<'a_ret>(p0: CppRef<'a_ret, CppType_Foo>) -> CppRef<'a_ret, CppType_Foo> {"));
        assert!(rendered.contains("        unsafe { CppRef::from_raw(__oxid_thunk_demo_0_0(p0.raw())) }"));
        assert!(rendered.contains("    #[unsafe(no_mangle)]\n    pub extern \"C\" fn __oxidized_demo_f(x: i32) -> i32 {\n        super::demo::__oxidized_demo_f(x)\n    }"));
    }

    #[test]
    fn render_rust_module_and_structured_statements() {
        let module = RustModule {
            module_name: "demo".to_string(),
            fns: vec![RustFn {
                is_pub: true,
                name: "__oxidized_demo_f".to_string(),
                params: vec![FnParam::mutable("x", RustType::i32_ty())],
                ret: Some(RustType::i32_ty()),
                body: vec![
                    RustStmt::LineMarker(12),
                    RustStmt::LabeledBlock {
                        label: "__oxid_lbl_done".to_string(),
                        body: vec![
                            RustStmt::InlineIf {
                                cond: RustExpr::ident("x")
                                    .binary("!=", RustExpr::literal("0"))
                                    .paren()
                                    .not(),
                                body: vec![InlineStmt::Break {
                                    label: Some("__oxid_lbl_done".to_string()),
                                }],
                            },
                            RustStmt::assign("x", "+=", RustExpr::literal("1i32")),
                        ],
                    },
                    RustStmt::Return(Some(RustExpr::ident("x"))),
                ],
            }],
        };
        let rendered = module.render();
        let expected_fn = concat!(
            "pub fn __oxidized_demo_f<'s>(mut x: i32) -> i32 {\n",
            "    // @cpp:12\n",
            "    '__oxid_lbl_done: {\n",
            "        if !(x != 0) { break '__oxid_lbl_done; }\n",
            "        x += 1i32;\n",
            "    }\n",
            "    return x;\n",
            "}"
        );
        assert!(rendered.contains(expected_fn), "unexpected render:\n{rendered}");
    }

    #[test]
    fn rust_expr_rendering_and_structural_queries() {
        let reborrow = RustExpr::ident("__oxid_this").method("reborrow");
        assert_eq!(reborrow.receiver_ident(), Some("__oxid_this"));
        assert!(reborrow.has_mut_borrow());
        assert_eq!(
            reborrow.strip_no_arg_method("reborrow"),
            Some(&RustExpr::ident("__oxid_this"))
        );

        let upcast = reborrow.clone().upcast("CppType_Base");
        assert_eq!(upcast.to_string(), "__oxid_this.reborrow().upcast::<CppType_Base>()");
        assert!(upcast.ends_with_upcast("CppType_Base"));
        assert!(!upcast.ends_with_upcast("CppType_Other"));
        assert_eq!(upcast.receiver_ident(), Some("__oxid_this"));

        let aliased = RustExpr::call(
            "alias_mut",
            vec![reborrow, RustExpr::ident("other").ref_mut()],
        );
        assert_eq!(aliased.to_string(), "alias_mut(__oxid_this.reborrow(), &mut other)");
        assert_eq!(aliased.receiver_ident(), Some("__oxid_this"));
        assert!(aliased.has_mut_borrow());

        let aliased_other_upcast = RustExpr::call(
            "alias_mut",
            vec![
                RustExpr::ident("other").method("reborrow"),
                RustExpr::ident("__oxid_this").ref_mut(),
            ],
        )
        .upcast("CppType_Base");
        assert_eq!(aliased_other_upcast.receiver_ident(), Some("other"));

        let null_mut = RustExpr::null_ptr(true, "CppType_Foo");
        assert!(null_mut.is_mut_null());
        assert!(null_mut.is_borrow_free_value());
        assert!(RustExpr::literal("4i32").cast(RustType::scalar("u64")).paren().is_borrow_free_value());
        assert_eq!(null_mut.to_string(), "CppMut::<CppType_Foo>::null()");

        let thunk = RustExpr::call_turbofish(
            "super::m_ffi::call___oxid_thunk_m_0_0",
            vec!["'s".to_string()],
            vec![RustExpr::ident("x").method("as_ptr")],
        );
        assert!(thunk.contains_thunk_call());
        assert!(thunk.contains_no_arg_method("as_ptr"));
        assert!(!thunk.contains_no_arg_method("into_ptr"));
        assert!(!thunk.has_mut_borrow());
        assert_eq!(
            thunk.to_string(),
            "super::m_ffi::call___oxid_thunk_m_0_0::<'s>(x.as_ptr())"
        );

        let cast_f64 = RustExpr::BoolLit(true).cast_scalar_paren(true, TypeCategory::Float, "f64");
        assert_eq!(cast_f64.to_string(), "(true as u8 as f64)");

        assert!(aliased.references_ident("__oxid_this"));
        assert!(aliased.references_ident("other"));
        assert!(!aliased.references_ident("reborrow"));
        assert!(!aliased.references_ident("o"));
        assert!(RustExpr::Raw("__oxid_this.as_const()".to_string()).references_ident("__oxid_this"));
        assert!(!RustExpr::Raw("__oxid_this.as_const()".to_string()).has_mut_borrow());
        assert!(RustExpr::Raw("other.reborrow()".to_string()).has_mut_borrow());
        assert!(RustExpr::Raw(
            "{ let mut __oxid_guard_tmp = CppGuardTemporary; __oxid_guard_tmp.borrow_mut() }"
                .to_string()
        )
        .references_ident("__oxid_guard_tmp"));
        assert!(!RustExpr::Raw("super::a_ffi::call_x(ab.a())".to_string()).references_ident("a"));
        assert!(!RustExpr::Raw("CppRef<'a, CppType_a>".to_string()).references_ident("a"));
        assert!(!RustExpr::Raw("a::bar(foo::a())".to_string()).references_ident("a"));
        assert!(RustExpr::BlockExpr {
            prefix: vec![RustStmt::Expr(RustExpr::ident("p").method("as_const"))],
            tail: Some(Box::new(RustExpr::literal("0i32"))),
            base_indent: 0,
        }
        .references_ident("p"));

        let ordered = RustExpr::eval_bindings(
            vec![
                ("a".to_string(), RustExpr::ident("x")),
                ("b".to_string(), RustExpr::ident("y")),
            ],
            RustExpr::ident("a").binary("+", RustExpr::ident("b")).paren(),
            true,
        );
        assert_eq!(
            ordered.to_string(),
            "{ let (a, b) = if any_order() { let a = x; let b = y; (a, b) } else { let b = y; let a = x; (a, b) }; (a + b) }"
        );
        let seq = RustExpr::eval_bindings(
            vec![
                ("a".to_string(), RustExpr::ident("x")),
                ("b".to_string(), RustExpr::ident("y")),
            ],
            RustExpr::ident("a").binary("+", RustExpr::ident("b")).paren(),
            false,
        );
        assert_eq!(seq.to_string(), "{ let a = x; let b = y; (a + b) }");
    }
}
