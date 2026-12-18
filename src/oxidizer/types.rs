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


//! C++ to Rust shadow type classification, function signature descriptors, and
//! nominal Send/Sync markers.

use super::*;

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

    pub(super) fn scalar(category: TypeCategory, rust_scalar_ty: &str) -> Self {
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
pub(super) struct LocalBinding {
    pub(super) rust_name: String,
    pub(super) type_info: TypeInfo,
    pub(super) is_this: bool,
    pub(super) usr: String,
}

#[derive(Clone)]
pub(super) struct OxidizedFuncSig<'tu> {
    pub(super) cursor: Cursor<'tu>,
    pub(super) owner: Option<Cursor<'tu>>,
    pub(super) qname: String,
    pub(super) rust_symbol: String,
    pub(super) ret_info: TypeInfo,
    pub(super) has_this: bool,
    pub(super) this_is_mut: bool,
    /// A const method's non-const pointer or reference result, typed as
    /// the shared view it is in the shadow (`CppPtr` / `CppRef`): the
    /// method promises exclusive access to nothing it reached through a
    /// const `this`, and a caller that mutates through the result is the
    /// one asked (`mutation_through_const_view`).
    pub(super) const_view_result: bool,
    pub(super) this_nominal: String,
    pub(super) this_base_nominals: BTreeSet<String>,
    pub(super) param_infos: Vec<(Cursor<'tu>, TypeInfo)>,
    pub(super) mutated_fields: HashSet<String>,
    pub(super) reassigned_fields: HashSet<String>,
    pub(super) unverified_rawptr_fields: HashSet<String>,
    pub(super) rawptr_field_basis: HashMap<String, &'static str>,
    pub(super) has_local_record_slots: bool,
    /// Locks the caller holds for the call (`EXCLUSIVE_LOCKS_REQUIRED`):
    /// each is an entry parameter `__oxid_held_<lock>` standing for the
    /// held section, and a direct call passes the caller's guard.
    pub(super) locks_required: Vec<String>,
}


pub(super) fn math_builtin_method(name: &str) -> Option<&'static str> {
    match name {
        "round" => Some("round"),
        "floor" => Some("floor"),
        "ceil" => Some("ceil"),
        "trunc" => Some("trunc"),
        "abs" | "fabs" => Some("abs"),
        _ => None,
    }
}


pub(super) fn collect_base_nominals(t: Type<'_>) -> BTreeSet<String> {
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

pub(super) fn classify_type(t: Type<'_>) -> Result<TypeInfo, String> {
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

pub(super) fn classify_param_type(t: Type<'_>) -> Result<TypeInfo, String> {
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
    pub(super) fn join(&mut self, other: NominalMarker) {
        self.send |= other.send;
        self.sync |= other.sync;
        if self.composed.is_none() {
            self.composed = other.composed;
        }
    }

    /// A marked record: `*mut ()` is neither; `Cell<()>` is `Send` only;
    /// `MutexGuard` is `Sync` only; `()` is both. An unmarked record is
    /// its composed member tuple when it has one, else `*mut ()`.
    pub(super) fn phantom(&self) -> String {
        match (self.send, self.sync, &self.composed) {
            (false, false, Some(c)) => c.clone(),
            (false, false, None) => "*mut ()".to_string(),
            (true, false, _) => "core::cell::Cell<()>".to_string(),
            (false, true, _) => "std::sync::MutexGuard<'static, ()>".to_string(),
            (true, true, _) => "()".to_string(),
        }
    }
}
