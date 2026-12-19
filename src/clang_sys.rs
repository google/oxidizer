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

use std::ffi::{c_char, c_int, c_longlong, c_uint, c_ulonglong, c_void, CStr, CString};
use std::marker::PhantomData;
use std::ptr;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct CursorKind(pub i32);

impl CursorKind {
    pub const UNEXPOSED_DECL: Self = Self(1);
    pub const STRUCT_DECL: Self = Self(2);
    pub const UNION_DECL: Self = Self(3);
    pub const CLASS_DECL: Self = Self(4);
    pub const ENUM_DECL: Self = Self(5);
    pub const FIELD_DECL: Self = Self(6);
    pub const ENUM_CONSTANT_DECL: Self = Self(7);
    pub const FUNCTION_DECL: Self = Self(8);
    pub const VAR_DECL: Self = Self(9);
    pub const PARM_DECL: Self = Self(10);
    pub const TYPEDEF_DECL: Self = Self(20);
    pub const CXX_METHOD: Self = Self(21);
    pub const NAMESPACE: Self = Self(22);
    pub const LINKAGE_SPEC: Self = Self(23);
    pub const CONSTRUCTOR: Self = Self(24);
    pub const DESTRUCTOR: Self = Self(25);
    pub const CONVERSION_FUNCTION: Self = Self(26);
    pub const TEMPLATE_TYPE_PARAMETER: Self = Self(27);
    pub const TEMPLATE_NON_TYPE_PARAMETER: Self = Self(28);
    pub const TEMPLATE_TEMPLATE_PARAMETER: Self = Self(29);
    pub const FUNCTION_TEMPLATE: Self = Self(30);
    pub const CLASS_TEMPLATE_PARTIAL_SPECIALIZATION: Self = Self(32);
    pub const CLASS_TEMPLATE: Self = Self(31);
    pub const NAMESPACE_ALIAS: Self = Self(33);
    pub const USING_DIRECTIVE: Self = Self(34);
    pub const USING_DECLARATION: Self = Self(35);
    pub const TYPE_ALIAS_DECL: Self = Self(36);
    pub const TYPE_REF: Self = Self(43);
    pub const CXX_BASE_SPECIFIER: Self = Self(44);
    pub const TEMPLATE_REF: Self = Self(45);
    pub const NAMESPACE_REF: Self = Self(46);
    pub const MEMBER_REF: Self = Self(47);
    pub const VARIABLE_REF: Self = Self(50);
    pub const NO_DECL_FOUND: Self = Self(71);
    pub const UNEXPOSED_EXPR: Self = Self(100);
    pub const DECL_REF_EXPR: Self = Self(101);
    pub const MEMBER_REF_EXPR: Self = Self(102);
    pub const CALL_EXPR: Self = Self(103);
    pub const INTEGER_LITERAL: Self = Self(106);
    pub const FLOATING_LITERAL: Self = Self(107);
    pub const STRING_LITERAL: Self = Self(109);
    pub const CHARACTER_LITERAL: Self = Self(110);
    pub const PAREN_EXPR: Self = Self(111);
    pub const UNARY_OPERATOR: Self = Self(112);
    pub const ARRAY_SUBSCRIPT_EXPR: Self = Self(113);
    pub const BINARY_OPERATOR: Self = Self(114);
    pub const COMPOUND_ASSIGN_OPERATOR: Self = Self(115);
    pub const CONDITIONAL_OPERATOR: Self = Self(116);
    pub const CSTYLE_CAST_EXPR: Self = Self(117);
    pub const INIT_LIST_EXPR: Self = Self(119);
    pub const STMT_EXPR: Self = Self(121);
    pub const GNU_NULL_EXPR: Self = Self(123);
    pub const CXX_STATIC_CAST_EXPR: Self = Self(124);
    pub const CXX_DYNAMIC_CAST_EXPR: Self = Self(125);
    pub const CXX_REINTERPRET_CAST_EXPR: Self = Self(126);
    pub const CXX_CONST_CAST_EXPR: Self = Self(127);
    pub const CXX_FUNCTIONAL_CAST_EXPR: Self = Self(128);
    pub const COMPOUND_LITERAL_EXPR: Self = Self(122);
    pub const CXX_TEMPORARY_OBJECT_EXPR: Self = Self(129);
    pub const CXX_BOOL_LITERAL_EXPR: Self = Self(130);
    pub const CXX_NULL_PTR_LITERAL_EXPR: Self = Self(131);
    pub const CXX_THIS_EXPR: Self = Self(132);
    pub const CXX_THROW_EXPR: Self = Self(133);
    pub const CXX_NEW_EXPR: Self = Self(134);
    pub const CXX_DELETE_EXPR: Self = Self(135);
    pub const UNARY_EXPR: Self = Self(136);
    pub const SIZE_OF_PACK_EXPR: Self = Self(143);
    pub const LAMBDA_EXPR: Self = Self(144);
    pub const OBJC_AVAILABILITY_CHECK_EXPR: Self = Self(148);
    pub const CONCEPT_SPECIALIZATION_EXPR: Self = Self(153);
    pub const CXX_PAREN_LIST_INIT_EXPR: Self = Self(155);
    pub const UNEXPOSED_STMT: Self = Self(200);
    pub const LABEL_STMT: Self = Self(201);
    pub const COMPOUND_STMT: Self = Self(202);
    pub const CASE_STMT: Self = Self(203);
    pub const DEFAULT_STMT: Self = Self(204);
    pub const IF_STMT: Self = Self(205);
    pub const SWITCH_STMT: Self = Self(206);
    pub const WHILE_STMT: Self = Self(207);
    pub const DO_STMT: Self = Self(208);
    pub const FOR_STMT: Self = Self(209);
    pub const GOTO_STMT: Self = Self(210);
    pub const INDIRECT_GOTO_STMT: Self = Self(211);
    pub const CONTINUE_STMT: Self = Self(212);
    pub const BREAK_STMT: Self = Self(213);
    pub const RETURN_STMT: Self = Self(214);
    pub const ASM_STMT: Self = Self(215);
    pub const CXX_FOR_RANGE_STMT: Self = Self(225);
    pub const NULL_STMT: Self = Self(230);
    pub const DECL_STMT: Self = Self(231);
    pub const TRANSLATION_UNIT: Self = Self(350);
    pub const UNEXPOSED_ATTR: Self = Self(400);
    pub const STATIC_ASSERT: Self = Self(602);
    pub const FRIEND_DECL: Self = Self(603);
    pub const ANNOTATE_ATTR: Self = Self(406);

    pub fn is_attribute(self) -> bool {
        (400..500).contains(&self.0)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeKind(pub i32);

impl TypeKind {
    pub const INVALID: Self = Self(0);
    pub const UNEXPOSED: Self = Self(1);
    pub const VOID: Self = Self(2);
    pub const BOOL: Self = Self(3);
    pub const CHAR_U: Self = Self(4);
    pub const UCHAR: Self = Self(5);
    pub const CHAR16: Self = Self(6);
    pub const CHAR32: Self = Self(7);
    pub const USHORT: Self = Self(8);
    pub const UINT: Self = Self(9);
    pub const ULONG: Self = Self(10);
    pub const ULONGLONG: Self = Self(11);
    pub const UINT128: Self = Self(12);
    pub const CHAR_S: Self = Self(13);
    pub const SCHAR: Self = Self(14);
    pub const WCHAR: Self = Self(15);
    pub const SHORT: Self = Self(16);
    pub const INT: Self = Self(17);
    pub const LONG: Self = Self(18);
    pub const LONGLONG: Self = Self(19);
    pub const INT128: Self = Self(20);
    pub const FLOAT: Self = Self(21);
    pub const DOUBLE: Self = Self(22);
    pub const LONGDOUBLE: Self = Self(23);
    pub const NULLPTR: Self = Self(24);
    pub const DEPENDENT: Self = Self(26);
    pub const POINTER: Self = Self(101);
    pub const BLOCKPOINTER: Self = Self(102);
    pub const LVALUEREFERENCE: Self = Self(103);
    pub const RVALUEREFERENCE: Self = Self(104);
    pub const RECORD: Self = Self(105);
    pub const ENUM: Self = Self(106);
    pub const TYPEDEF: Self = Self(107);
    pub const FUNCTIONNOPROTO: Self = Self(110);
    pub const FUNCTIONPROTO: Self = Self(111);
    pub const CONSTANTARRAY: Self = Self(112);
    pub const VECTOR: Self = Self(113);
    pub const INCOMPLETEARRAY: Self = Self(114);
    pub const VARIABLEARRAY: Self = Self(115);
    pub const MEMBERPOINTER: Self = Self(117);
    pub const ATOMIC: Self = Self(177);
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TokenKind(pub u32);

impl TokenKind {
    pub const COMMENT: Self = Self(4);
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct AccessSpecifier(pub u32);

impl AccessSpecifier {
    pub const PUBLIC: Self = Self(1);
    pub const PRIVATE: Self = Self(3);
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct StorageClass(pub u32);

impl StorageClass {
    pub const STATIC: Self = Self(3);
}

#[derive(Copy, Clone, Debug)]
pub enum EvalVal {
    Int(i64),
    Uint(u64),
    Float(f64),
}

#[repr(C)]
#[derive(Copy, Clone)]
struct CXString {
    data: *const c_void,
    private_flags: c_uint,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct CXSourceLocation {
    ptr_data: [*const c_void; 2],
    int_data: c_uint,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct CXSourceRange {
    ptr_data: [*const c_void; 2],
    begin_int_data: c_uint,
    end_int_data: c_uint,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct CXCursor {
    kind: c_int,
    xdata: c_int,
    data: [*const c_void; 3],
}

#[repr(C)]
#[derive(Copy, Clone)]
struct CXType {
    kind: c_int,
    data: [*const c_void; 2],
}

#[repr(C)]
#[derive(Copy, Clone)]
struct CXToken {
    int_data: [c_uint; 4],
    ptr_data: *mut c_void,
}

type CXIndex = *mut c_void;
type CXTranslationUnit = *mut c_void;
type CXFile = *mut c_void;
type CXDiagnostic = *mut c_void;
type CXCursorVisitor = extern "C" fn(CXCursor, CXCursor, *mut c_void) -> c_int;
type CXFieldVisitor = extern "C" fn(CXCursor, *mut c_void) -> c_int;

unsafe extern "C" {
    fn clang_createIndex(
        exclude_declarations_from_pch: c_int,
        display_diagnostics: c_int,
    ) -> CXIndex;
    fn clang_disposeIndex(index: CXIndex);
    fn clang_parseTranslationUnit(
        index: CXIndex,
        source_filename: *const c_char,
        command_line_args: *const *const c_char,
        num_command_line_args: c_int,
        unsaved_files: *mut c_void,
        num_unsaved_files: c_uint,
        options: c_uint,
    ) -> CXTranslationUnit;
    fn clang_disposeTranslationUnit(tu: CXTranslationUnit);
    fn clang_getTranslationUnitCursor(tu: CXTranslationUnit) -> CXCursor;

    fn clang_getNumDiagnostics(tu: CXTranslationUnit) -> c_uint;
    fn clang_getDiagnostic(tu: CXTranslationUnit, index: c_uint) -> CXDiagnostic;
    fn clang_disposeDiagnostic(diag: CXDiagnostic);
    fn clang_getDiagnosticSeverity(diag: CXDiagnostic) -> c_int;
    fn clang_getDiagnosticSpelling(diag: CXDiagnostic) -> CXString;

    fn clang_getCString(string: CXString) -> *const c_char;
    fn clang_disposeString(string: CXString);

    fn clang_getNullCursor() -> CXCursor;
    fn clang_equalCursors(c1: CXCursor, c2: CXCursor) -> c_uint;
    fn clang_hashCursor(c: CXCursor) -> c_uint;
    fn clang_getCursorSpelling(c: CXCursor) -> CXString;
    fn clang_getCursorDisplayName(c: CXCursor) -> CXString;
    fn clang_getCursorUSR(c: CXCursor) -> CXString;
    fn clang_getCursorLocation(c: CXCursor) -> CXSourceLocation;
    fn clang_getCursorExtent(c: CXCursor) -> CXSourceRange;
    fn clang_getCursorSemanticParent(c: CXCursor) -> CXCursor;
    fn clang_getCursorReferenced(c: CXCursor) -> CXCursor;
    fn clang_getCursorDefinition(c: CXCursor) -> CXCursor;
    fn clang_getCanonicalCursor(c: CXCursor) -> CXCursor;
    fn clang_isCursorDefinition(c: CXCursor) -> c_uint;
    fn clang_getSpecializedCursorTemplate(c: CXCursor) -> CXCursor;
    fn clang_CXXMethod_isConst(c: CXCursor) -> c_uint;
    fn clang_CXXMethod_isDeleted(c: CXCursor) -> c_uint;
    fn clang_CXXMethod_isStatic(c: CXCursor) -> c_uint;
    fn clang_CXXConstructor_isCopyConstructor(c: CXCursor) -> c_uint;
    fn clang_CXXConstructor_isMoveConstructor(c: CXCursor) -> c_uint;
    fn clang_CXXMethod_isDefaulted(c: CXCursor) -> c_uint;
    fn clang_CXXField_isMutable(c: CXCursor) -> c_uint;
    fn clang_Cursor_isInlineNamespace(c: CXCursor) -> c_uint;
    fn clang_CXXMethod_isVirtual(c: CXCursor) -> c_uint;
    fn clang_getOverriddenCursors(c: CXCursor, overridden: *mut *mut CXCursor, num: *mut c_uint);
    fn clang_disposeOverriddenCursors(overridden: *mut CXCursor);
    fn clang_getCXXAccessSpecifier(c: CXCursor) -> c_uint;
    fn clang_Cursor_getStorageClass(c: CXCursor) -> c_uint;
    fn clang_getCursorLinkage(c: CXCursor) -> c_int;
    fn clang_getCursorTLSKind(c: CXCursor) -> c_int;
    fn clang_Cursor_Evaluate(c: CXCursor) -> *mut c_void;
    fn clang_EvalResult_getKind(r: *mut c_void) -> c_int;
    fn clang_EvalResult_isUnsignedInt(r: *mut c_void) -> c_uint;
    fn clang_EvalResult_getAsUnsigned(r: *mut c_void) -> c_ulonglong;
    fn clang_EvalResult_getAsLongLong(r: *mut c_void) -> c_longlong;
    fn clang_EvalResult_getAsDouble(r: *mut c_void) -> std::ffi::c_double;
    fn clang_EvalResult_dispose(r: *mut c_void);
    fn clang_getCursorType(c: CXCursor) -> CXType;
    fn clang_getCursorResultType(c: CXCursor) -> CXType;
    fn clang_Cursor_getNumArguments(c: CXCursor) -> c_int;
    fn clang_Cursor_getArgument(c: CXCursor, i: c_uint) -> CXCursor;
    fn clang_Cursor_getNumTemplateArguments(c: CXCursor) -> c_int;
    fn clang_Cursor_getTemplateArgumentType(c: CXCursor, i: c_uint) -> CXType;
    fn clang_Cursor_getTemplateArgumentKind(c: CXCursor, i: c_uint) -> c_uint;
    fn clang_Cursor_getTemplateArgumentValue(c: CXCursor, i: c_uint) -> c_longlong;
    fn clang_getEnumDeclIntegerType(c: CXCursor) -> CXType;
    fn clang_getEnumConstantDeclValue(c: CXCursor) -> c_longlong;
    fn clang_getEnumConstantDeclUnsignedValue(c: CXCursor) -> c_ulonglong;
    fn clang_getCursorBinaryOperatorKind(c: CXCursor) -> c_int;
    fn clang_getBinaryOperatorKindSpelling(kind: c_int) -> CXString;
    fn clang_getCursorUnaryOperatorKind(c: CXCursor) -> c_int;
    fn clang_getUnaryOperatorKindSpelling(kind: c_int) -> CXString;
    fn clang_visitChildren(
        parent: CXCursor,
        visitor: CXCursorVisitor,
        client_data: *mut c_void,
    ) -> c_uint;

    fn clang_getTypeSpelling(t: CXType) -> CXString;
    fn clang_getCanonicalType(t: CXType) -> CXType;
    fn clang_isConstQualifiedType(t: CXType) -> c_uint;
    fn clang_getPointeeType(t: CXType) -> CXType;
    fn clang_getResultType(t: CXType) -> CXType;
    fn clang_getTypeDeclaration(t: CXType) -> CXCursor;
    fn clang_getArrayElementType(t: CXType) -> CXType;
    fn clang_Type_getSizeOf(t: CXType) -> c_longlong;
    fn clang_Type_getNumTemplateArguments(t: CXType) -> c_int;
    fn clang_Type_getTemplateArgumentAsType(t: CXType, i: c_uint) -> CXType;
    fn clang_Type_getValueType(t: CXType) -> CXType;
    fn clang_Type_visitFields(t: CXType, visitor: CXFieldVisitor, client_data: *mut c_void) -> c_uint;
    fn clang_visitCXXBaseClasses(t: CXType, visitor: CXFieldVisitor, client_data: *mut c_void) -> c_uint;
    fn clang_visitCXXMethods(t: CXType, visitor: CXFieldVisitor, client_data: *mut c_void) -> c_uint;

    fn clang_getRangeStart(range: CXSourceRange) -> CXSourceLocation;
    fn clang_getRangeEnd(range: CXSourceRange) -> CXSourceLocation;
    fn clang_Location_isInSystemHeader(location: CXSourceLocation) -> c_int;
    fn clang_Cursor_getTranslationUnit(c: CXCursor) -> CXTranslationUnit;
    fn clang_getInstantiationLocation(
        location: CXSourceLocation,
        file: *mut CXFile,
        line: *mut c_uint,
        column: *mut c_uint,
        offset: *mut c_uint,
    );
    fn clang_getSpellingLocation(
        location: CXSourceLocation,
        file: *mut CXFile,
        line: *mut c_uint,
        column: *mut c_uint,
        offset: *mut c_uint,
    );
    fn clang_getFileName(file: CXFile) -> CXString;

    fn clang_tokenize(
        tu: CXTranslationUnit,
        range: CXSourceRange,
        tokens: *mut *mut CXToken,
        num_tokens: *mut c_uint,
    );
    fn clang_getTokenKind(token: CXToken) -> c_uint;
    fn clang_getTokenSpelling(tu: CXTranslationUnit, token: CXToken) -> CXString;
    fn clang_getTokenExtent(tu: CXTranslationUnit, token: CXToken) -> CXSourceRange;
    fn clang_disposeTokens(tu: CXTranslationUnit, tokens: *mut CXToken, num_tokens: c_uint);

    fn clang_getInclusions(
        tu: CXTranslationUnit,
        visitor: CXInclusionVisitor,
        client_data: *mut c_void,
    );
}

type CXInclusionVisitor = extern "C" fn(CXFile, *mut CXSourceLocation, c_uint, *mut c_void);

extern "C" fn collect_inclusions_visitor(
    file: CXFile,
    _stack: *mut CXSourceLocation,
    _depth: c_uint,
    data: *mut c_void,
) {
    let out = unsafe { &mut *(data as *mut Vec<String>) };
    if file.is_null() {
        return;
    }
    let name = cxstring_to_string(unsafe { clang_getFileName(file) });
    if !name.is_empty() {
        out.push(name);
    }
}

fn cxstring_to_string(s: CXString) -> String {
    unsafe {
        let ptr = clang_getCString(s);
        let out = if ptr.is_null() {
            String::new()
        } else {
            CStr::from_ptr(ptr).to_string_lossy().into_owned()
        };
        clang_disposeString(s);
        out
    }
}

fn unpack_location(loc: CXSourceLocation) -> (Option<String>, u32, u32, u32) {
    unsafe {
        let mut file: CXFile = ptr::null_mut();
        let mut line: c_uint = 0;
        let mut col: c_uint = 0;
        let mut offset: c_uint = 0;
        clang_getInstantiationLocation(loc, &mut file, &mut line, &mut col, &mut offset);
        let file_name = if file.is_null() {
            None
        } else {
            let s = cxstring_to_string(clang_getFileName(file));
            if s.is_empty() {
                None
            } else {
                Some(s)
            }
        };
        (file_name, line, col, offset)
    }
}

pub struct Index {
    raw: CXIndex,
}

impl Index {
    pub fn create() -> Self {
        let raw = unsafe { clang_createIndex(0, 0) };
        assert!(!raw.is_null(), "clang_createIndex returned null");
        Self { raw }
    }

    pub fn parse<'idx>(
        &'idx self,
        path: &str,
        args: &[String],
    ) -> Result<TranslationUnit<'idx>, String> {
        let c_path = CString::new(path).map_err(|e| e.to_string())?;
        let c_args: Vec<CString> =
            args.iter().filter_map(|a| CString::new(a.as_str()).ok()).collect();
        let c_arg_ptrs: Vec<*const c_char> = c_args.iter().map(|a| a.as_ptr()).collect();
        // PARSE_DETAILED_PROCESSING_RECORD = 1
        let raw = unsafe {
            clang_parseTranslationUnit(
                self.raw,
                c_path.as_ptr(),
                if c_arg_ptrs.is_empty() { ptr::null() } else { c_arg_ptrs.as_ptr() },
                c_arg_ptrs.len() as c_int,
                ptr::null_mut(),
                0,
                1,
            )
        };
        if raw.is_null() {
            return Err(format!("Failed to parse translation unit: {path}"));
        }
        Ok(TranslationUnit { raw, _index: PhantomData })
    }
}

impl Drop for Index {
    fn drop(&mut self) {
        unsafe {
            clang_disposeIndex(self.raw);
        }
    }
}

pub struct TranslationUnit<'idx> {
    raw: CXTranslationUnit,
    _index: PhantomData<&'idx Index>,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub spelling: String,
    pub start_offset: u32,
    pub end_offset: u32,
}

impl<'idx> TranslationUnit<'idx> {
    pub fn cursor(&self) -> Cursor<'_> {
        let raw = unsafe { clang_getTranslationUnitCursor(self.raw) };
        Cursor { raw, _tu: PhantomData }
    }

    pub fn error_diagnostics(&self) -> Vec<String> {
        let mut errors = Vec::new();
        unsafe {
            let n = clang_getNumDiagnostics(self.raw);
            for i in 0..n {
                let d = clang_getDiagnostic(self.raw, i);
                if d.is_null() {
                    continue;
                }
                let sev = clang_getDiagnosticSeverity(d);
                if sev >= 3 {
                    errors.push(cxstring_to_string(clang_getDiagnosticSpelling(d)));
                }
                clang_disposeDiagnostic(d);
            }
        }
        errors
    }

    /// Every file the preprocessor read for this TU, including the main
    /// file and `-include`d headers, in first-inclusion order.
    pub fn included_files(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        unsafe {
            clang_getInclusions(
                self.raw,
                collect_inclusions_visitor,
                &mut out as *mut Vec<String> as *mut c_void,
            );
        }
        out
    }

    pub fn tokens(&self, extent: SourceRange) -> Vec<Token> {
        let mut out = Vec::new();
        unsafe {
            let mut toks_ptr: *mut CXToken = ptr::null_mut();
            let mut count: c_uint = 0;
            clang_tokenize(self.raw, extent.raw, &mut toks_ptr, &mut count);
            if count == 0 || toks_ptr.is_null() {
                return out;
            }
            let slice = std::slice::from_raw_parts(toks_ptr, count as usize);
            out.reserve(count as usize);
            for &t in slice {
                let kind = TokenKind(clang_getTokenKind(t));
                let spelling = cxstring_to_string(clang_getTokenSpelling(self.raw, t));
                let ext = clang_getTokenExtent(self.raw, t);
                let (_, _, _, start_offset) = unpack_location(clang_getRangeStart(ext));
                let (_, _, _, end_offset) = unpack_location(clang_getRangeEnd(ext));
                out.push(Token { kind, spelling, start_offset, end_offset });
            }
            clang_disposeTokens(self.raw, toks_ptr, count);
        }
        out
    }
}

impl Drop for TranslationUnit<'_> {
    fn drop(&mut self) {
        unsafe {
            clang_disposeTranslationUnit(self.raw);
        }
    }
}

#[derive(Clone, Debug)]
pub struct SourceLocation {
    pub file: Option<String>,
    pub line: u32,
    pub column: u32,
    pub offset: u32,
}

#[derive(Copy, Clone)]
pub struct SourceRange {
    pub start_offset: u32,
    pub end_offset: u32,
    pub start_line: u32,
    pub end_line: u32,
    raw: CXSourceRange,
}

pub type CursorKey = (u32, u32, u32, i32);

#[derive(Copy, Clone)]
pub struct Cursor<'tu> {
    raw: CXCursor,
    _tu: PhantomData<&'tu ()>,
}

extern "C" fn collect_member_visitor(member: CXCursor, client_data: *mut c_void) -> c_int {
    unsafe {
        let vec = &mut *(client_data as *mut Vec<CXCursor>);
        if clang_equalCursors(member, clang_getNullCursor()) == 0 {
            vec.push(member);
        }
    }
    1 // CXVisit_Continue
}

extern "C" fn collect_children_visitor(
    child: CXCursor,
    _parent: CXCursor,
    client_data: *mut c_void,
) -> c_int {
    unsafe {
        let vec = &mut *(client_data as *mut Vec<CXCursor>);
        if clang_equalCursors(child, clang_getNullCursor()) == 0 {
            vec.push(child);
        }
    }
    1 // CXChildVisit_Continue
}

impl<'tu> Cursor<'tu> {
    fn from_raw(raw: CXCursor) -> Option<Self> {
        unsafe {
            if clang_equalCursors(raw, clang_getNullCursor()) != 0 {
                None
            } else {
                Some(Self { raw, _tu: PhantomData })
            }
        }
    }

    pub fn kind(&self) -> CursorKind {
        CursorKind(self.raw.kind)
    }

    pub fn spelling(&self) -> String {
        unsafe { cxstring_to_string(clang_getCursorSpelling(self.raw)) }
    }

    pub fn displayname(&self) -> String {
        unsafe { cxstring_to_string(clang_getCursorDisplayName(self.raw)) }
    }

    pub fn usr(&self) -> String {
        unsafe { cxstring_to_string(clang_getCursorUSR(self.raw)) }
    }

    pub fn binary_operator_spelling(&self) -> String {
        unsafe {
            let kind = clang_getCursorBinaryOperatorKind(self.raw);
            cxstring_to_string(clang_getBinaryOperatorKindSpelling(kind))
        }
    }

    pub fn unary_operator_spelling(&self) -> String {
        unsafe {
            let kind = clang_getCursorUnaryOperatorKind(self.raw);
            cxstring_to_string(clang_getUnaryOperatorKindSpelling(kind))
        }
    }

    pub fn location(&self) -> SourceLocation {
        let loc = unsafe { clang_getCursorLocation(self.raw) };
        let (file, line, column, offset) = unpack_location(loc);
        SourceLocation { file, line, column, offset }
    }

    pub fn spelling_location(&self) -> SourceLocation {
        unsafe {
            let loc = clang_getCursorLocation(self.raw);
            let mut file: CXFile = ptr::null_mut();
            let mut line: c_uint = 0;
            let mut column: c_uint = 0;
            let mut offset: c_uint = 0;
            clang_getSpellingLocation(loc, &mut file, &mut line, &mut column, &mut offset);
            let file_name = if file.is_null() {
                None
            } else {
                let s = cxstring_to_string(clang_getFileName(file));
                if s.is_empty() { None } else { Some(s) }
            };
            SourceLocation { file: file_name, line, column, offset }
        }
    }

    pub fn is_in_system_header(&self) -> bool {
        unsafe { clang_Location_isInSystemHeader(clang_getCursorLocation(self.raw)) != 0 }
    }

    pub fn extent(&self) -> SourceRange {
        unsafe {
            let raw = clang_getCursorExtent(self.raw);
            let (_, start_line, _, start_offset) = unpack_location(clang_getRangeStart(raw));
            let (_, end_line, _, end_offset) = unpack_location(clang_getRangeEnd(raw));
            SourceRange { start_offset, end_offset, start_line, end_line, raw }
        }
    }

    pub fn tokens(&self) -> Vec<Token> {
        let mut out = Vec::new();
        unsafe {
            let tu = clang_Cursor_getTranslationUnit(self.raw);
            if tu.is_null() {
                return out;
            }
            let extent = clang_getCursorExtent(self.raw);
            let mut toks_ptr: *mut CXToken = ptr::null_mut();
            let mut count: c_uint = 0;
            clang_tokenize(tu, extent, &mut toks_ptr, &mut count);
            if count == 0 || toks_ptr.is_null() {
                return out;
            }
            let slice = std::slice::from_raw_parts(toks_ptr, count as usize);
            out.reserve(count as usize);
            for &t in slice {
                let kind = TokenKind(clang_getTokenKind(t));
                let spelling = cxstring_to_string(clang_getTokenSpelling(tu, t));
                let ext = clang_getTokenExtent(tu, t);
                let (_, _, _, start_offset) = unpack_location(clang_getRangeStart(ext));
                let (_, _, _, end_offset) = unpack_location(clang_getRangeEnd(ext));
                out.push(Token { kind, spelling, start_offset, end_offset });
            }
            clang_disposeTokens(tu, toks_ptr, count);
        }
        out
    }

    pub fn attr_name(&self) -> Option<String> {
        if self.kind() == CursorKind::ANNOTATE_ATTR {
            return Some(self.spelling());
        }
        if self.kind() == CursorKind::UNEXPOSED_ATTR {
            let toks = self.tokens();
            if toks.len() >= 3 && toks[1].spelling == "::" {
                let ns = toks[0].spelling.as_str();
                let name = toks[2].spelling.as_str();
                if matches!(ns, "gsl" | "clang" | "rust") {
                    return Some(format!("{ns}::{name}"));
                }
            }
            if let Some(first) = toks.first() {
                match first.spelling.as_str() {
                    "GSL_POINTER" | "PA_GSL_POINTER" => return Some("gsl::Pointer".to_string()),
                    "GSL_OWNER" => return Some("gsl::Owner".to_string()),
                    "LIFETIME_BOUND" | "ABSL_ATTRIBUTE_LIFETIME_BOUND" => {
                        return Some("clang::lifetimebound".to_string());
                    }
                    "noescape" | "NOESCAPE" | "ABSL_ATTRIBUTE_NOESCAPE" => {
                        return Some("clang::noescape".to_string());
                    }
                    _ => {}
                }
            }
            if toks.iter().any(|t| t.spelling == "noescape") {
                return Some("clang::noescape".to_string());
            }
            if toks.iter().any(|t| t.spelling == "lifetimebound") {
                return Some("clang::lifetimebound".to_string());
            }
        }
        None
    }

    pub fn hash(&self) -> u32 {
        unsafe { clang_hashCursor(self.raw) }
    }

    pub fn key(&self) -> CursorKey {
        let ext = self.extent();
        (self.hash(), ext.start_offset, ext.end_offset, self.raw.kind)
    }

    pub fn semantic_parent(&self) -> Option<Cursor<'tu>> {
        unsafe { Self::from_raw(clang_getCursorSemanticParent(self.raw)) }
    }

    pub fn referenced(&self) -> Option<Cursor<'tu>> {
        unsafe { Self::from_raw(clang_getCursorReferenced(self.raw)) }
    }

    pub fn definition(&self) -> Option<Cursor<'tu>> {
        unsafe { Self::from_raw(clang_getCursorDefinition(self.raw)) }
    }

    /// The first declaration of the entity (the in-class one for a
    /// method defined out of line).
    pub fn canonical(&self) -> Cursor<'tu> {
        unsafe { Self::from_raw(clang_getCanonicalCursor(self.raw)) }.unwrap_or(*self)
    }

    pub fn is_definition(&self) -> bool {
        unsafe { clang_isCursorDefinition(self.raw) != 0 }
    }

    pub fn specialized_template(&self) -> Option<Cursor<'tu>> {
        unsafe { Self::from_raw(clang_getSpecializedCursorTemplate(self.raw)) }
    }

    pub fn is_const_method(&self) -> bool {
        unsafe { clang_CXXMethod_isConst(self.raw) != 0 }
    }

    pub fn is_deleted_method(&self) -> bool {
        unsafe { clang_CXXMethod_isDeleted(self.raw) != 0 }
    }

    pub fn is_static_method(&self) -> bool {
        unsafe { clang_CXXMethod_isStatic(self.raw) != 0 }
    }

    pub fn is_copy_constructor(&self) -> bool {
        unsafe { clang_CXXConstructor_isCopyConstructor(self.raw) != 0 }
    }

    pub fn is_move_constructor(&self) -> bool {
        unsafe { clang_CXXConstructor_isMoveConstructor(self.raw) != 0 }
    }

    /// True for `= default` and for an implicitly declared special member.
    pub fn is_defaulted_method(&self) -> bool {
        unsafe { clang_CXXMethod_isDefaulted(self.raw) != 0 }
    }

    pub fn is_mutable_field(&self) -> bool {
        unsafe { clang_CXXField_isMutable(self.raw) != 0 }
    }

    pub fn is_inline_namespace(&self) -> bool {
        unsafe { clang_Cursor_isInlineNamespace(self.raw) != 0 }
    }

    pub fn is_virtual_method(&self) -> bool {
        unsafe { clang_CXXMethod_isVirtual(self.raw) != 0 }
    }

    pub fn is_tu_local_linkage(&self) -> bool {
        let l = unsafe { clang_getCursorLinkage(self.raw) };
        matches!(l, 1..=3)
    }

    pub fn is_thread_local(&self) -> bool {
        unsafe { clang_getCursorTLSKind(self.raw) != 0 }
    }

    pub fn evaluate(&self) -> Option<EvalVal> {
        unsafe {
            let r = clang_Cursor_Evaluate(self.raw);
            if r.is_null() {
                return None;
            }
            let val = match clang_EvalResult_getKind(r) {
                1 => {
                    if clang_EvalResult_isUnsignedInt(r) != 0 {
                        Some(EvalVal::Uint(clang_EvalResult_getAsUnsigned(r) as u64))
                    } else {
                        Some(EvalVal::Int(clang_EvalResult_getAsLongLong(r) as i64))
                    }
                }
                2 => Some(EvalVal::Float(clang_EvalResult_getAsDouble(r))),
                _ => None,
            };
            clang_EvalResult_dispose(r);
            val
        }
    }

    /// The methods this method directly overrides (one per base that
    /// declares it).
    pub fn overridden_methods(&self) -> Vec<Cursor<'tu>> {
        unsafe {
            let mut ptr: *mut CXCursor = std::ptr::null_mut();
            let mut n: c_uint = 0;
            clang_getOverriddenCursors(self.raw, &mut ptr, &mut n);
            if ptr.is_null() {
                return Vec::new();
            }
            let out = (0..n as usize).filter_map(|i| Self::from_raw(*ptr.add(i))).collect();
            clang_disposeOverriddenCursors(ptr);
            out
        }
    }

    pub fn access_specifier(&self) -> AccessSpecifier {
        AccessSpecifier(unsafe { clang_getCXXAccessSpecifier(self.raw) })
    }

    pub fn storage_class(&self) -> StorageClass {
        StorageClass(unsafe { clang_Cursor_getStorageClass(self.raw) })
    }

    pub fn ty(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_getCursorType(self.raw) }, _tu: PhantomData }
    }

    pub fn result_type(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_getCursorResultType(self.raw) }, _tu: PhantomData }
    }

    pub fn arguments(&self) -> Vec<Cursor<'tu>> {
        unsafe {
            let n = clang_Cursor_getNumArguments(self.raw);
            if n <= 0 {
                return Vec::new();
            }
            let mut out = Vec::with_capacity(n as usize);
            for i in 0..(n as u32) {
                if let Some(c) = Self::from_raw(clang_Cursor_getArgument(self.raw, i)) {
                    out.push(c);
                }
            }
            out
        }
    }

    /// Type arguments of a function template specialization; empty for
    /// anything that is not a function declaration.
    pub fn template_argument_types(&self) -> Vec<Type<'tu>> {
        unsafe {
            let n = clang_Cursor_getNumTemplateArguments(self.raw);
            if n <= 0 {
                return Vec::new();
            }
            (0..(n as u32))
                .map(|i| Type { raw: clang_Cursor_getTemplateArgumentType(self.raw, i), _tu: PhantomData })
                .filter(|t| t.kind() != TypeKind::INVALID)
                .collect()
        }
    }

    /// Value of the `idx`-th template argument when it is integral (enum or
    /// integer non-type argument) on a class or function template
    /// specialization cursor; `None` for any other kind, including arguments
    /// libclang cannot evaluate.
    pub fn integral_template_argument(&self, idx: u32) -> Option<i64> {
        const CX_TEMPLATE_ARGUMENT_KIND_INTEGRAL: c_uint = 4;
        unsafe {
            if clang_Cursor_getNumTemplateArguments(self.raw) <= idx as c_int {
                return None;
            }
            if clang_Cursor_getTemplateArgumentKind(self.raw, idx) != CX_TEMPLATE_ARGUMENT_KIND_INTEGRAL {
                return None;
            }
            Some(clang_Cursor_getTemplateArgumentValue(self.raw, idx))
        }
    }

    pub fn enum_value(&self) -> i64 {
        unsafe {
            let mut ut = self.ty();
            if ut.kind() == TypeKind::ENUM {
                if let Some(decl) = ut.declaration() {
                    ut = Type { raw: clang_getEnumDeclIntegerType(decl.raw), _tu: PhantomData };
                }
            }
            if matches!(
                ut.kind(),
                TypeKind::CHAR_U
                    | TypeKind::UCHAR
                    | TypeKind::CHAR16
                    | TypeKind::CHAR32
                    | TypeKind::USHORT
                    | TypeKind::UINT
                    | TypeKind::ULONG
                    | TypeKind::ULONGLONG
                    | TypeKind::UINT128
            ) {
                clang_getEnumConstantDeclUnsignedValue(self.raw) as i64
            } else {
                clang_getEnumConstantDeclValue(self.raw)
            }
        }
    }

    pub fn children(&self) -> Vec<Cursor<'tu>> {
        let mut raw_children: Vec<CXCursor> = Vec::new();
        unsafe {
            clang_visitChildren(
                self.raw,
                collect_children_visitor,
                (&mut raw_children as *mut Vec<CXCursor>).cast::<c_void>(),
            );
        }
        raw_children.into_iter().map(|raw| Cursor { raw, _tu: PhantomData }).collect()
    }

    pub fn walk(&self) -> Vec<Cursor<'tu>> {
        let mut out = Vec::new();
        self.walk_into(&mut out);
        out
    }

    fn walk_into(&self, out: &mut Vec<Cursor<'tu>>) {
        out.push(*self);
        for ch in self.children() {
            ch.walk_into(out);
        }
    }
}

impl PartialEq for Cursor<'_> {
    fn eq(&self, other: &Self) -> bool {
        unsafe { clang_equalCursors(self.raw, other.raw) != 0 }
    }
}

impl Eq for Cursor<'_> {}

#[derive(Copy, Clone)]
pub struct Type<'tu> {
    raw: CXType,
    _tu: PhantomData<&'tu ()>,
}

impl<'tu> Type<'tu> {
    pub fn kind(&self) -> TypeKind {
        TypeKind(self.raw.kind)
    }

    pub fn spelling(&self) -> String {
        unsafe { cxstring_to_string(clang_getTypeSpelling(self.raw)) }
    }

    pub fn canonical(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_getCanonicalType(self.raw) }, _tu: PhantomData }
    }

    pub fn is_const_qualified(&self) -> bool {
        unsafe { clang_isConstQualifiedType(self.raw) != 0 }
    }

    pub fn pointee(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_getPointeeType(self.raw) }, _tu: PhantomData }
    }

    /// The result type of a function type; `None` for other types.
    pub fn result_type(&self) -> Option<Type<'tu>> {
        let raw = unsafe { clang_getResultType(self.raw) };
        if TypeKind(raw.kind) == TypeKind::INVALID {
            None
        } else {
            Some(Type { raw, _tu: PhantomData })
        }
    }

    pub fn declaration(&self) -> Option<Cursor<'tu>> {
        unsafe { Cursor::from_raw(clang_getTypeDeclaration(self.raw)) }
    }

    pub fn array_element_type(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_getArrayElementType(self.raw) }, _tu: PhantomData }
    }

    pub fn size_of(&self) -> i64 {
        unsafe { clang_Type_getSizeOf(self.raw) }
    }

    pub fn num_template_arguments(&self) -> i32 {
        unsafe { clang_Type_getNumTemplateArguments(self.raw) }
    }

    pub fn atomic_value_type(&self) -> Type<'tu> {
        Type { raw: unsafe { clang_Type_getValueType(self.raw) }, _tu: PhantomData }
    }

    fn collect_members(
        &self,
        visit: unsafe extern "C" fn(CXType, CXFieldVisitor, *mut c_void) -> c_uint,
    ) -> Vec<Cursor<'tu>> {
        let mut raw: Vec<CXCursor> = Vec::new();
        unsafe {
            visit(self.raw, collect_member_visitor, (&mut raw as *mut Vec<CXCursor>).cast::<c_void>());
        }
        raw.into_iter().map(|raw| Cursor { raw, _tu: PhantomData }).collect()
    }

    /// Non-static data members of a complete record type. Unlike
    /// `Cursor::children`, this sees the members of implicit template
    /// instantiations, whose declarations libclang does not visit.
    pub fn fields(&self) -> Vec<Cursor<'tu>> {
        self.collect_members(clang_Type_visitFields)
    }

    pub fn base_classes(&self) -> Vec<Cursor<'tu>> {
        self.collect_members(clang_visitCXXBaseClasses)
    }

    pub fn methods(&self) -> Vec<Cursor<'tu>> {
        self.collect_members(clang_visitCXXMethods)
    }

    pub fn template_argument_type(&self, idx: u32) -> Option<Type<'tu>> {
        let raw = unsafe { clang_Type_getTemplateArgumentAsType(self.raw, idx) };
        if TypeKind(raw.kind) == TypeKind::INVALID {
            None
        } else {
            Some(Type { raw, _tu: PhantomData })
        }
    }
}
