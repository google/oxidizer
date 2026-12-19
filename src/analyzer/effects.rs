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


//! Call effect classification, layout code-reachability, field mutation
//! tracking, and translation-unit fixed-point effect analysis.

use super::*;

/// Facts about this translation unit's own function definitions that the
/// call-effect and escape rules consult when the callee is defined here.
#[derive(Default, Clone)]
pub struct TuEffects {
    /// USRs of every function defined in this TU.
    pub local_fns: HashSet<String>,
    /// TU-local functions whose bodies, transitively, contain no external
    /// call. Calling them has no effect beyond their declared receiver and
    /// parameter mutability.
    pub inert_fns: HashSet<String>,
    /// Per-parameter escape flags of TU-local functions: `true` when the
    /// pointer value or interior pointers of the parameter can be retained past
    /// the call.
    pub param_escapes: HashMap<String, Vec<bool>>,
    /// Per-parameter address escape flags for reference parameters when the
    /// caller passes a `Flow::Place` that holds no frame pointers of its own:
    /// `true` only when the callee can retain `&param` itself.
    pub param_place_escapes: HashMap<String, Vec<bool>>,
    /// What the consumers a `rust::fn_mut` parameter or field of `this`
    /// reaches, in some function of this TU, require of its captures: the
    /// join of every hand-off found (`callback_value_is_handed`), grown
    /// monotonically by the fixpoint. Absent when no use leaves the TU.
    pub callback_param_reqs: HashMap<String, Requirement>,
    pub callback_field_reqs: HashMap<String, Requirement>,
    /// The contracts those requirements rest on, by the same keys: every
    /// callee declaration or TU-local body the value was handed to
    /// (`HandOffReport::deps`).
    pub callback_param_deps: HashMap<String, Vec<ContractDep>>,
    pub callback_field_deps: HashMap<String, Vec<ContractDep>>,
    /// TU-local functions that transitively perform a manual lock transition
    /// (such as `Lock::Release()` / `Mutex::unlock()`) or construct an
    /// `AlreadyAcquired` guard.
    pub manual_lock_fns: HashSet<String>,
    /// Record and function keys proven free of transitive manual lock
    /// transitions against the final `manual_lock_fns` set.
    pub clean_lock_keys: HashSet<String>,
}

/// Annotations of wrapper types that hold their template argument by
pub(super) fn decl_has_attr_matching(
    decl: Option<Cursor<'_>>,
    pred: impl Fn(&crate::attrs::ContractAttr) -> bool,
) -> bool {
    let Some(d) = decl else {
        return false;
    };
    for raw in decl_annotations(d) {
        if let Some(parsed) = crate::attrs::ContractAttr::parse(&raw) {
            if pred(&parsed) {
                if parsed.should_record_note() {
                    note_assumption(format!("contract:{}", parsed.canonical_name()));
                }
                return true;
            }
        }
    }
    false
}

pub(super) fn type_has_attr_matching(
    t: Type<'_>,
    pred: impl Fn(&crate::attrs::ContractAttr) -> bool,
) -> bool {
    decl_has_attr_matching(t.declaration().filter(|d| d.kind() != K::NO_DECL_FOUND), &pred)
        || decl_has_attr_matching(
            t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND),
            &pred,
        )
}

/// How a standard library call reaches the objects named by a type. Decides
/// whether something behind a pointer counts as code the call can run.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CodeReach {
    /// A `const` method: pointees of raw pointers and pointer wrappers are
    /// neither destroyed nor invoked.
    Observe,
    /// A mutating method, constructor or destructor: pointees of owning
    /// wrappers can be destroyed; pointees of raw pointers still cannot.
    Mutate,
    /// A free function instantiated for the type: pointees of references
    /// and raw pointers are operated on directly.
    Value,
}

pub(super) fn is_scalar_kind(k: TK) -> bool {
    (2..=23).contains(&k.0) || matches!(k, TK::ENUM | TK::NULLPTR)
}

pub fn is_user_record(d: Cursor<'_>) -> bool {
    matches!(d.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE | K::UNION_DECL)
        && !d.is_in_system_header()
        && !crate::abseil::is_trusted_library_decl(d)
        && !decl_has_attr(Some(d), "rust::container")
}

/// Whether the record `def` may have its `Send` / `Sync` composed from its
/// members and bases. A record that carries any other `rust::` or
/// `gsl::Pointer` contract on its declaration or a base has a shadow of its
/// own (a handle, a callback, a guard, a cancelling owner) and is not
/// composed; a union is not composed because its members alias.
pub fn record_may_compose(def: Cursor<'_>) -> bool {
    if def.kind() == K::UNION_DECL
        || !def.is_definition()
        || type_has_own_attr(def.ty(), "rust::rc")
    {
        return false;
    }
    decl_annotations(def).iter().all(|a| {
        !crate::attrs::ContractAttr::parse(a)
            .is_some_and(|attr| attr.blocks_structural_composition())
    })
}

/// Whether the copy and move constructors and the destructor of the record
/// type `ct` are the defaulted ones (or deleted), read from the type so
/// that implicit template instantiations are seen. Constructors other
/// than copy and move do not matter: they run before the value exists.
pub fn special_members_are_defaulted(ct: Type<'_>) -> bool {
    let Some(d) = type_decl(ct) else {
        return false;
    };
    let def = d.definition().unwrap_or(d);
    let from_type = ct.methods();
    let members = if from_type.is_empty() { def.children() } else { from_type };
    members.into_iter().all(|ch| match ch.kind() {
        K::CONSTRUCTOR if ch.is_copy_constructor() || ch.is_move_constructor() => {
            let ctor = ch.definition().unwrap_or(ch);
            ctor.is_defaulted_method() || ctor.is_deleted_method()
        }
        K::DESTRUCTOR => {
            let dtor = ch.definition().unwrap_or(ch);
            dtor.is_defaulted_method()
                || dtor.is_deleted_method()
                || dtor.children().into_iter().any(|b| {
                    b.kind() == K::COMPOUND_STMT && b.children().is_empty()
                })
        }
        _ => true,
    })
}

/// Whether a standard library call instantiated for `t` can run code that
/// is not part of the standard library itself. True when `t`, a template
/// argument of `t`, or the object layout of `t` names a function type, a
/// member pointer, a polymorphic class or a class declared outside a system
/// header. Unknown shapes (incomplete types, unexpected kinds, deep nesting)
/// count as code. Standard library code that reaches user code through
/// global hooks rather than through its types (allocation failure handlers,
/// `std::terminate`) is assumed not to return into the caller.
pub(super) fn trace_layout() -> bool {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACE.get_or_init(|| std::env::var_os("OXID_TRACE_LAYOUT").is_some())
}

/// Bound on nesting while following members and pointers. The `seen` set
/// already stops cycles; this only guards against pathological depth, and
/// node-based containers legitimately chain a dozen hops.
pub(super) const LAYOUT_WALK_DEPTH_LIMIT: usize = 32;

pub fn type_may_carry_code(t: Type<'_>, reach: CodeReach) -> bool {
    let mut seen = HashSet::new();
    type_carries_code(t, reach, 0, &mut seen)
}

pub(super) fn type_carries_code(
    t: Type<'_>,
    reach: CodeReach,
    depth: usize,
    seen: &mut HashSet<String>,
) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return false;
    }
    if matches!(k, TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        let p = ct.pointee().canonical();
        if matches!(p.kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO) {
            return true;
        }
        return match reach {
            CodeReach::Value => p.kind() != TK::VOID && type_carries_code(p, reach, depth + 1, seen),
            CodeReach::Observe | CodeReach::Mutate => false,
        };
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return type_carries_code(ct.array_element_type(), reach, depth + 1, seen);
    }
    if k == TK::ATOMIC {
        return type_carries_code(ct.atomic_value_type(), reach, depth + 1, seen);
    }
    if k != TK::RECORD {
        return true;
    }
    let Some(d) = type_decl(ct) else {
        return true;
    };
    if is_user_record(d) {
        return true;
    }
    let is_wrapper = type_has_attr_matching(ct, crate::attrs::ContractAttr::is_pointer_wrapper);
    let owns = type_has_attr_matching(ct, crate::attrs::ContractAttr::is_owning_wrapper);
    if is_wrapper && (reach == CodeReach::Observe || (reach == CodeReach::Mutate && !owns)) {
        return false;
    }
    let n = ct.num_template_arguments();
    if (0..n.max(0)).any(|i| {
        ct.template_argument_type(i as u32)
            .is_some_and(|a| type_carries_code(a, reach, depth + 1, seen))
    }) {
        return true;
    }
    if is_wrapper {
        return false;
    }
    record_layout_carries_code(d, depth + 1, seen)
}

/// Whether the object representation of the system class `d`, followed
/// through members, bases and pointers to other system classes, contains a
/// function pointer, member pointer, opaque `void*`, polymorphic class or
/// user class. This is what lets a type-erased callable or a reference
/// counted control block run code the template arguments do not mention.
/// Members are read from the record type, not the declaration cursor:
/// libclang does not visit the children of implicit template
/// instantiations.
pub fn record_layout_carries_code(d: Cursor<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let def = d.definition().unwrap_or(d);
    let usr = def.usr();
    if !usr.is_empty() && !seen.insert(usr) {
        return false;
    }
    if is_user_record(def) {
        return true;
    }
    if crate::abseil::is_inert_iterator_base(def) {
        return false;
    }
    let ty = def.ty().canonical();
    if ty.size_of() < 0 {
        if trace_layout() {
            eprintln!("[oxid-layout] {} incomplete ({})", ty.spelling(), ty.size_of());
        }
        return true;
    }
    let fields = ty.fields();
    let bases = ty.base_classes();
    let methods = ty.methods();
    if trace_layout() {
        eprintln!(
            "[oxid-layout] {} fields={:?} bases={:?} virtual={:?}",
            ty.spelling(),
            fields.iter().map(|c| (c.spelling(), c.ty().spelling())).collect::<Vec<_>>(),
            bases.iter().map(|c| c.ty().spelling()).collect::<Vec<_>>(),
            methods.iter().filter(|m| m.is_virtual_method()).map(|m| m.spelling()).collect::<Vec<_>>()
        );
    }
    if methods.iter().any(|m| m.is_virtual_method()) {
        return true;
    }
    if bases.iter().any(|b| type_decl(b.ty()).is_none_or(|bd| record_layout_carries_code(bd, depth + 1, seen))) {
        return true;
    }
    fields.iter().any(|f| field_type_carries_code(f.ty(), depth + 1, seen))
}

pub(super) fn field_type_carries_code(t: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return true;
    }
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return false;
    }
    if matches!(k, TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        let p = ct.pointee().canonical();
        return match p.kind() {
            TK::VOID | TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO => true,
            TK::RECORD => match type_decl(p) {
                Some(pd) if is_user_record(pd) => false,
                Some(pd) => record_layout_carries_code(pd, depth + 1, seen),
                None => true,
            },
            _ => field_type_carries_code(p, depth + 1, seen),
        };
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
        return field_type_carries_code(ct.array_element_type(), depth + 1, seen);
    }
    if k == TK::ATOMIC {
        return field_type_carries_code(ct.atomic_value_type(), depth + 1, seen);
    }
    if k != TK::RECORD {
        if trace_layout() {
            eprintln!("[oxid-layout] field type {} kind {:?} unknown", ct.spelling(), k);
        }
        return true;
    }
    type_decl(ct).is_none_or(|d| record_layout_carries_code(d, depth + 1, seen))
}

pub(super) fn is_move_ctor(callee: Cursor<'_>) -> bool {
    if callee.kind() != K::CONSTRUCTOR {
        return false;
    }
    let args = callee.arguments();
    args.len() == 1
        && args[0].ty().canonical().kind() == TK::RVALUEREFERENCE
        && type_decl(args[0].ty().canonical().pointee()).map(|d| d.usr())
            == owning_class(callee).map(|c| c.usr())
}

/// Annotations placed on reviewed vocabulary types. Their `const` methods are
/// observers that do not call back into arbitrary code.
pub fn call_receiver_is_self(call: Cursor<'_>, callee: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
    let ch = call.children();
    if let Some(&first) = ch.first() {
        let m = strip_implicit(first);
        if m.kind() == K::MEMBER_REF_EXPR && m.referenced().is_some_and(|r| r.usr() == callee.usr()) {
            let mc = m.children();
            let obj = mc.first().copied().map(strip_implicit);
            return obj.is_none_or(|o| o.kind() == K::CXX_THIS_EXPR);
        }
        if m.kind() == K::MEMBER_REF_EXPR {
            return false;
        }
    }
    match (owner, owning_class(callee)) {
        (Some(ow), Some(cl)) => cl.usr() == ow.usr(),
        _ => false,
    }
}

fn is_std_default_delete_type(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    type_decl(ct).is_some_and(|cls| {
        qualified_namespaces(cls) == ["std"] && cls.spelling() == "default_delete"
    })
}

fn is_std_ranges_destroy_type(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    type_decl(ct).is_some_and(|cls| {
        let ns = qualified_namespaces(cls);
        ns.last().is_some_and(|s| s == "std")
            && ns.iter().any(|s| s == "ranges")
            && (cls.spelling().contains("destroy") || ns.iter().any(|s| s.contains("destroy")))
    })
}

fn callee_is_manual_dealloc_decl(callee: Cursor<'_>) -> bool {
    if callee.kind() == K::DESTRUCTOR {
        return true;
    }
    let name = callee.spelling();
    if matches!(name.as_str(), "operator delete" | "operator delete[]") {
        return true;
    }
    if callee.kind() == K::FUNCTION_DECL {
        let ns = qualified_namespaces(callee);
        if matches!(
            name.as_str(),
            "free"
                | "free_sized"
                | "free_aligned_sized"
                | "cfree"
                | "realloc"
                | "reallocarray"
                | "__builtin_free"
                | "__builtin_realloc"
                | "__builtin_operator_delete"
        ) {
            return ns.is_empty() || ns == ["std"];
        }
        if ns == ["std"]
            && matches!(
                name.as_str(),
                "return_temporary_buffer" | "destroy_at" | "destroy" | "destroy_n"
            )
        {
            return true;
        }
    }
    if callee.kind() == K::CXX_METHOD {
        if let Some(cls) = owning_class(callee) {
            let ns = qualified_namespaces(cls);
            if matches!(name.as_str(), "deallocate" | "destroy")
                && (ns == ["std"] || ns == ["__gnu_cxx"])
                && matches!(
                    cls.spelling().as_str(),
                    "allocator" | "allocator_traits" | "__new_allocator" | "new_allocator"
                )
            {
                return true;
            }
            if ns == ["pmr", "std"]
                && matches!(
                    cls.spelling().as_str(),
                    "memory_resource" | "polymorphic_allocator"
                )
                && matches!(
                    name.as_str(),
                    "deallocate"
                        | "deallocate_bytes"
                        | "deallocate_object"
                        | "delete_object"
                        | "destroy"
                )
            {
                return true;
            }
            if ns == ["pmr", "std"]
                && matches!(
                    cls.spelling().as_str(),
                    "monotonic_buffer_resource"
                        | "unsynchronized_pool_resource"
                        | "synchronized_pool_resource"
                )
                && name == "release"
            {
                return true;
            }
            if name == "operator()"
                && ((ns == ["std"] && cls.spelling() == "default_delete")
                    || is_std_ranges_destroy_type(cls.ty()))
            {
                return true;
            }
        }
    }
    false
}

fn type_is_manual_dealloc_functor(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    if is_std_default_delete_type(ct) || is_std_ranges_destroy_type(ct) {
        return true;
    }
    if is_std_reference_wrapper(ct) {
        return ct
            .template_argument_type(0)
            .is_some_and(type_is_manual_dealloc_functor);
    }
    false
}

fn arg_refs_manual_dealloc(arg: Cursor<'_>) -> bool {
    type_is_manual_dealloc_functor(arg.ty())
        || arg.walk().into_iter().any(|sub| {
            sub.kind() == K::DECL_REF_EXPR
                && sub.referenced().is_some_and(callee_is_manual_dealloc_decl)
        })
}

/// Whether `node` performs manual raw-pointer deallocation (`delete`,
/// `delete[]`, `operator delete`, `operator delete[]`, explicit destructor
/// call, standard C/C++ `free`/`realloc` family, `std::return_temporary_buffer`,
/// `std::destroy*` / `std::ranges::destroy*`, `std::allocator*::deallocate`,
/// `std::pmr::*::deallocate*`/`delete_object`, or `std::default_delete`).
///
/// Linux kernel deallocators (`kfree`, etc.) are modeled separately by
/// `crate::kernel` under `--profile=linux-kernel`.
pub fn is_manual_dealloc_expr(node: Cursor<'_>) -> bool {
    if node.kind() == K::CXX_DELETE_EXPR {
        return true;
    }
    if node.kind() != K::CALL_EXPR {
        return false;
    }
    let Some(callee) = node.referenced() else {
        return false;
    };
    if callee_is_manual_dealloc_decl(callee) {
        return true;
    }
    let cls = owning_class(callee);
    if callee.kind() == K::CXX_METHOD
        && callee.spelling() == "operator()"
        && cls.is_some_and(|c| is_std_reference_wrapper(c.ty()))
        && cls.is_some_and(|c| {
            c.ty()
                .canonical()
                .template_argument_type(0)
                .is_some_and(type_is_manual_dealloc_functor)
        })
    {
        return true;
    }
    let is_owning_smart_ptr =
        decl_has_attr(cls, "rust::box") || decl_has_attr(cls, "rust::rc");
    if is_owning_smart_ptr || is_std_forwarding_fn(callee) {
        return false;
    }
    let is_std_dispatch = (callee.kind() == K::FUNCTION_DECL
        && qualified_namespaces(callee).last().is_some_and(|s| s == "std"))
        || (callee.kind() == K::CXX_METHOD
            && callee.spelling() == "operator()"
            && cls.is_some_and(|c| {
                let ns = qualified_namespaces(c);
                ns.last().is_some_and(|s| s == "std") && ns.iter().any(|s| s == "ranges")
            }));
    if is_std_dispatch && call_args(node).iter().any(|a| arg_refs_manual_dealloc(*a)) {
        return true;
    }
    if matches!(callee.kind(), K::CONSTRUCTOR | K::CXX_METHOD)
        && decl_has_attr(cls, "rust::fn_mut")
        && call_args(node).iter().any(|a| arg_refs_manual_dealloc(*a))
    {
        return true;
    }
    false
}

/// `std::move` / `std::forward` / `std::as_const` run no code and return
/// their argument under another type.
pub fn is_std_forwarding_fn(callee: Cursor<'_>) -> bool {
    matches!(callee.spelling().as_str(), "move" | "forward" | "as_const")
        && qualified_namespaces(callee) == ["std"]
}

/// Whether `t` is a sequence container (`std::vector`, `deque`, `list`,
/// `queue`, `stack`, `base::circular_deque`) whose element type is a
/// `rust::fn_mut` callback: a callback stored in it is followed like one
/// stored in a plain callback variable.
pub fn is_callback_container(t: Type<'_>) -> bool {
    let ct = strip_ref(t).canonical();
    let Some(d) = type_decl(ct) else { return false };
    let name = d.spelling();
    let name = name.split('<').next().unwrap_or(&name);
    let ns = qualified_namespaces(d);
    let first_ns = ns.first().map(String::as_str);
    let container = (first_ns == Some("std")
        && matches!(name, "vector" | "deque" | "list" | "queue" | "stack"))
        || crate::chrome::is_callback_container(first_ns, name);
    container && ct.num_template_arguments() > 0 && ct.template_argument_type(0).is_some_and(|e| type_has_attr(e, "rust::fn_mut"))
}

/// A method that puts its argument into the container it is called on.
pub(super) fn is_container_insertion(callee: Cursor<'_>) -> bool {
    matches!(
        callee.spelling().as_str(),
        "push_back" | "emplace_back" | "push_front" | "emplace_front" | "push" | "emplace" | "insert"
    )
}

/// Whether a call to `callee`, a member or free function of a system-header
/// or `rust::container` type, can run code outside the library: a callback,
/// erased deleter, user constructor, destructor or comparison reachable
/// through the receiver's layout or the call's template and parameter types
/// (`type_may_carry_code`). Such code can reenter the caller and can store
/// any pointer argument it receives, so both the call-effect and the
/// retention rule use this one test.
pub fn system_callee_runs_foreign_code(callee: Cursor<'_>, cls: Option<Cursor<'_>>) -> bool {
    let is_instance_method = matches!(
        callee.kind(),
        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::CONSTRUCTOR | K::DESTRUCTOR
    ) && !callee.is_static_method();
    if is_instance_method {
        let Some(cls_ty) = cls.map(|c| c.ty()) else {
            return true;
        };
        if callee.kind() == K::CONSTRUCTOR && is_move_ctor(callee) {
            // Moving relocates what the object holds by value and leaves
            // pointees untouched.
            return type_decl(cls_ty)
                .is_none_or(|d| record_layout_carries_code(d, 0, &mut HashSet::new()));
        }
        let reach = if callee.spelling() == "operator()" {
            CodeReach::Value
        } else if callee.is_const_method() {
            CodeReach::Observe
        } else {
            CodeReach::Mutate
        };
        // libclang exposes no template arguments on method cursors, so a
        // method template's callable argument (`std::thread`'s constructor)
        // is read from the instantiated parameter types. The reference is
        // stripped so a callable bound by reference still counts; a `T*`
        // parameter keeps raw-pointee semantics.
        return type_may_carry_code(cls_ty, reach)
            || callee.arguments().into_iter().any(|a| type_may_carry_code(strip_ref(a.ty()), reach));
    }
    callee
        .template_argument_types()
        .into_iter()
        .any(|t| type_may_carry_code(t, CodeReach::Value))
        || callee.arguments().into_iter().any(|a| type_may_carry_code(a.ty(), CodeReach::Value))
}

/// Classifies the effect of a call beyond what its receiver and parameter
/// types already express. `None` means the call is inert: it cannot reenter
/// the caller, run user code, or free memory it does not own. Anything else
/// is external and invalidates borrows that are live across the call.
///
/// A call is inert only under one of these rules:
/// - it targets a TU-local function whose body is inert (`TuEffects`);
/// - it is `std::move` / `std::forward` / `std::as_const`, which run no code;
/// - it is a method or constructor of a standard library type, or of a type
///   annotated `rust::container` (a library container that behaves like
///   one), and neither the receiver type nor the method's own template
///   arguments can carry code into it (`type_may_carry_code`): no function
///   type, member pointer, polymorphic class or user class is reachable
///   through the template arguments or the object layout, so no callback,
///   erased deleter, user constructor, destructor or comparison can run
///   inside it. A `const` method does not reach what the object merely
///   points at; a mutating one reaches what owning wrappers point at. A
///   free standard function is inert under the same condition on its own
///   template and parameter types;
/// - it is a method of a non-owning wrapper (`gsl::Pointer`, `rust::raw_ptr`,
///   `rust::weak`), which never run user code;
/// - it is a `const` method of another contract vocabulary type;
/// - it only moves or binds what it is given and every argument is a
///   type whose move runs no user code (`posted_arg_is_inert`): a
///   contract wrapper's constructor, `a.Then(b)` on a callback
///   (`composes_callback`), or a function carrying `rust::posts_only`
///   (it binds or moves its arguments and posts them; it runs nothing of
///   the caller's before returning).
///
/// `const` on an unknown callee is not evidence of anything: a const method
/// may still invoke callbacks or mutate through another alias.
pub fn classify_call(
    call: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    fx: &TuEffects,
) -> Option<(&'static str, String)> {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let verdict = classify_call_inner(call, owner, fx);
    if *TRACE.get_or_init(|| std::env::var_os("OXID_TRACE_CALLS").is_some()) {
        let callee = call.referenced().map(qualified_name).unwrap_or_default();
        eprintln!(
            "[oxid-call] line {} {} -> {}",
            call.location().line,
            callee,
            verdict.as_ref().map(|(k, _)| *k).unwrap_or("inert")
        );
    }
    verdict
}

pub(super) fn classify_call_inner(
    call: Cursor<'_>,
    owner: Option<Cursor<'_>>,
    fx: &TuEffects,
) -> Option<(&'static str, String)> {
    let Some(callee) = call.referenced() else {
        return Some(("indirect", call.spelling()));
    };
    let name = callee.spelling();
    let cls = owning_class(callee);
    let cls_name = cls.map(|c| c.spelling()).unwrap_or_default();
    let qualified = if cls_name.is_empty() { name.clone() } else { format!("{cls_name}::{name}") };
    let is_instance_method = matches!(
        callee.kind(),
        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::CONSTRUCTOR | K::DESTRUCTOR
    ) && !callee.is_static_method();

    let is_fn_mut_receiver = || {
        call_parts(call).receiver.is_some_and(|r| {
            let clean = strip_implicit(r);
            let mut t = strip_ref(clean.ty()).canonical();
            if t.kind() == TK::POINTER {
                t = t.pointee();
            }
            type_has_attr(t, "rust::fn_mut")
        })
    };
    if matches!(name.as_str(), "Run" | "operator()")
        && (decl_has_attr(cls, "rust::fn_mut") || is_fn_mut_receiver())
    {
        return Some(("callback", qualified));
    }
    if is_manual_dealloc_expr(call) {
        return Some(("dealloc", qualified));
    }
    if name == "Notify" && decl_has_attr(cls, "rust::snapshot_iter") {
        return Some(("observer", qualified));
    }
    if decl_has_attr(cls, "rust::reentrant") || decl_has_attr(Some(callee), "rust::reentrant") {
        return Some(("reentrant", qualified));
    }

    let is_self_call = is_instance_method && call_receiver_is_self(call, callee, owner);
    let usr = callee.usr();
    if fx.local_fns.contains(&usr) {
        if is_self_call && callee.kind() == K::CXX_METHOD && !callee.is_const_method() {
            return Some(("self_mut", qualified));
        }
        return if fx.inert_fns.contains(&usr) { None } else { Some(("local_ext", qualified)) };
    }
    if is_self_call {
        return Some((
            if callee.is_const_method() { "self_const_ext" } else { "self_mut" },
            qualified,
        ));
    }

    if is_std_forwarding_fn(callee) {
        return None;
    }
    if callee.is_in_system_header()
        || crate::abseil::is_trusted_library_decl(callee)
        || decl_has_attr(cls, "rust::container")
    {
        if system_callee_runs_foreign_code(callee, cls) {
            return Some((if is_instance_method { "std_code" } else { "std_fn_code" }, qualified));
        }
        note_assumption("std_inert:layout");
        return None;
    }

    if name != "operator()"
        && (decl_has_attr(cls, "gsl::Pointer")
            || decl_has_attr(cls, "rust::raw_ptr")
            || decl_has_attr(cls, "rust::weak"))
    {
        return None;
    }
    let (contract_class, class_notes) = with_deferred_notes(|| {
        decl_has_attr_matching(cls, crate::attrs::ContractAttr::is_contract_class)
    });
    if is_instance_method && callee.is_const_method() && contract_class && name != "operator()" {
        note_assumptions(class_notes);
        return None;
    }
    // Library code that only moves or binds what it is given: a contract
    // wrapper's constructor (the move of a by-value callback parameter),
    // `a.Then(b)` on a callback, a `rust::posts_only` function.
    let (inert, rule_notes) = with_deferred_notes(|| {
        let posts_only = decl_has_attr(Some(callee), "rust::posts_only");
        let composes = composes_callback(callee, call.ty());
        let contract_ctor = callee.kind() == K::CONSTRUCTOR && contract_class;
        let defaulted_ctor = callee.kind() == K::CONSTRUCTOR
            && (callee.is_copy_constructor() || callee.is_move_constructor())
            && callee.is_defaulted_method()
            && special_members_are_inert(call.ty(), 0);
        (contract_ctor || defaulted_ctor || composes || posts_only)
            && call_args(call).into_iter().all(posted_arg_is_inert)
    });
    if inert {
        note_assumptions(class_notes);
        note_assumptions(rule_notes);
        return None;
    }
    if callee.is_virtual_method() {
        return Some(("virtual", qualified));
    }
    if cls.is_some_and(|c| lambda_call_op_is_pure(callee, c, fx)) {
        return None;
    }
    Some(("other", qualified))
}

fn lambda_call_op_is_pure(callee: Cursor<'_>, cls: Cursor<'_>, fx: &TuEffects) -> bool {
    if callee.kind() != K::CXX_METHOD
        || !callee.is_const_method()
        || callee.spelling() != "operator()"
        || cls.is_in_system_header()
        || !cls.spelling().is_empty()
    {
        return false;
    }
    let Some(def) = callee.definition() else {
        return false;
    };
    let Some(body) = def.children().into_iter().find(|c| c.kind() == K::COMPOUND_STMT) else {
        return false;
    };
    let parents = build_parents(def);
    for n in body.walk() {
        match n.kind() {
            K::CXX_DELETE_EXPR
            | K::CXX_NEW_EXPR
            | K::CXX_THIS_EXPR
            | K::LAMBDA_EXPR
            | K::CXX_CONST_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                return false;
            }
            K::CALL_EXPR => {
                let is_lambda_call = n.referenced().is_some_and(|r| {
                    r.usr() == def.usr()
                        || (r.spelling() == "operator()"
                            && owning_class(r).is_some_and(|c| {
                                c.spelling().is_empty() || c.spelling().starts_with("(lambda at ")
                            }))
                });
                if is_lambda_call || classify_call_inner(n, Some(cls), fx).is_some() {
                    return false;
                }
            }
            K::MEMBER_REF_EXPR | K::DECL_REF_EXPR => {
                if let Some(r) = n.referenced() {
                    if is_nonlocal_var_decl(r) && !is_const_type(r.ty()) {
                        return false;
                    }
                }
                if direct_node_mutation(n, &parents).0
                    || member_or_deref_mutates(n, &parents)
                    || passed_to_nonconst_param(n, &parents)
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn type_has_shared_or_non_owning_handle(t: Type<'_>) -> bool {
    fn rec(t: Type<'_>, depth: u32, seen: &mut HashSet<String>) -> bool {
        if depth > 8 {
            return true;
        }
        let ct = t.canonical();
        if matches!(ct.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
            return true;
        }
        if matches!(ct.kind(), TK::CONSTANTARRAY | TK::INCOMPLETEARRAY | TK::VARIABLEARRAY) {
            return rec(ct.array_element_type(), depth + 1, seen);
        }
        if type_has_attr(ct, "rust::rc")
            || type_has_attr(ct, "rust::weak")
            || type_has_attr(ct, "gsl::Pointer")
            || type_has_attr(ct, "rust::raw_ptr")
            || is_non_owning_type(ct)
        {
            return true;
        }
        if ct.kind() != TK::RECORD {
            return false;
        }
        if let Some(d) = type_decl(ct).map(|d| d.definition().unwrap_or(d)) {
            let u = d.usr();
            if !u.is_empty() && !seen.insert(u) {
                return false;
            }
        }
        if type_has_attr(ct, "rust::owns_args") || type_has_attr(ct, "rust::box") {
            let n = ct.num_template_arguments();
            return (0..n.max(0)).any(|i| {
                ct.template_argument_type(i as u32)
                    .is_some_and(|a| rec(a, depth + 1, seen))
            });
        }
        ct.fields().into_iter().any(|f| rec(f.ty(), depth + 1, seen))
            || ct.base_classes().into_iter().any(|b| rec(b.ty(), depth + 1, seen))
    }
    without_notes(|| rec(t, 0, &mut HashSet::new()))
}

/// Whether `call` invokes a local/temporary anonymous lambda whose `operator()`
/// makes no external calls, touches no globals or `this`, and mutates only its
/// own locals, parameters, or exclusively mutably borrowed lvalue-ref captures.
/// Such an invocation cannot reenter `this` through any path outside the
/// borrows the closure already holds.
pub fn lambda_call_op_touches_only_mut_ref_captures(call: Cursor<'_>, fx: &TuEffects) -> bool {
    let Some(callee) = call.referenced() else {
        return false;
    };
    let Some(cls) = owning_class(callee) else {
        return false;
    };
    let is_lambda_cls = cls.spelling().is_empty() || cls.spelling().starts_with("(lambda at ");
    if callee.kind() != K::CXX_METHOD
        || !callee.is_const_method()
        || callee.spelling() != "operator()"
        || cls.is_in_system_header()
        || !is_lambda_cls
    {
        return false;
    }
    let parts = call_parts(call);
    let Some(recv) = parts.receiver.or_else(|| parts.args.first().copied()) else {
        return false;
    };
    let rs = strip_implicit(recv);
    if !type_decl(strip_ref(rs.ty()).canonical()).is_some_and(|d| d.usr() == cls.usr()) {
        return false;
    }
    let recv_is_local_lambda = rs.kind() == K::LAMBDA_EXPR
        || (rs.kind() == K::DECL_REF_EXPR
            && rs.referenced().is_some_and(|r| {
                r.kind() == K::VAR_DECL
                    && r.storage_class() != StorageClass::STATIC
                    && !r.is_thread_local()
                    && !matches!(
                        r.ty().canonical().kind(),
                        TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                    )
            }));
    if !recv_is_local_lambda {
        return false;
    }
    let def = callee.definition().unwrap_or(callee);
    fn find_body<'tu>(c: Cursor<'tu>) -> Option<Cursor<'tu>> {
        c.children().into_iter().find(|ch| ch.kind() == K::COMPOUND_STMT)
    }
    let body = find_body(def).or_else(|| {
        if rs.kind() == K::LAMBDA_EXPR {
            find_body(rs)
        } else if rs.kind() == K::DECL_REF_EXPR {
            rs.referenced().and_then(|r| {
                r.children()
                    .into_iter()
                    .filter(|c| {
                        !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !c.kind().is_attribute()
                    })
                    .last()
                    .map(strip_implicit)
                    .filter(|init| init.kind() == K::LAMBDA_EXPR)
                    .and_then(find_body)
            })
        } else {
            None
        }
    });
    let Some(body) = body else {
        return false;
    };
    let parents = build_parents(body);
    let cls_fields = cls.ty().fields();
    let is_closure_init_cap = |r: Cursor<'_>| {
        r.kind() == K::VAR_DECL
            && r.storage_class() != StorageClass::STATIC
            && !r.is_thread_local()
            && r.semantic_parent().is_some_and(|p| p == cls)
    };
    let decl_is_owned_mut_target = |r: Cursor<'_>| -> bool {
        if r.semantic_parent().is_some_and(|p| p == def) {
            return matches!(r.kind(), K::VAR_DECL | K::PARM_DECL)
                && !type_has_shared_or_non_owning_handle(strip_ref(r.ty()));
        }
        if !is_closure_init_cap(r) && is_nonlocal_var_decl(r) {
            return false;
        }
        let rc = r.ty().canonical();
        if r.kind() == K::VAR_DECL && rc.kind() == TK::LVALUEREFERENCE {
            let pt = rc.pointee();
            return !is_const_type(pt) && !type_has_shared_or_non_owning_handle(pt);
        }
        if !matches!(r.kind(), K::VAR_DECL | K::PARM_DECL) {
            return false;
        }
        let rt = strip_ref(r.ty());
        if is_const_type(rt) || type_has_shared_or_non_owning_handle(rt) {
            return false;
        }
        let want = crate::symbols::nominal_type_name(rt);
        let mut saw_match = false;
        for f in &cls_fields {
            if crate::symbols::nominal_type_name(strip_ref(f.ty())) == want {
                saw_match = true;
                let fc = f.ty().canonical();
                if fc.kind() != TK::LVALUEREFERENCE || is_const_type(fc.pointee()) {
                    return false;
                }
            }
        }
        saw_match
    };
    for n in body.walk() {
        match n.kind() {
            K::CXX_DELETE_EXPR
            | K::CXX_NEW_EXPR
            | K::CXX_THIS_EXPR
            | K::LAMBDA_EXPR
            | K::CXX_CONST_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                return false;
            }
            K::CALL_EXPR => {
                let is_lambda_call = n.referenced().is_some_and(|r| {
                    r.usr() == def.usr()
                        || (r.spelling() == "operator()"
                            && owning_class(r).is_some_and(|c| {
                                c.spelling().is_empty() || c.spelling().starts_with("(lambda at ")
                            }))
                });
                if is_lambda_call || classify_call_inner(n, Some(cls), fx).is_some() {
                    return false;
                }
            }
            K::DECL_REF_EXPR => {
                if let Some(r) = n.referenced() {
                    if !is_closure_init_cap(r) && is_nonlocal_var_decl(r) && !is_const_type(r.ty()) {
                        return false;
                    }
                }
                if direct_node_mutation(n, &parents).0
                    || member_or_deref_mutates(n, &parents)
                    || passed_to_nonconst_param(n, &parents)
                {
                    if !n.referenced().is_some_and(decl_is_owned_mut_target) {
                        return false;
                    }
                }
            }
            K::MEMBER_REF_EXPR => {
                if direct_node_mutation(n, &parents).0
                    || member_or_deref_mutates(n, &parents)
                    || passed_to_nonconst_param(n, &parents)
                {
                    let mut cur = n;
                    let mut ok = false;
                    for _ in 0..8 {
                        let Some(&base) = cur.children().first() else {
                            break;
                        };
                        let bs = strip_implicit(base);
                        match bs.kind() {
                            K::DECL_REF_EXPR => {
                                ok = bs.referenced().is_some_and(decl_is_owned_mut_target);
                                break;
                            }
                            K::MEMBER_REF_EXPR => cur = bs,
                            _ => break,
                        }
                    }
                    if !ok {
                        return false;
                    }
                }
            }
            _ => {}
        }
    }
    true
}

/// Whether handing `arg` to a posting runs no user code: its type is plain
/// data or a pointer (bitwise copies; what a pointer may outlive is the
/// capture tuple's concern), a callback or a contract wrapper (whose moves
/// are library code), or a record whose copy, move and destruction reach
/// no user-provided special member (`special_members_are_inert`). A
/// `rust::send` marker says the value may cross to another thread, not
/// that copying it runs no caller code, so it plays no part here.
pub fn posted_arg_is_inert(arg: Cursor<'_>) -> bool {
    let t = strip_ref(arg.ty());
    if is_plain_data_type(t)
        || matches!(t.canonical().kind(), TK::POINTER | TK::MEMBERPOINTER)
        || type_has_attr_matching(t, crate::attrs::ContractAttr::is_contract_class)
    {
        return true;
    }
    special_members_are_inert(t, 0)
}

/// Whether copying, moving or destroying a `t` runs only code the standard
/// library or the compiler wrote: every user record in its layout has
/// implicit or defaulted copy and move constructors and destructor, and
/// every library record in its layout carries no code
/// (`type_may_carry_code`, `CodeReach::Mutate`). A record whose definition
/// is not visible counts as code.
pub fn special_members_are_inert(t: Type<'_>, depth: usize) -> bool {
    if depth > LAYOUT_WALK_DEPTH_LIMIT {
        return false;
    }
    let t = strip_ref(t);
    if is_plain_data_type(t) || matches!(t.canonical().kind(), TK::POINTER | TK::MEMBERPOINTER) {
        return true;
    }
    let Some(d) = type_decl(t.canonical()) else {
        return false;
    };
    let d = d.definition().unwrap_or(d);
    if !is_user_record(d) {
        if value_is_stateless(t) {
            note_assumption("std_inert:stateless");
            return true;
        }
        // A `rust::owns_args` container's copy, move and destruction run the
        // library and the special members of the values it holds, so they
        // are inert when those are, whatever element type the layout names.
        if type_has_attr(t, "rust::owns_args") || decl_has_attr(Some(d), "rust::container") {
            let ct = t.canonical();
            let n = ct.num_template_arguments().max(0) as u32;
            let args_inert =
                (0..n).all(|i| ct.template_argument_type(i).is_none_or(|a| special_members_are_inert(a, depth + 1)));
            if args_inert {
                note_assumption("std_inert:owns_args");
                return true;
            }
            return false;
        }
        if type_may_carry_code(t, CodeReach::Mutate) {
            return false;
        }
        note_assumption("std_inert:layout");
        return true;
    }
    if !d.is_definition() {
        return false;
    }
    // An audited value type (`base::FilePath`): its special members are
    // user-provided but run only its own library.
    if type_has_own_attr(t, "rust::inert_copy") {
        return true;
    }
    let inert = d.children().into_iter().all(|ch| match ch.kind() {
        K::CONSTRUCTOR if ch.is_copy_constructor() || ch.is_move_constructor() => {
            ch.is_defaulted_method() || ch.is_deleted_method()
        }
        K::DESTRUCTOR => ch.is_defaulted_method() || ch.is_deleted_method(),
        K::FIELD_DECL | K::CXX_BASE_SPECIFIER => special_members_are_inert(ch.ty(), depth + 1),
        _ => true,
    });
    if inert {
        note_assumption("special_members:defaulted");
    }
    inert
}

/// `a.Then(b)` on a `rust::fn_mut` type: a named instance method of a
/// callback whose result is again a callback. It binds its operands without
/// running either of them. `operator=` also returns the callback type but
/// stores its operand (`callback_sink` records that as `Stored`).
pub(super) fn composes_callback(callee: Cursor<'_>, result: Type<'_>) -> bool {
    callee.kind() == K::CXX_METHOD
        && !callee.is_static_method()
        && !callee.spelling().starts_with("operator")
        && decl_has_attr(owning_class(callee), "rust::fn_mut")
        && type_has_attr(strip_ref(result), "rust::fn_mut")
}

fn collect_adl_candidates<'tu>(tu_cursor: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    let mut out = Vec::new();
    let mut stack = vec![tu_cursor];
    while let Some(cur) = stack.pop() {
        for ch in cur.children() {
            if ch.is_in_system_header() || crate::abseil::is_trusted_library_decl(ch) {
                continue;
            }
            match ch.kind() {
                K::NAMESPACE => stack.push(ch),
                K::FUNCTION_DECL | K::FUNCTION_TEMPLATE
                    if ch.is_definition() && is_adl_lock_candidate_name(&ch.spelling()) =>
                {
                    out.push(ch);
                }
                _ => {}
            }
        }
    }
    out
}

fn record_adl_lock_targets(
    fc: Cursor<'_>,
    manual_lock_fns: &mut HashSet<String>,
    changed: &mut bool,
    manual_lock_changed: &mut bool,
) {
    let mut add_rec = |rd: Cursor<'_>| {
        let def = rd.definition().unwrap_or(rd);
        let u = def.usr();
        if !u.is_empty() && manual_lock_fns.insert(format!("adl_rec:{u}")) {
            *changed = true;
            *manual_lock_changed = true;
        }
    };
    for arg in fc.arguments() {
        let mut pt = strip_ref(arg.ty()).canonical();
        if pt.kind() == TK::POINTER {
            pt = pt.pointee().canonical();
        }
        if let Some(rd) = type_decl(pt) {
            add_rec(rd);
        }
    }
    let mut has_unconstrained_param = false;
    if fc.kind() == K::FUNCTION_TEMPLATE {
        let tmpl_params: HashSet<String> = fc
            .children()
            .into_iter()
            .filter(|c| c.kind() == K::TEMPLATE_TYPE_PARAMETER)
            .map(|c| c.usr())
            .filter(|u| !u.is_empty())
            .collect();
        let parms: Vec<Cursor<'_>> =
            fc.children().into_iter().filter(|c| c.kind() == K::PARM_DECL).collect();
        for p in &parms {
            let mut param_has_record = false;
            let mut pt_dep = strip_ref(p.ty()).canonical();
            if pt_dep.kind() == TK::POINTER {
                pt_dep = pt_dep.pointee().canonical();
            }
            let mut param_is_dependent = matches!(
                pt_dep.kind(),
                TK::UNEXPOSED | TK::DEPENDENT
            ) || matches!(
                p.ty().canonical().kind(),
                TK::UNEXPOSED | TK::DEPENDENT
            );
            for sub in p.walk() {
                if matches!(sub.kind(), K::TYPE_REF | K::TEMPLATE_REF) {
                    if let Some(r) = sub.referenced() {
                        if r.kind() == K::TEMPLATE_TYPE_PARAMETER
                            || (!r.usr().is_empty() && tmpl_params.contains(&r.usr()))
                        {
                            param_is_dependent = true;
                        }
                        if matches!(
                            r.kind(),
                            K::STRUCT_DECL | K::CLASS_DECL | K::UNION_DECL | K::CLASS_TEMPLATE
                        ) {
                            add_rec(r);
                            if !is_std_or_abseil_header(r) {
                                param_has_record = true;
                            }
                        }
                    }
                }
            }
            if !param_has_record && param_is_dependent {
                has_unconstrained_param = true;
            }
        }
    }
    if has_unconstrained_param {
        let ns_key = adl_namespace_key_of_decl(fc);
        if manual_lock_fns.insert(format!("adl_ns:{ns_key}")) {
            *changed = true;
            *manual_lock_changed = true;
        }
    }
}

/// Computes `TuEffects` for the TU-local functions by fixpoint: a function
/// is inert while no call in its body is external, a parameter escapes
/// once any flow of it reaches a retaining callee, and a callback parameter
/// or field is handed once any use of it reaches code outside the TU.
pub fn compute_tu_effects<'tu>(tu_cursor: Cursor<'tu>, funcs: &[AnalyzedFunc<'tu>]) -> TuEffects {
    let mut fx = TuEffects::default();
    let header_inlines = crate::kernel::collect_reachable_header_inlines(funcs);
    let adl_candidates = collect_adl_candidates(tu_cursor);
    let bodies: Vec<(String, Cursor<'tu>, Option<Cursor<'tu>>, Vec<String>)> = funcs
        .iter()
        .chain(header_inlines.iter())
        .map(|f| {
            let owner = if f.cursor.kind() != K::FUNCTION_DECL { owning_class(f.cursor) } else { None };
            let params: Vec<String> = f.cursor.arguments().iter().map(|a| a.usr()).collect();
            (f.cursor.usr(), f.cursor, owner, params)
        })
        .collect();
    for (usr, _, _, params) in &bodies {
        fx.local_fns.insert(usr.clone());
        fx.inert_fns.insert(usr.clone());
        fx.param_escapes.insert(usr.clone(), vec![false; params.len()]);
        fx.param_place_escapes.insert(usr.clone(), vec![false; params.len()]);
    }
    let mut tu_clean_lock_keys = HashSet::new();
    let mut manual_lock_changed = false;
    loop {
        if manual_lock_changed {
            tu_clean_lock_keys.clear();
            manual_lock_changed = false;
        }
        let mut changed = false;
        for &fc in &adl_candidates {
            let fusr = fc.usr();
            if (fx.local_fns.contains(&fusr) && fc.kind() != K::FUNCTION_TEMPLATE)
                || fx.manual_lock_fns.contains(&fusr)
            {
                continue;
            }
            let mut adl_visited = HashSet::new();
            let does_lock = without_notes(|| {
                callee_body_has_manual_lock_transition(
                    fc,
                    &fx.manual_lock_fns,
                    &tu_clean_lock_keys,
                    &mut adl_visited,
                    0,
                )
            });
            if does_lock {
                if !fusr.is_empty() && fx.manual_lock_fns.insert(fusr) {
                    changed = true;
                    manual_lock_changed = true;
                }
                record_adl_lock_targets(
                    fc,
                    &mut fx.manual_lock_fns,
                    &mut changed,
                    &mut manual_lock_changed,
                );
            } else {
                tu_clean_lock_keys.extend(adl_visited);
            }
        }
        for (usr, cursor, owner, params) in &bodies {
            begin_function_notes(usr);
            let parents = build_parents(*cursor);
            let is_inert = cursor
                .walk()
                .into_iter()
                .filter(|n| n.kind() == K::CALL_EXPR)
                .all(|n| classify_call(n, *owner, &fx).is_none());
            if !is_inert && fx.inert_fns.remove(usr) {
                changed = true;
            }
            if !fx.manual_lock_fns.contains(usr) {
                let mut fn_visited = HashSet::new();
                let does_manual_lock = without_notes(|| {
                    cursor.walk().into_iter().any(|n| {
                        if n.kind() == K::LAMBDA_EXPR && lambda_has_nontrivial_init_capture(n) {
                            return owner.is_some_and(|o| !owner_lock_fields(o).is_empty())
                                || cursor.walk().into_iter().any(|sub| {
                                    let st = strip_ref(sub.ty()).canonical();
                                    type_has_attr(st, "rust::lock")
                                        || (is_pointer_like(st)
                                            && type_has_attr(st.pointee(), "rust::lock"))
                                });
                        }
                        if matches!(n.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR)
                            && !init_list_passes_non_const_lock(n, *owner).is_empty()
                        {
                            return true;
                        }
                        if node_type_has_manual_lock_transition(
                            n,
                            &parents,
                            &fx.manual_lock_fns,
                            &tu_clean_lock_keys,
                            &mut fn_visited,
                            0,
                        ) {
                            return true;
                        }
                        if n.kind() == K::DECL_REF_EXPR
                            && n.referenced().is_some_and(|c| {
                                decl_ref_is_manual_lock_fn(
                                    c,
                                    &fx.manual_lock_fns,
                                    &fx.local_fns,
                                    &tu_clean_lock_keys,
                                    &mut fn_visited,
                                )
                            })
                        {
                            return true;
                        }
                        matches!(
                            n.kind(),
                            K::CALL_EXPR
                                | K::CXX_FUNCTIONAL_CAST_EXPR
                                | K::CXX_TEMPORARY_OBJECT_EXPR
                        ) && (!manual_lock_transitions(n, *owner, &parents).is_empty()
                            || is_guard_over_acquired_lock(n)
                            || n.referenced().is_some_and(|c| {
                                decl_ref_is_manual_lock_fn(
                                    c,
                                    &fx.manual_lock_fns,
                                    &fx.local_fns,
                                    &tu_clean_lock_keys,
                                    &mut fn_visited,
                                )
                            }))
                    })
                });
                if does_manual_lock {
                    if fx.manual_lock_fns.insert(usr.clone()) {
                        changed = true;
                        manual_lock_changed = true;
                    }
                    if owner.is_none() && is_adl_lock_candidate_name(&cursor.spelling()) {
                        record_adl_lock_targets(
                            *cursor,
                            &mut fx.manual_lock_fns,
                            &mut changed,
                            &mut manual_lock_changed,
                        );
                    }
                } else {
                    tu_clean_lock_keys.extend(fn_visited);
                }
            }
            let empty_bounded_binds = HashSet::new();
            // Pass `owner = None` so storing a parameter into a field of `this`
            // counts as retaining it past the call for callers of this method.
            let escaping = escaping_sources(
                *cursor,
                *cursor,
                None,
                &parents,
                &fx,
                &empty_bounded_binds,
                &|u| params.iter().any(|p| p == u),
            );
            if let Some(flags) = fx.param_escapes.get_mut(usr) {
                for (i, p) in params.iter().enumerate() {
                    if escaping.contains(p) && !flags[i] {
                        flags[i] = true;
                        changed = true;
                    }
                }
            }
            let has_borrowing_ref_param = cursor.arguments().into_iter().any(|a| {
                matches!(
                    a.ty().canonical().kind(),
                    TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                ) && {
                    let pt = strip_ref(a.ty());
                    is_pointer_like(pt) || is_non_owning_type(pt)
                }
            });
            let place_escaping = if has_borrowing_ref_param {
                escaping_sources_for_place_params(
                    *cursor,
                    *cursor,
                    None,
                    &parents,
                    &fx,
                    &empty_bounded_binds,
                    &|u| params.iter().any(|p| p == u),
                )
            } else {
                escaping
            };
            if let Some(flags) = fx.param_place_escapes.get_mut(usr) {
                for (i, p) in params.iter().enumerate() {
                    if place_escaping.contains(p) && !flags[i] {
                        flags[i] = true;
                        changed = true;
                    }
                }
            }
            let mut record_cb_handoff = |d: Cursor<'tu>, start: Cursor<'tu>| {
                let d_usr = d.usr();
                let is_param = match d.kind() {
                    K::PARM_DECL if params.contains(&d_usr) => true,
                    K::FIELD_DECL => false,
                    _ => return,
                };
                if !type_has_attr(strip_ref(d.ty()), "rust::fn_mut")
                    && !is_callback_container(d.ty())
                {
                    return;
                }
                let report = callback_value_is_handed(*cursor, &parents, start, *owner, &fx);
                let Some(found) = report.requirement else { return };
                let (reqs, deps) = if is_param {
                    (&mut fx.callback_param_reqs, &mut fx.callback_param_deps)
                } else {
                    (&mut fx.callback_field_reqs, &mut fx.callback_field_deps)
                };
                let joined = match reqs.get(&d_usr) {
                    Some(prev) => prev.join(&found),
                    None => found,
                };
                if reqs.get(&d_usr) != Some(&joined) {
                    reqs.insert(d_usr.clone(), joined);
                    changed = true;
                }
                let known = deps.entry(d_usr).or_default();
                for dep in report.deps {
                    if !known.contains(&dep) {
                        known.push(dep);
                        changed = true;
                    }
                }
            };
            for n in cursor.walk() {
                if n.kind() == K::LAMBDA_EXPR {
                    for sub in n.walk() {
                        if matches!(
                            sub.kind(),
                            K::DECL_REF_EXPR | K::MEMBER_REF_EXPR | K::VARIABLE_REF
                        ) {
                            if let Some(d) = own_storage_decl(sub, *owner) {
                                record_cb_handoff(d, n);
                            }
                        }
                    }
                    continue;
                }
                if !matches!(
                    n.kind(),
                    K::DECL_REF_EXPR | K::MEMBER_REF_EXPR | K::VARIABLE_REF
                ) {
                    continue;
                }
                if let Some(d) = own_storage_decl(n, *owner) {
                    record_cb_handoff(d, n);
                }
            }
        }
        if !changed {
            break;
        }
    }
    fx.clean_lock_keys = tu_clean_lock_keys;
    fx
}

pub fn pointee_decl(t: Type<'_>) -> Option<Cursor<'_>> {
    let t = t.canonical();
    if matches!(t.kind(), TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE) {
        return t.pointee().declaration();
    }
    if t.num_template_arguments() > 0 {
        if let Some(a) = t.template_argument_type(0) {
            return a.declaration();
        }
    }
    None
}

pub fn non_owning_ptr(field: Cursor<'_>) -> bool {
    let t = field.ty();
    if matches!(t.canonical().kind(), TK::POINTER | TK::LVALUEREFERENCE) {
        return true;
    }
    type_has_attr(t, "rust::raw_ptr")
}

/// Bits of enumerators carrying `rust::unverified_trait` in the enum `t`.
pub(super) fn unverified_trait_mask(t: Type<'_>) -> i64 {
    let ct = t.canonical();
    if ct.kind() != TK::ENUM {
        return 0;
    }
    let Some(decl) = ct.declaration().and_then(|d| d.definition().or(Some(d))) else {
        return 0;
    };
    decl.children()
        .into_iter()
        .filter(|c| c.kind() == K::ENUM_CONSTANT_DECL)
        .filter(|c| {
            c.children().iter().any(|a| a.attr_name().as_deref() == Some("rust::unverified_trait"))
                || crate::chrome::builtin_decl_contracts(*c).contains(&"rust::unverified_trait")
        })
        .fold(0, |m, c| m | c.enum_value())
}

/// Whether every non-type template argument of the wrapper instantiation `t`
/// stays clear of the `rust::unverified_trait` enumerators of its parameter
/// type. libclang does not visit members of implicit instantiations, so the
/// arguments are read from the specialization cursor itself; an argument that
/// cannot be read fails closed.
pub(super) fn wrapper_traits_verified(t: Type<'_>) -> bool {
    let Some(spec) = t.canonical().declaration().filter(|d| d.kind() != K::NO_DECL_FOUND) else {
        return false;
    };
    let Some(tmpl) = spec.specialized_template() else {
        return true;
    };
    let params: Vec<Cursor<'_>> = tmpl
        .children()
        .into_iter()
        .filter(|c| {
            matches!(
                c.kind(),
                K::TEMPLATE_TYPE_PARAMETER | K::TEMPLATE_NON_TYPE_PARAMETER | K::TEMPLATE_TEMPLATE_PARAMETER
            )
        })
        .collect();
    params.iter().enumerate().all(|(idx, param)| {
        if param.kind() != K::TEMPLATE_NON_TYPE_PARAMETER {
            return true;
        }
        let mask = unverified_trait_mask(param.ty());
        if mask == 0 {
            return true;
        }
        spec.integral_template_argument(idx as u32).is_some_and(|v| v & mask == 0)
    })
}

/// Whether `field` is a `raw_ptr` / `raw_ref` whose traits leave the
/// runtime protections (BackupRefPtr quarantine, dangling pointer
/// detection) in force. This is not a static proof of liveness: a
/// dereference through such a field is accepted on the assumption that the
/// build enables those protections, which the report records as
/// `pointee_liveness:raw_ptr_runtime_protection`.
pub fn raw_ptr_traits_allow_runtime_protection(field: Cursor<'_>) -> bool {
    let t = field.ty();
    type_has_attr(t, "rust::raw_ptr") && wrapper_traits_verified(t)
}

pub fn is_singleton_class(decl: Option<Cursor<'_>>) -> bool {
    let Some(decl) = decl else {
        return false;
    };
    let d = decl.definition().unwrap_or(decl);
    decl_has_attr(Some(d), "rust::scoped_to(process)")
}

pub(super) fn is_context_region(decl: Option<Cursor<'_>>) -> bool {
    decl_has_attr(decl, "rust::region(context)")
}

pub(super) fn inherited_fields(owner: Cursor<'_>) -> HashMap<String, Cursor<'_>> {
    let mut out = HashMap::new();
    let d = owner.definition().unwrap_or(owner);
    let mut stack = vec![d];
    let mut seen = HashSet::new();
    while let Some(c) = stack.pop() {
        let base_tys: Vec<Type<'_>> = c
            .children()
            .into_iter()
            .filter(|ch| ch.kind() == K::CXX_BASE_SPECIFIER)
            .map(|ch| ch.ty())
            .chain(c.ty().canonical().base_classes().into_iter().map(|b| b.ty()))
            .collect();
        for bt in base_tys {
            let Some(b_decl) = type_decl(bt) else {
                continue;
            };
            let b = b_decl.definition().unwrap_or(b_decl);
            let usr = b.usr();
            if !usr.is_empty() && !seen.insert(usr) {
                continue;
            }
            stack.push(b);
            for f in b.children().into_iter().chain(bt.canonical().fields()) {
                if f.kind() == K::FIELD_DECL && f.access_specifier() != AccessSpecifier::PRIVATE {
                    out.entry(f.spelling()).or_insert(f);
                }
            }
        }
    }
    out
}

pub(super) fn method_has_delete_this(c: Cursor<'_>) -> bool {
    if c.kind() == K::DESTRUCTOR {
        return false;
    }
    for n in c.walk() {
        if n.kind() == K::CXX_DELETE_EXPR
            && n.children().into_iter().map(strip_implicit).any(|x| x.kind() == K::CXX_THIS_EXPR)
        {
            return true;
        }
    }
    false
}

pub fn is_ancestor_of<'tu>(parents: &Parents<'tu>, anc: Cursor<'tu>, mut cur: Cursor<'tu>) -> bool {
    let anc_key = anc.key();
    while cur.key() != anc_key {
        let Some(p) = parent_of(parents, cur) else {
            return false;
        };
        cur = p;
    }
    true
}

pub(super) fn call_filtered_children<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    call.children()
        .into_iter()
        .filter(|c| {
            !matches!(
                c.kind(),
                K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF | K::PARM_DECL
            )
        })
        .collect()
}

pub(super) fn operator_call_first_operand<'tu>(raw_ch: &[Cursor<'tu>]) -> Option<Cursor<'tu>> {
    let first = strip_implicit(*raw_ch.first()?);
    if matches!(first.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR)
        && first.spelling().starts_with("operator")
    {
        raw_ch.get(1).copied()
    } else {
        raw_ch.first().copied()
    }
}

pub(super) fn pointee_chain_is_const(mut ty: Type<'_>) -> bool {
    for _ in 0..8 {
        let ct = strip_ref(ty).canonical();
        if !is_const_type(ct) {
            return false;
        }
        if ct.kind() == TK::POINTER {
            ty = ct.pointee();
        } else if (type_has_attr(ct, "rust::raw_ptr") || type_has_attr(ct, "rust::raw_ref"))
            && ct.num_template_arguments() > 0
        {
            let Some(inner) = ct.template_argument_type(0) else {
                return false;
            };
            ty = inner;
        } else {
            return true;
        }
    }
    false
}

pub(super) fn subobject_lvalue_mutates(sub: Cursor<'_>, parents: &Parents<'_>, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    if direct_node_mutation_depth(sub, parents, depth + 1).0
        || passed_to_nonconst_param(sub, parents)
    {
        return true;
    }
    let Some(up) = strip_up(parents, sub) else {
        return false;
    };
    let is_star_deref = (up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "*")
        || (up.kind() == K::CALL_EXPR
            && up.spelling() == "operator*"
            && operator_call_first_operand(&call_filtered_children(up))
                .is_some_and(|op0| is_ancestor_of(parents, op0, sub)));
    if is_star_deref && subobject_lvalue_mutates(up, parents, depth + 1) {
        return true;
    }
    let mem_target = if up.kind() == K::MEMBER_REF_EXPR {
        Some(up)
    } else if up.kind() == K::CALL_EXPR
        && up.spelling() == "operator->"
        && operator_call_first_operand(&call_filtered_children(up))
            .is_some_and(|op0| is_ancestor_of(parents, op0, sub))
    {
        strip_up(parents, up).filter(|c| c.kind() == K::MEMBER_REF_EXPR)
    } else {
        None
    };
    if let Some(mem_c) = mem_target {
        if let Some(m) = mem_c.referenced() {
            if matches!(
                m.kind(),
                K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
            ) {
                return !m.is_const_method();
            }
            if m.kind() == K::FIELD_DECL && subobject_lvalue_mutates(mem_c, parents, depth + 1) {
                return true;
            }
        }
    }
    false
}

pub(super) fn direct_node_mutation(node: Cursor<'_>, parents: &Parents<'_>) -> (bool, bool) {
    direct_node_mutation_depth(node, parents, 0)
}

pub(super) fn direct_node_mutation_depth(
    node: Cursor<'_>,
    parents: &Parents<'_>,
    depth: usize,
) -> (bool, bool) {
    if depth > 8 {
        return (true, false);
    }
    let Some(up) = strip_up(parents, node) else {
        return (false, false);
    };
    match up.kind() {
        K::BINARY_OPERATOR | K::COMPOUND_ASSIGN_OPERATOR => {
            let op = up.binary_operator_spelling();
            if ASSIGN_TOKENS.contains(&op.as_str())
                && up
                    .children()
                    .first()
                    .is_some_and(|&lhs| is_ancestor_of(parents, lhs, node))
            {
                return (true, op == "=");
            }
        }
        K::UNARY_OPERATOR => {
            let op = up.unary_operator_spelling();
            if matches!(op.as_str(), "++" | "--") {
                return (true, false);
            }
            if op == "&" {
                let up_ct = up.ty().canonical();
                if up_ct.kind() == TK::POINTER && pointee_chain_is_const(up_ct.pointee()) {
                    return (false, false);
                }
                return (true, true);
            }
        }
        K::ARRAY_SUBSCRIPT_EXPR => {
            if up
                .children()
                .first()
                .is_some_and(|&base| is_ancestor_of(parents, base, node))
            {
                if pointee_chain_is_const(up.ty())
                    && !subobject_lvalue_mutates(up, parents, depth + 1)
                {
                    return (false, false);
                }
                return (true, false);
            }
        }
        K::CALL_EXPR => {
            let sp = up.spelling();
            if let Some(op_suffix) = sp.strip_prefix("operator") {
                let raw_ch = call_filtered_children(up);
                if operator_call_first_operand(&raw_ch)
                    .is_some_and(|op0| is_ancestor_of(parents, op0, node))
                {
                    if ASSIGN_TOKENS.contains(&op_suffix) {
                        return (true, op_suffix == "=");
                    }
                    if matches!(op_suffix, "++" | "--") {
                        return (true, false);
                    }
                    if op_suffix == "[]" {
                        if up.referenced().is_some_and(|m| m.is_const_method())
                            && !subobject_lvalue_mutates(up, parents, depth + 1)
                        {
                            let read_only_scalar =
                                is_scalar_kind(strip_ref(up.ty()).canonical().kind())
                                    && strip_up(parents, up).is_none_or(|p| match p.kind() {
                                        K::VAR_DECL => !matches!(
                                            p.ty().canonical().kind(),
                                            TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                                        ),
                                        K::RETURN_STMT => {
                                            let mut cur = p;
                                            while let Some(anc) = parent_of(parents, cur) {
                                                if is_func_kind(anc.kind()) {
                                                    return !matches!(
                                                        anc.result_type().canonical().kind(),
                                                        TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                                                    );
                                                }
                                                if anc.kind() == K::LAMBDA_EXPR {
                                                    return anc
                                                        .ty()
                                                        .canonical()
                                                        .methods()
                                                        .into_iter()
                                                        .find(|m| m.spelling() == "operator()")
                                                        .is_some_and(|op| {
                                                            !matches!(
                                                                op.result_type().canonical().kind(),
                                                                TK::LVALUEREFERENCE
                                                                    | TK::RVALUEREFERENCE
                                                            )
                                                        });
                                                }
                                                cur = anc;
                                            }
                                            false
                                        }
                                        K::CONDITIONAL_OPERATOR => p
                                            .children()
                                            .first()
                                            .is_some_and(|&c| is_ancestor_of(parents, c, up)),
                                        K::BINARY_OPERATOR => {
                                            p.binary_operator_spelling() != ","
                                        }
                                        K::CONSTRUCTOR => false,
                                        k if is_cast_kind(k) || k == K::CXX_DYNAMIC_CAST_EXPR => {
                                            !matches!(
                                                p.ty().canonical().kind(),
                                                TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                                            )
                                        }
                                        _ => true,
                                    });
                            if pointee_chain_is_const(up.ty()) || read_only_scalar {
                                return (false, false);
                            }
                        }
                        return (true, false);
                    }
                }
            }
        }
        _ => {}
    }
    (false, false)
}

/// Children of a call split into the callee reference, the receiver of a
/// non-static member call, and the arguments in parameter order. libclang
/// places the callee reference first for ordinary and member calls, but
/// between the operands for operator calls (`a = b` is `[a, operator=, b]`);
/// constructor calls have no callee child.
pub struct CallParts<'tu> {
    pub callee_ref: Option<Cursor<'tu>>,
    pub receiver: Option<Cursor<'tu>>,
    pub args: Vec<Cursor<'tu>>,
}

pub fn call_parts<'tu>(call: Cursor<'tu>) -> CallParts<'tu> {
    let raw = call_filtered_children(call);
    let callee = call.referenced();
    let is_member = callee.is_some_and(|c| {
        matches!(c.kind(), K::CXX_METHOD | K::CONVERSION_FUNCTION) && !c.is_static_method()
    });
    let callee_idx = raw.iter().enumerate().position(|(i, c)| {
        let s = strip_implicit(*c);
        matches!(s.kind(), K::DECL_REF_EXPR | K::MEMBER_REF_EXPR)
            && s.referenced().is_some_and(|r| {
                is_func_kind(r.kind()) && (i == 0 || callee.is_some_and(|k| k.usr() == r.usr()))
            })
    });
    match callee_idx {
        Some(0) => {
            let s = strip_implicit(raw[0]);
            let receiver = (is_member && s.kind() == K::MEMBER_REF_EXPR)
                .then(|| s.children().first().copied())
                .flatten();
            CallParts { callee_ref: Some(raw[0]), receiver, args: raw[1..].to_vec() }
        }
        Some(1) => {
            let mut args = raw[2..].to_vec();
            let receiver = if is_member {
                Some(raw[0])
            } else {
                args.insert(0, raw[0]);
                None
            };
            CallParts { callee_ref: Some(raw[1]), receiver, args }
        }
        _ => CallParts { callee_ref: None, receiver: None, args: raw },
    }
}

/// The argument expressions of `call`, without the callee and receiver.
pub fn call_args<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    call_parts(call).args
}

pub fn call_arg_param_pairs<'tu>(call: Cursor<'tu>) -> Vec<(Cursor<'tu>, Cursor<'tu>)> {
    let Some(callee) = call.referenced() else {
        return Vec::new();
    };
    call_parts(call).args.into_iter().zip(callee.arguments()).collect()
}

pub(super) fn init_list_binds_ref_field(
    init_list: Cursor<'_>,
    node: Cursor<'_>,
    parents: &Parents<'_>,
    require_non_const: bool,
) -> bool {
    if !matches!(init_list.kind(), K::INIT_LIST_EXPR | K::CXX_PAREN_LIST_INIT_EXPR) {
        return false;
    }
    let ct = init_list.ty().canonical();
    if ct.kind() != TK::RECORD {
        return false;
    }
    let matches_ref = |ft: Type<'_>| {
        let fc = ft.canonical();
        fc.kind() == TK::LVALUEREFERENCE
            && (!require_non_const || !fc.pointee().is_const_qualified())
    };
    let fields = ct.fields();
    let bases = ct.base_classes();
    let elems = init_list.children();
    if bases.is_empty() && elems.len() <= fields.len() {
        if let Some(idx) = elems.iter().position(|&e| is_ancestor_of(parents, e, node)) {
            return matches_ref(fields[idx].ty());
        }
    }
    fields.iter().any(|f| matches_ref(f.ty()))
}

pub(super) fn passed_to_nonconst_param(node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    let Some(up_c) = strip_up(parents, node) else {
        return false;
    };
    if init_list_binds_ref_field(up_c, node, parents, true) {
        return true;
    }
    if up_c.kind() != K::CALL_EXPR {
        return false;
    }
    for (arg_c, parm_c) in call_arg_param_pairs(up_c) {
        if is_ancestor_of(parents, arg_c, node) {
            let pt = parm_c.ty().canonical();
            if matches!(pt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
                && !pt.pointee().is_const_qualified()
            {
                return true;
            }
        }
    }
    false
}

pub fn scalar_decl_ref_is_borrowed(ref_node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    let Some(up) = strip_up(parents, ref_node) else {
        return false;
    };
    if up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "&" {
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
    if init_list_binds_ref_field(up, ref_node, parents, false) {
        return true;
    }
    if up.kind() == K::CALL_EXPR {
        for (arg_c, parm_c) in call_arg_param_pairs(up) {
            if is_ancestor_of(parents, arg_c, ref_node)
                && parm_c.ty().canonical().kind() == TK::LVALUEREFERENCE
            {
                return true;
            }
        }
    }
    false
}

pub fn member_or_deref_mutates(ref_node: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if let Some(up) = strip_up(parents, ref_node) {
        let is_star_deref = (up.kind() == K::UNARY_OPERATOR
            && up.unary_operator_spelling() == "*")
            || (up.kind() == K::CALL_EXPR
                && up.spelling() == "operator*"
                && operator_call_first_operand(&call_filtered_children(up))
                    .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node)));
        if is_star_deref {
            if direct_node_mutation(up, parents).0 || passed_to_nonconst_param(up, parents) {
                return true;
            }
            if let Some(up_d) = strip_up(parents, up) {
                if up_d.kind() == K::MEMBER_REF_EXPR && member_ref_mutates(up_d, parents) {
                    return true;
                }
            }
        }

        let mem_target = if up.kind() == K::MEMBER_REF_EXPR {
            Some(up)
        } else if up.kind() == K::CALL_EXPR
            && up.spelling() == "operator->"
            && operator_call_first_operand(&call_filtered_children(up))
                .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node))
        {
            strip_up(parents, up).filter(|c| c.kind() == K::MEMBER_REF_EXPR)
        } else {
            None
        };
        if let Some(mem_c) = mem_target {
            if member_ref_mutates(mem_c, parents) {
                return true;
            }
        }
    }

    let is_ref_or_ptr = ref_node.referenced().is_some_and(|r| {
        let ct = r.ty().canonical();
        matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
    });
    let is_nonconst_ref_or_ptr = ref_node.referenced().is_some_and(|r| {
        let ct = r.ty().canonical();
        matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
            && !ct.pointee().is_const_qualified()
    });
    if is_nonconst_ref_or_ptr {
        if ref_node
            .referenced()
            .is_some_and(|r| r.ty().canonical().kind() == TK::LVALUEREFERENCE)
            && direct_node_mutation(ref_node, parents).0
        {
            return true;
        }
        if passed_to_nonconst_param(ref_node, parents) {
            return true;
        }
    } else if !is_ref_or_ptr
        && ref_node
            .referenced()
            .is_some_and(|r| !is_const_type(r.ty()))
    {
        if passed_to_nonconst_param(ref_node, parents) {
            return true;
        }
        if let Some(up) = strip_up(parents, ref_node) {
            if up.kind() == K::UNARY_OPERATOR && up.unary_operator_spelling() == "&" {
                if passed_to_nonconst_param(up, parents) || direct_node_mutation(up, parents).0 {
                    return true;
                }
            } else if direct_node_mutation(ref_node, parents).0 {
                return true;
            }
        }
    } else if let Some(up) = strip_up(parents, ref_node) {
        // A `const` object or `const T&` may still expose a mutable lvalue
        // through `operator[] const` (e.g. `absl::Span<int>`, `unique_ptr<int[]>`).
        if (up.kind() == K::ARRAY_SUBSCRIPT_EXPR
            || (up.kind() == K::CALL_EXPR && up.spelling() == "operator[]"))
            && direct_node_mutation(ref_node, parents).0
        {
            return true;
        }
    }
    false
}

pub(super) fn member_ref_mutates(mem_c: Cursor<'_>, parents: &Parents<'_>) -> bool {
    if let Some(m) = mem_c.referenced() {
        if matches!(
            m.kind(),
            K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
        ) {
            if !m.is_const_method() {
                return true;
            }
            if let Some(call_c) = strip_up(parents, mem_c).filter(|p| p.kind() == K::CALL_EXPR) {
                let m_rt = m.result_type().canonical();
                let rt = if m_rt.kind() != TK::INVALID {
                    m_rt
                } else {
                    call_c.ty().canonical()
                };
                let yields_mut_handle = matches!(
                    rt.kind(),
                    TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER
                ) && !pointee_chain_is_const(rt.pointee())
                    && !type_has_attr(rt.pointee(), "rust::runtime_owned");
                if yields_mut_handle {
                    if subobject_lvalue_mutates(call_c, parents, 0) {
                        return true;
                    }
                    if let Some(cp) = strip_up(parents, call_c) {
                        match cp.kind() {
                            K::VAR_DECL => {
                                let vc = cp.ty().canonical();
                                if matches!(
                                    vc.kind(),
                                    TK::POINTER | TK::LVALUEREFERENCE | TK::RVALUEREFERENCE
                                ) && !pointee_chain_is_const(vc.pointee())
                                {
                                    return true;
                                }
                            }
                            K::RETURN_STMT => {
                                let mut cur = cp;
                                while let Some(anc) = parent_of(parents, cur) {
                                    if is_func_kind(anc.kind()) {
                                        let rrt = anc.result_type().canonical();
                                        if !anc.is_const_method()
                                            && matches!(
                                                rrt.kind(),
                                                TK::POINTER
                                                    | TK::LVALUEREFERENCE
                                                    | TK::RVALUEREFERENCE
                                            )
                                            && !pointee_chain_is_const(rrt.pointee())
                                        {
                                            return true;
                                        }
                                        break;
                                    }
                                    cur = anc;
                                }
                            }
                            K::BINARY_OPERATOR if cp.binary_operator_spelling() == "=" => {
                                let ch = cp.children();
                                if let Some(&lhs) = ch.first() {
                                    if !is_ancestor_of(parents, lhs, call_c) {
                                        let lc = lhs.ty().canonical();
                                        if matches!(
                                            lc.kind(),
                                            TK::POINTER
                                                | TK::LVALUEREFERENCE
                                                | TK::RVALUEREFERENCE
                                        ) && !pointee_chain_is_const(lc.pointee())
                                        {
                                            return true;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            return false;
        }
        if m.kind() == K::FIELD_DECL {
            if direct_node_mutation(mem_c, parents).0 || passed_to_nonconst_param(mem_c, parents) {
                return true;
            }
            if m.ty().canonical().kind() != TK::POINTER {
                if let Some(up) = strip_up(parents, mem_c) {
                    if up.kind() == K::MEMBER_REF_EXPR {
                        return member_ref_mutates(up, parents);
                    }
                }
            }
        }
    }
    false
}

pub fn field_use(
    ref_node: Cursor<'_>,
    field: Cursor<'_>,
    parents: &Parents<'_>,
) -> (bool, bool, bool) {
    let (mut mutate, mut reassign) = direct_node_mutation(ref_node, parents);
    let mut deref = false;
    let field_ck = field.ty().canonical().kind();

    if let Some(up_c) = strip_up(parents, ref_node) {
        if up_c.kind() == K::MEMBER_REF_EXPR {
            if field_ck == TK::POINTER {
                if non_owning_ptr(field) {
                    deref = true;
                }
            } else {
                if non_owning_ptr(field) && field.ty().kind() == TK::LVALUEREFERENCE {
                    deref = true;
                }
                if let Some(m) = up_c.referenced() {
                    if matches!(
                        m.kind(),
                        K::CXX_METHOD | K::CONVERSION_FUNCTION | K::FUNCTION_TEMPLATE
                    ) {
                        if !m.is_const_method() {
                            mutate = true;
                            if non_owning_ptr(field) || is_unique_ptr_type(field.ty()) {
                                reassign = true;
                            }
                        } else if member_ref_mutates(up_c, parents) {
                            mutate = true;
                        }
                    }
                }
            }
        } else if up_c.kind() == K::UNARY_OPERATOR
            && up_c.unary_operator_spelling() == "*"
            && non_owning_ptr(field)
        {
            deref = true;
        } else if up_c.kind() == K::ARRAY_SUBSCRIPT_EXPR
            && up_c
                .children()
                .first()
                .is_some_and(|&base| is_ancestor_of(parents, base, ref_node))
            && non_owning_ptr(field)
        {
            deref = true;
        } else if up_c.kind() == K::CALL_EXPR
            && matches!(up_c.spelling().as_str(), "operator->" | "operator*" | "operator[]")
            && operator_call_first_operand(&call_filtered_children(up_c))
                .is_some_and(|op0| is_ancestor_of(parents, op0, ref_node))
            && non_owning_ptr(field)
        {
            deref = true;
        }
    }

    if member_or_deref_mutates(ref_node, parents) {
        mutate = true;
    }
    (mutate, reassign, deref)
}

pub fn local_defs<'tu>(
    tu: &'tu TranslationUnit<'_>,
    allowed: &HashSet<String>,
) -> Vec<Cursor<'tu>> {
    let mut out = Vec::new();
    let mut stack = vec![tu.cursor()];
    while let Some(c) = stack.pop() {
        for ch in c.children() {
            let Some(f) = ch.location().file else {
                continue;
            };
            if !allowed.contains(&lex_normpath(&f)) {
                continue;
            }
            out.push(ch);
            if is_scope_kind(ch.kind())
                || matches!(ch.kind(), K::CLASS_DECL | K::STRUCT_DECL | K::CLASS_TEMPLATE)
            {
                stack.push(ch);
            }
        }
    }
    out
}

pub fn field_pointee_or_elem_is_const(ft: Type<'_>) -> bool {
    let ct = strip_ref(ft);
    if ct.kind() == TK::POINTER {
        return ct.pointee().is_const_qualified();
    }
    if is_pointer_like(ft) || type_has_attr(ft, "rust::box") || type_has_attr(ft, "rust::owns_args") {
        if ct.num_template_arguments() > 0 {
            if let Some(a0) = ct.template_argument_type(0) {
                return a0.is_const_qualified();
            }
        }
    }
    false
}

/// Checks whether every `return` expression in `body` of `const` method
/// `callee` projects exclusively from non-`const` fields of `this` (or
/// `nullptr` / `this`), never from a `const` field, parameter, or static.
pub fn callee_returns_only_nonconst_this_projection(
    callee: Cursor<'_>,
    body: Cursor<'_>,
) -> bool {
    fn check(callee: Cursor<'_>, body: Cursor<'_>, depth: usize) -> bool {
        if depth > 3 {
            return false;
        }
        let Some(owner) = owning_class(callee) else {
            return false;
        };
        let mut owner_usrs = HashSet::new();
        let owner_def = owner.definition().unwrap_or(owner);
        owner_usrs.insert(owner_def.usr());
        for b in owner_def.ty().canonical().base_classes() {
            if let Some(bd) = type_decl(b.ty()) {
                owner_usrs.insert(bd.definition().unwrap_or(bd).usr());
            }
        }

        fn is_proj(
            e: Cursor<'_>,
            owner_usrs: &HashSet<String>,
            valid_locals: &HashSet<String>,
            depth: usize,
        ) -> bool {
            let e = strip_implicit(e);
            match e.kind() {
                K::CXX_NULL_PTR_LITERAL_EXPR | K::GNU_NULL_EXPR | K::CXX_THIS_EXPR => true,
                K::DECL_REF_EXPR => e
                    .referenced()
                    .is_some_and(|r| r.kind() == K::VAR_DECL && valid_locals.contains(&r.usr())),
                K::UNARY_OPERATOR => {
                    matches!(e.unary_operator_spelling().as_str(), "&" | "*")
                        && e.children()
                            .first()
                            .is_some_and(|&c| is_proj(c, owner_usrs, valid_locals, depth))
                }
                K::PAREN_EXPR
                | K::CXX_STATIC_CAST_EXPR
                | K::CXX_REINTERPRET_CAST_EXPR
                | K::CSTYLE_CAST_EXPR => {
                    let ch: Vec<_> = e
                        .children()
                        .into_iter()
                        .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF))
                        .collect();
                    ch.len() == 1 && is_proj(ch[0], owner_usrs, valid_locals, depth)
                }
                K::CONDITIONAL_OPERATOR => {
                    let ch = e.children();
                    ch.len() == 3
                        && is_proj(ch[1], owner_usrs, valid_locals, depth)
                        && is_proj(ch[2], owner_usrs, valid_locals, depth)
                }
                K::ARRAY_SUBSCRIPT_EXPR => e
                    .children()
                    .first()
                    .is_some_and(|&base| is_proj(base, owner_usrs, valid_locals, depth)),
                K::BINARY_OPERATOR => {
                    let ch = e.children();
                    is_pointer_like(e.ty())
                        && matches!(e.binary_operator_spelling().as_str(), "+" | "-")
                        && ch.len() == 2
                        && ((is_proj(ch[0], owner_usrs, valid_locals, depth)
                            && is_scalar_kind(ch[1].ty().canonical().kind()))
                            || (is_proj(ch[1], owner_usrs, valid_locals, depth)
                                && is_scalar_kind(ch[0].ty().canonical().kind())))
                }
                K::MEMBER_REF_EXPR => {
                    let Some(f) = e.referenced().filter(|r| r.kind() == K::FIELD_DECL) else {
                        return false;
                    };
                    if is_const_type(f.ty()) || field_pointee_or_elem_is_const(f.ty()) {
                        return false;
                    }
                    let ch = e.children();
                    if ch.is_empty() {
                        owning_class(f)
                            .map(|oc| oc.definition().unwrap_or(oc).usr())
                            .is_some_and(|u| owner_usrs.contains(&u))
                    } else {
                        is_proj(ch[0], owner_usrs, valid_locals, depth)
                    }
                }
                K::CALL_EXPR => {
                    let Some(c2) = e.referenced() else {
                        return false;
                    };
                    let parts = call_parts(e);
                    if c2.kind() == K::CXX_METHOD && !c2.is_static_method() {
                        if c2.is_in_system_header()
                            && c2.spelling() == "operator()"
                            && parts
                                .args
                                .first()
                                .is_some_and(|&a0| is_proj(a0, owner_usrs, valid_locals, depth))
                        {
                            return true;
                        }
                        let recv_ok = match parts.receiver {
                            None => true,
                            Some(r) => is_proj(r, owner_usrs, valid_locals, depth),
                        };
                        if !recv_ok {
                            return false;
                        }
                        if matches!(
                            c2.spelling().as_str(),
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
                                | "find"
                                | "value"
                        ) && parts.receiver.is_some()
                        {
                            return true;
                        }
                        if c2.is_const_method()
                            && parts
                                .receiver
                                .is_none_or(|r| strip_implicit(r).kind() == K::CXX_THIS_EXPR)
                        {
                            if let Some(def2) = c2.definition() {
                                if let Some(b2) =
                                    def2.children().into_iter().find(|x| x.kind() == K::COMPOUND_STMT)
                                {
                                    return check(def2, b2, depth + 1);
                                }
                            }
                        }
                    } else if matches!(c2.kind(), K::FUNCTION_DECL | K::FUNCTION_TEMPLATE)
                        && matches!(qualified_namespaces(c2).last().map(String::as_str), Some("std" | "base"))
                        && (matches!(
                            c2.spelling().as_str(),
                            "find" | "find_if" | "begin" | "end" | "data" | "as_const"
                        ) || c2.spelling().starts_with("Find"))
                        && parts
                            .args
                            .first()
                            .is_some_and(|&a0| is_proj(a0, owner_usrs, valid_locals, depth))
                    {
                        return true;
                    }
                    false
                }
                _ => false,
            }
        }

        let mut stmts_outside_lambdas = Vec::new();
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            stmts_outside_lambdas.push(cur);
            if cur.kind() == K::LAMBDA_EXPR {
                continue;
            }
            for ch in cur.children().into_iter().rev() {
                if ch.kind() != K::LAMBDA_EXPR {
                    stack.push(ch);
                }
            }
        }

        let local_decls: Vec<Cursor<'_>> = stmts_outside_lambdas
            .iter()
            .copied()
            .filter(|n| n.kind() == K::VAR_DECL && n.storage_class() != StorageClass::STATIC)
            .collect();
        let mut valid_locals = HashSet::new();
        loop {
            let before = valid_locals.len();
            for d in &local_decls {
                let u = d.usr();
                if valid_locals.contains(&u) {
                    continue;
                }
                let init = d
                    .children()
                    .into_iter()
                    .filter(|c| {
                        !matches!(c.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF)
                            && !c.kind().is_attribute()
                    })
                    .last();
                if !init.is_some_and(|i| is_proj(i, &owner_usrs, &valid_locals, depth)) {
                    continue;
                }
                let bad_reassign = stmts_outside_lambdas.iter().any(|n| match n.kind() {
                    K::BINARY_OPERATOR if n.binary_operator_spelling() == "=" => {
                        let ch = n.children();
                        ch.len() == 2
                            && strip_implicit(ch[0])
                                .referenced()
                                .is_some_and(|r| r.usr() == u)
                            && !is_proj(ch[1], &owner_usrs, &valid_locals, depth)
                    }
                    _ => false,
                });
                if !bad_reassign {
                    valid_locals.insert(u);
                }
            }
            if valid_locals.len() == before {
                break;
            }
        }

        let returns: Vec<Cursor<'_>> = stmts_outside_lambdas
            .into_iter()
            .filter(|n| n.kind() == K::RETURN_STMT)
            .collect();
        !returns.is_empty()
            && returns.into_iter().all(|r| {
                r.children()
                    .first()
                    .is_some_and(|&e| is_proj(e, &owner_usrs, &valid_locals, depth))
            })
    }
    check(callee, body, 0)
}

/// Checks whether `body` of `const` method `callee` has a `return` expression
/// directly projecting from a `const` field of `this`, a `const`-pointee
/// parameter, a `const` static/global, or a string literal.
pub fn callee_returns_known_const_source(callee: Cursor<'_>, body: Cursor<'_>) -> bool {
    let owner = owning_class(callee);
    fn is_const_src(e: Cursor<'_>, owner: Option<Cursor<'_>>) -> bool {
        let e = strip_implicit(e);
        match e.kind() {
            K::STRING_LITERAL => true,
            K::UNARY_OPERATOR if matches!(e.unary_operator_spelling().as_str(), "&" | "*") => {
                e.children().first().is_some_and(|&c| is_const_src(c, owner))
            }
            K::PAREN_EXPR
            | K::CXX_STATIC_CAST_EXPR
            | K::CXX_REINTERPRET_CAST_EXPR
            | K::CSTYLE_CAST_EXPR => {
                let ch: Vec<_> = e
                    .children()
                    .into_iter()
                    .filter(|c| !matches!(c.kind(), K::TYPE_REF | K::NAMESPACE_REF | K::TEMPLATE_REF))
                    .collect();
                ch.len() == 1 && is_const_src(ch[0], owner)
            }
            K::CONDITIONAL_OPERATOR => {
                let ch = e.children();
                ch.len() == 3 && (is_const_src(ch[1], owner) || is_const_src(ch[2], owner))
            }
            K::ARRAY_SUBSCRIPT_EXPR => e
                .children()
                .first()
                .is_some_and(|&base| is_const_src(base, owner)),
            K::DECL_REF_EXPR => e.referenced().is_some_and(|r| match r.kind() {
                K::PARM_DECL => {
                    let pt = r.ty().canonical();
                    matches!(pt.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
                        && pt.pointee().is_const_qualified()
                }
                K::VAR_DECL => is_nonlocal_var_decl(r) && is_const_type(r.ty()),
                _ => false,
            }),
            K::MEMBER_REF_EXPR => {
                if let Some(f) = own_field_ref(e, owner) {
                    if is_const_type(f.ty()) || field_pointee_or_elem_is_const(f.ty()) {
                        return true;
                    }
                }
                e.children().first().is_some_and(|&b| is_const_src(b, owner))
            }
            K::CALL_EXPR => {
                let parts = call_parts(e);
                e.referenced().is_some_and(|c2| {
                    c2.kind() == K::CXX_METHOD
                        && matches!(
                            c2.spelling().as_str(),
                            "get" | "data" | "c_str" | "operator[]" | "at" | "operator*" | "operator->"
                        )
                        && parts.receiver.is_some_and(|r| is_const_src(r, owner))
                })
            }
            _ => false,
        }
    }
    body.walk().into_iter().any(|n| {
        n.kind() == K::RETURN_STMT
            && n.children().first().is_some_and(|&e| is_const_src(e, owner))
    })
}
