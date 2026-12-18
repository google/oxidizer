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

//! Chromium, Blink, Oilpan, and JNI contract rules separated from the
//! target-agnostic C/C++ analyzer and Rust shadow emitter.

use std::collections::{BTreeSet, HashMap};
use std::sync::LazyLock;

use clang_sys::{Cursor, CursorKind as K, TranslationUnit, Type, TypeKind as TK};

pub fn is_callback_container(first_ns: Option<&str>, name: &str) -> bool {
    crate::config::chrome_rules_enabled()
        && first_ns == Some("base")
        && name == "circular_deque"
}

pub fn is_projection_accessor(qn: &str, method_name: &str) -> bool {
    crate::config::chrome_rules_enabled()
        && qn.starts_with("base::")
        && matches!(
            method_name,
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
        )
}

pub fn is_jni_stub_name(qname: &str) -> bool {
    crate::config::chrome_rules_enabled()
        && qname.rsplit("::").next().is_some_and(|n| n.starts_with("Java_"))
}

/// Perfetto TrackEvent / DataSource helpers expanded by `TRACE_EVENT*` /
/// `TRACE_STATE` macros. They invoke their callback argument synchronously on
/// the calling thread when tracing is enabled and never retain it.
pub fn is_sync_trace_callback_callee(qname: &str) -> bool {
    if !crate::config::chrome_rules_enabled() {
        return false;
    }
    let Some((prefix, method)) = qname.rsplit_once("::") else {
        return false;
    };
    if !matches!(
        prefix,
        "perfetto::DataSource"
            | "perfetto::TrackEvent"
            | "perfetto::internal::TrackEvent"
            | "perfetto::internal::TrackEventDataSource"
    ) {
        return false;
    }
    matches!(
        method,
        "CallIfEnabled"
            | "CallIfCategoryEnabled"
            | "Trace"
            | "TraceWithInstances"
            | "TraceState"
            | "TraceForCategory"
            | "TraceForCategoryBody"
            | "TraceForCategoryImpl"
            | "TraceForCategoryImplNoTimestamp"
            | "TraceForCategoryLegacy"
            | "TraceForCategoryLegacyBody"
            | "TraceForCategoryLegacyWithId"
            | "TraceForCategoryLegacyWithIdBody"
    )
}

fn type_decl_qname(t: Type<'_>) -> Option<String> {
    let ct = t.canonical();
    let decl = ct.declaration().filter(|d| d.kind() != K::NO_DECL_FOUND)?;
    Some(crate::analyzer::canonical_qualified_name(decl))
}

fn is_base_callback_type(t: Type<'_>) -> bool {
    matches!(
        type_decl_qname(t).as_deref(),
        Some("base::OnceCallback" | "base::RepeatingCallback")
    )
}

fn param_position(param: Cursor<'_>, parent: Cursor<'_>) -> Option<(usize, usize)> {
    let args = parent.arguments();
    if !args.is_empty() {
        return args.iter().position(|p| p.key() == param.key()).map(|i| (i, args.len()));
    }
    let parms: Vec<Cursor<'_>> =
        parent.children().into_iter().filter(|c| c.kind() == K::PARM_DECL).collect();
    parms.iter().position(|p| p.key() == param.key()).map(|i| (i, parms.len()))
}

fn first_param_is_scoped_refptr(parent: Cursor<'_>) -> bool {
    let args = parent.arguments();
    let first = if !args.is_empty() {
        args.first().copied()
    } else {
        parent.children().into_iter().find(|c| c.kind() == K::PARM_DECL)
    };
    first.and_then(|p| type_decl_qname(p.ty())).as_deref() == Some("scoped_refptr")
}

fn is_mojo_proxy_response_callback(
    param: Cursor<'_>,
    parent: Cursor<'_>,
    idx: usize,
    argc: usize,
) -> bool {
    if idx + 1 != argc
        || parent.kind() != K::CXX_METHOD
        || parent.result_type().canonical().kind() != TK::VOID
        || param.spelling() != "callback"
    {
        return false;
    }
    let Some(owner) = crate::analyzer::owning_class(parent) else {
        return false;
    };
    if !owner.spelling().ends_with("Proxy") {
        return false;
    }
    let Some(file) = parent.location().file else {
        return false;
    };
    if !(file.ends_with(".mojom.h") || file.ends_with(".mojom-blink.h")) {
        return false;
    }
    let expected_suffix = format!("{}Callback", parent.spelling());
    param.ty().spelling().ends_with(&expected_suffix) && is_base_callback_type(param.ty())
}

fn trailing_ident(qname: &'static str) -> &'static str {
    qname.rsplit("::").next().unwrap_or(qname)
}

fn index_static_table(
    entries: &'static [(&'static str, &'static [&'static str])],
) -> HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>> {
    let mut map: HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>> =
        HashMap::new();
    for &(qname, contracts) in entries {
        map.entry(trailing_ident(qname)).or_default().push((qname, contracts));
    }
    map
}

fn lookup_static_rule(
    index: &HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
    decl: Cursor<'_>,
) -> Option<(&'static str, &'static [&'static str])> {
    let sp = decl.spelling();
    let entries = index.get(sp.as_str())?;
    let qn = crate::analyzer::canonical_qualified_name(decl);
    entries.iter().find(|(q, _)| *q == qn).copied()
}

fn lookup_static_table(
    index: &HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
    decl: Cursor<'_>,
) -> &'static [&'static str] {
    lookup_static_rule(index, decl).map_or(&[], |(_, contracts)| contracts)
}

fn is_sequence_bound_posting_ctor(decl: Cursor<'_>) -> bool {
    !decl.is_defaulted_method()
        && !decl.is_copy_constructor()
        && !decl.is_move_constructor()
        && first_param_is_scoped_refptr(decl)
}

const ENUM_CONTRACTS: &[(&str, &[&str])] = &[
    ("partition_alloc::internal::RawPtrTraits::kMayDangle", &["rust::unverified_trait"]),
    ("partition_alloc::internal::RawPtrTraits::kNoOpImpl", &["rust::unverified_trait"]),
    (
        "partition_alloc::internal::RawPtrTraits::kIsUnprotectedInRelease",
        &["rust::unverified_trait"],
    ),
];

static ENUM_CONTRACTS_INDEX: LazyLock<
    HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
> = LazyLock::new(|| index_static_table(ENUM_CONTRACTS));

const LOCKS_REQUIRED: &[(&str, &[&str])] = &[
    ("base::DeferredSequencedTaskRunner::StartImpl", &["lock_"]),
    ("base::DeferredSequencedTaskRunner::QueueDeferredTask", &["lock_"]),
];

static LOCKS_REQUIRED_INDEX: LazyLock<
    HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
> = LazyLock::new(|| index_static_table(LOCKS_REQUIRED));

const TYPE_CONTRACTS: &[(&str, &[&str])] = &[
    ("_JNIEnv", &["rust::runtime_owned"]),
    ("_jobject", &["rust::runtime_owned"]),
    ("base::raw_ptr", &["gsl::Pointer", "rust::raw_ptr"]),
    ("base::raw_ref", &["gsl::Pointer", "rust::raw_ptr"]),
    ("base::Feature", &["rust::send", "rust::sync"]),
    ("base::FeatureWithCountryRestriction", &["rust::send", "rust::sync"]),
    ("base::android::FeatureMap", &["rust::send", "rust::sync"]),
    ("base::Location", &["rust::send", "rust::sync"]),
    ("base::TaskRunner", &["rust::send", "rust::sync"]),
    ("base::SequencedTaskRunner", &["rust::send", "rust::sync"]),
    ("base::SingleThreadTaskRunner", &["rust::send", "rust::sync"]),
    ("base::TimeDelta", &["rust::send", "rust::sync"]),
    ("base::Time", &["rust::send", "rust::sync"]),
    ("base::TimeTicks", &["rust::send", "rust::sync"]),
    ("os_crypt_async::Encryptor", &["rust::send", "rust::sync"]),
    ("gpu::RefCountedLock", &["rust::send", "rust::sync"]),
    ("base::FilePath", &["rust::send", "rust::sync", "rust::inert_copy"]),
    ("GURL", &["rust::send", "rust::sync", "rust::inert_copy"]),
    ("base::Lock", &["rust::send", "rust::sync", "rust::lock"]),
    ("base::internal::CheckedLock", &["rust::send", "rust::sync", "rust::lock"]),
    ("base::internal::BasicAutoLock", &["rust::lock_guard"]),
    ("base::internal::BasicAutoUnlock", &["rust::lock_release"]),
    ("base::internal::flat_tree", &["rust::owns_args"]),
    ("base::flat_tree_internal::flat_tree", &["rust::owns_args"]),
    ("base::flat_map", &["rust::owns_args"]),
    ("base::circular_deque", &["rust::owns_args"]),
    ("base::AtomicSequenceNumberT", &["rust::atomic"]),
    ("base::OnceCallback", &["rust::fn_mut"]),
    ("base::RepeatingCallback", &["rust::fn_mut"]),
    ("base::FunctionRef", &["gsl::Pointer", "rust::fn_mut"]),
    ("base::LazyInstance", &["rust::lazy_lock"]),
    ("base::NoDestructor", &["rust::lazy_lock"]),
    ("base::subtle::RefCountedBase", &["rust::rc"]),
    ("base::RefCounted", &["rust::rc"]),
    ("base::RefCountedThreadSafe", &["rust::rc"]),
    ("base::RefCountedDeleteOnSequence", &["rust::rc"]),
    ("scoped_refptr", &["rust::rc"]),
    ("base::subtle::RefCountedThreadSafeBase", &["rust::rc", "rust::rc_atomic"]),
    ("base::WeakPtr", &["rust::weak"]),
    ("base::internal::WeakPtrFactoryBase", &["rust::weak", "rust::drop_cancels"]),
    ("base::WeakPtrFactory", &["rust::weak", "rust::drop_cancels"]),
    ("base::ObserverList", &["rust::snapshot_iter"]),
    ("base::ObserverListThreadSafe", &["rust::snapshot_iter"]),
    ("base::CallbackListSubscription", &["rust::drop_cancels"]),
    ("base::ScopedMultiSourceObservation", &["rust::drop_cancels"]),
    ("base::ScopedObservation", &["rust::drop_cancels"]),
    ("base::CancelableTaskTracker", &["rust::drop_cancels"]),
    ("base::internal::TimerBase", &["rust::drop_cancels"]),
    ("base::DelayTimer", &["rust::drop_cancels"]),
    ("base::WallClockTimer", &["rust::drop_cancels"]),
    ("mojo::internal::AssociatedReceiverBase", &["rust::drop_cancels"]),
    ("mojo::AssociatedReceiver", &["rust::drop_cancels"]),
    ("mojo::AssociatedRemote", &["rust::drop_cancels"]),
    ("mojo::Receiver", &["rust::drop_cancels"]),
    ("mojo::ReceiverSetBase", &["rust::drop_cancels"]),
    ("mojo::Remote", &["rust::drop_cancels"]),
    ("mojo::RemoteSetImpl", &["rust::drop_cancels"]),
    ("mojo::SimpleWatcher", &["rust::drop_cancels"]),
    ("base::SequenceBound", &["rust::sequence_bound"]),
    ("base::SupportsUserData", &["rust::region(context)"]),
    ("PrefService", &["rust::region(context)"]),
    ("content::RenderFrameHost", &["rust::region(context)"]),
    ("base::SupportsUserData::Data", &["rust::scoped_to(context)"]),
    ("content::internal::DocumentServiceBase", &["rust::scoped_to(context)"]),
    ("content::WebContentsObserver", &["rust::scoped_to(context)"]),
    ("KeyedService", &["rust::region(context)", "rust::scoped_to(context)"]),
    ("RefcountedKeyedService", &["rust::region(context)", "rust::scoped_to(context)"]),
    ("cppgc::internal::BasicMember", &["gsl::Pointer"]),
    ("blink::StringImpl", &["rust::rc_atomic", "rust::send", "rust::sync"]),
    ("blink::StringView", &["gsl::Pointer"]),
    ("blink::Vector", &["rust::owns_args"]),
    ("blink::Deque", &["rust::owns_args"]),
    ("blink::HashMap", &["rust::owns_args"]),
    ("blink::HashSet", &["rust::owns_args"]),
    ("jni_zero::JavaRef", &["rust::owned_by_peer"]),
    ("jni_zero::internal::JavaRefBase", &["rust::owned_by_peer"]),
    ("jni_zero::internal::JavaRefTypedBase", &["rust::owned_by_peer"]),
    ("jni_zero::ScopedJavaGlobalRef", &["rust::owned_by_peer", "rust::send", "rust::sync"]),
    ("jni_zero::ScopedJavaGlobalWeakRef", &["rust::owned_by_peer", "rust::weak"]),
];

static TYPE_CONTRACTS_INDEX: LazyLock<
    HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
> = LazyLock::new(|| index_static_table(TYPE_CONTRACTS));

fn type_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    lookup_static_table(&TYPE_CONTRACTS_INDEX, decl)
}

struct FuncContractRule {
    qname: &'static str,
    contracts: &'static [&'static str],
    guard: Option<fn(Cursor<'_>) -> bool>,
}

const FUNC_CONTRACTS: &[FuncContractRule] = &[
    FuncContractRule {
        qname: "base::ImportantFileWriter::BackgroundDataSerializer::GetSerializedDataProducerForBackgroundSequence",
        contracts: &["rust::returns(Send + 'static)"],
        guard: None,
    },
    FuncContractRule { qname: "base::BindOnce", contracts: &["rust::rc_clone"], guard: None },
    FuncContractRule { qname: "base::BindRepeating", contracts: &["rust::rc_clone"], guard: None },
    FuncContractRule { qname: "base::WrapRefCounted", contracts: &["rust::rc_clone"], guard: None },
    FuncContractRule { qname: "base::WrapUnique", contracts: &["rust::box_from_raw"], guard: None },
    FuncContractRule {
        qname: "base::BindPostTask",
        contracts: &["rust::returns_send_callback"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::BindPostTaskToCurrentDefault",
        contracts: &["rust::returns_send_callback"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SequencedTaskRunner::GetCurrentDefault",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SingleThreadTaskRunner::GetCurrentDefault",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::Remote::get",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::Remote::operator->",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::Remote::operator*",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::AssociatedRemote::get",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::AssociatedRemote::operator->",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::AssociatedRemote::operator*",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "mojo::RemoteSetImpl::Get",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "blink::HeapMojoRemote::get",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "blink::HeapMojoRemote::operator->",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "blink::HeapMojoAssociatedRemote::get",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "blink::HeapMojoAssociatedRemote::operator->",
        contracts: &["rust::current_sequence"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SequenceBound::SequenceBound",
        contracts: &["rust::posts_only"],
        guard: Some(is_sequence_bound_posting_ctor),
    },
    FuncContractRule {
        qname: "base::SequenceBound::emplace",
        contracts: &["rust::posts_only"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SequenceBound::AsyncCallBuilderImpl::Then",
        contracts: &["rust::posts_only"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SequenceBound::AsyncCallBuilderImpl::WithArgs",
        contracts: &["rust::posts_only"],
        guard: None,
    },
    FuncContractRule {
        qname: "base::SequenceBound::AsyncCallWithBoundArgsBuilder::Then",
        contracts: &["rust::posts_only"],
        guard: None,
    },
];

static FUNC_CONTRACTS_INDEX: LazyLock<HashMap<&'static str, Vec<&'static FuncContractRule>>> =
    LazyLock::new(|| {
        let mut map: HashMap<&'static str, Vec<&'static FuncContractRule>> = HashMap::new();
        for rule in FUNC_CONTRACTS {
            map.entry(trailing_ident(rule.qname)).or_default().push(rule);
        }
        map
    });

fn func_contract_rule(decl: Cursor<'_>) -> Option<(&'static str, &'static [&'static str])> {
    let sp = decl.spelling();
    let rules = FUNC_CONTRACTS_INDEX.get(sp.as_str())?;
    let qn = crate::analyzer::canonical_qualified_name(decl);
    for rule in rules {
        if rule.qname == qn && rule.guard.is_none_or(|g| g(decl)) {
            return Some((rule.qname, rule.contracts));
        }
    }
    None
}

fn func_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    func_contract_rule(decl).map_or(&[], |(_, contracts)| contracts)
}

#[derive(Clone, Copy)]
enum ParamCond {
    Any,
    Idx(usize),
    IdxGe(usize),
    IdxLe(usize),
    ArgcIdx(usize, usize),
    FromEnd(usize),
    Custom(fn(Cursor<'_>, Cursor<'_>, usize, usize) -> bool),
}

impl ParamCond {
    fn matches(self, param: Cursor<'_>, parent: Cursor<'_>, idx: usize, argc: usize) -> bool {
        match self {
            ParamCond::Any => true,
            ParamCond::Idx(i) => idx == i,
            ParamCond::IdxGe(i) => idx >= i,
            ParamCond::IdxLe(i) => idx <= i,
            ParamCond::ArgcIdx(a, i) => argc == a && idx == i,
            ParamCond::FromEnd(k) => idx + k == argc,
            ParamCond::Custom(f) => f(param, parent, idx, argc),
        }
    }
}

struct ParamContractRule {
    qname: &'static str,
    cond: ParamCond,
    contracts: &'static [&'static str],
}

const fn param_rule(
    qname: &'static str,
    cond: ParamCond,
    contracts: &'static [&'static str],
) -> ParamContractRule {
    ParamContractRule { qname, cond, contracts }
}

const PARAM_CONTRACTS: &[ParamContractRule] = &[
    param_rule("base::android::ToJavaByteArray", ParamCond::ArgcIdx(2, 1), &["rust::noescape"]),
    param_rule(
        "base::android::ToJavaBooleanArray",
        ParamCond::Custom(|param, _, idx, argc| {
            argc == 2 && idx == 1 && param.ty().canonical().kind() != TK::LVALUEREFERENCE
        }),
        &["rust::noescape"],
    ),
    param_rule("base::android::ToJavaIntArray", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::ToJavaLongArray", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::ToJavaFloatArray", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::ToJavaDoubleArray", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::ToJavaArrayOfObjects", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule(
        "base::android::ToTypedJavaArrayOfObjects",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule("base::android::ToJavaArrayOfByteArray", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::ToJavaArrayOfStrings", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule(
        "base::android::ToJavaArrayOfStringArray",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::AppendJavaStringArrayToStringVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::AppendJavaByteArrayToByteVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaByteArrayToByteVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule("base::android::JavaByteArrayToByteSpan", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule("base::android::JavaByteArrayToString", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule(
        "base::android::JavaBooleanArrayToBoolVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule("base::android::JavaIntArrayToIntVector", ParamCond::IdxGe(1), &["rust::noescape"]),
    param_rule(
        "base::android::JavaLongArrayToLongVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaFloatArrayToFloatVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaDoubleArrayToDoubleVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaArrayOfByteArrayToStringVector",
        ParamCond::IdxGe(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaArrayOfByteArrayToBytesVector",
        ParamCond::Idx(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::JavaArrayOfIntArrayToIntVector",
        ParamCond::Idx(1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::ConvertJavaStringToUTF8",
        ParamCond::Custom(|_, _, idx, argc| (argc == 1 && idx == 0) || (argc >= 2 && idx >= 1)),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::ConvertJavaStringToUTF16",
        ParamCond::Custom(|_, _, idx, argc| (argc == 1 && idx == 0) || (argc >= 2 && idx >= 1)),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::ConvertUTF8ToJavaString",
        ParamCond::ArgcIdx(2, 1),
        &["rust::noescape"],
    ),
    param_rule(
        "base::android::ConvertUTF16ToJavaString",
        ParamCond::ArgcIdx(2, 1),
        &["rust::noescape"],
    ),
    param_rule("base::StrCat", ParamCond::Idx(0), &["rust::noescape"]),
    param_rule("base::StrAppend", ParamCond::IdxLe(1), &["rust::noescape"]),
    param_rule(
        "base::DictValue::Set",
        ParamCond::Custom(|_, parent, idx, _| idx == 0 && !parent.is_deleted_method()),
        &["rust::noescape"],
    ),
    param_rule("Profile::FromBrowserContext", ParamCond::Idx(0), &["rust::noescape"]),
    param_rule(
        "content::WebContentsUserData::FromWebContents",
        ParamCond::Idx(0),
        &["rust::noescape"],
    ),
    param_rule(
        "ukm::UkmEntryBuilder::UkmEntryBuilder",
        ParamCond::ArgcIdx(2, 1),
        &["rust::noescape"],
    ),
    param_rule("ukm::UkmEntryBuilder::SetMetric", ParamCond::ArgcIdx(2, 0), &["rust::noescape"]),
    param_rule(
        "base::DefaultDelayedTaskHandleDelegate::RunTask",
        ParamCond::Idx(0),
        &["rust::requires()"],
    ),
    param_rule("base::internal::ReplyAdapter", ParamCond::Idx(0), &["rust::requires()"]),
    param_rule(
        "base::internal::CallbackListBase::Add",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::internal::CallbackListBase::AddUnsafe",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::internal::CallbackListBase::set_removal_callback",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::MessagePumpAndroid::QuitWhenIdle",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::internal::AssociatedReceiverBase::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::internal::AssociatedReceiverBase::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::AssociatedRemote::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::AssociatedRemote::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::Receiver::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::Receiver::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::ReceiverSetBase::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::ReceiverSetBase::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::Remote::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::Remote::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::RemoteSetImpl::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "mojo::RemoteSetImpl::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoAssociatedReceiver::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoAssociatedRemote::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoAssociatedRemote::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoReceiver::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoReceiver::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoRemote::set_disconnect_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule(
        "blink::HeapMojoRemote::set_disconnect_with_reason_handler",
        ParamCond::Idx(0),
        &["rust::requires('static)"],
    ),
    param_rule("PrefChangeRegistrar::Add", ParamCond::Idx(1), &["rust::requires('static)"]),
    param_rule(
        "base::OneShotTimer::Start",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::RepeatingTimer::RepeatingTimer",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::RepeatingTimer::Start",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::RetainingOneShotTimer::RetainingOneShotTimer",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::RetainingOneShotTimer::Start",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::DeadlineTimer::Start",
        ParamCond::Custom(|param, _, idx, _| idx == 2 && is_base_callback_type(param.ty())),
        &["rust::requires('static)"],
    ),
    param_rule(
        "base::TaskRunner::PostTask",
        ParamCond::Idx(1),
        &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"],
    ),
    param_rule(
        "base::TaskRunner::PostDelayedTask",
        ParamCond::Idx(1),
        &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"],
    ),
    param_rule(
        "base::SequencedTaskRunner::PostNonNestableTask",
        ParamCond::Idx(1),
        &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"],
    ),
    param_rule(
        "base::SequencedTaskRunner::PostNonNestableDelayedTask",
        ParamCond::Idx(1),
        &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"],
    ),
    param_rule("base::TaskRunner::PostTaskAndReply", ParamCond::Idx(2), &["rust::reply_on_origin"]),
    param_rule(
        "base::TaskRunner::PostTaskAndReplyWithResult",
        ParamCond::Idx(1),
        &["rust::result_to_origin"],
    ),
    param_rule(
        "base::TaskRunner::PostTaskAndReplyWithResult",
        ParamCond::Idx(2),
        &["rust::reply_on_origin"],
    ),
    param_rule(
        "base::ThreadPool::PostTask",
        ParamCond::Custom(|param, _, _, _| is_base_callback_type(param.ty())),
        &["rust::requires(Send + 'static)"],
    ),
    param_rule(
        "base::ThreadPool::PostTaskAndReply",
        ParamCond::FromEnd(1),
        &["rust::reply_on_origin"],
    ),
    param_rule(
        "base::ThreadPool::PostTaskAndReplyWithResult",
        ParamCond::FromEnd(2),
        &["rust::result_to_origin"],
    ),
    param_rule(
        "base::ThreadPool::PostTaskAndReplyWithResult",
        ParamCond::FromEnd(1),
        &["rust::reply_on_origin"],
    ),
    param_rule(
        "base::SequenceBound::SequenceBound",
        ParamCond::Custom(|_, parent, idx, _| idx >= 1 && is_sequence_bound_posting_ctor(parent)),
        &["rust::args_to_target"],
    ),
    param_rule("base::SequenceBound::emplace", ParamCond::IdxGe(1), &["rust::args_to_target"]),
    param_rule(
        "base::SequenceBound::AsyncCall",
        ParamCond::Custom(|param, _, idx, _| {
            idx == 0 && param.ty().canonical().kind() == TK::MEMBERPOINTER
        }),
        &["rust::result_to_origin"],
    ),
    param_rule(
        "base::SequenceBound::AsyncCallBuilderImpl::WithArgs",
        ParamCond::Any,
        &["rust::args_to_target"],
    ),
    param_rule(
        "base::SequenceBound::AsyncCallBuilderImpl::Then",
        ParamCond::Idx(0),
        &["rust::reply_on_origin"],
    ),
    param_rule(
        "base::SequenceBound::AsyncCallWithBoundArgsBuilder::Then",
        ParamCond::Idx(0),
        &["rust::reply_on_origin"],
    ),
];

static PARAM_CONTRACTS_INDEX: LazyLock<HashMap<&'static str, Vec<&'static ParamContractRule>>> =
    LazyLock::new(|| {
        let mut map: HashMap<&'static str, Vec<&'static ParamContractRule>> = HashMap::new();
        for rule in PARAM_CONTRACTS {
            map.entry(trailing_ident(rule.qname)).or_default().push(rule);
        }
        map
    });

fn param_contract_rule(param: Cursor<'_>) -> Option<(Option<&'static str>, &'static [&'static str])> {
    let parent = param.semantic_parent()?;
    if !matches!(
        parent.kind(),
        K::FUNCTION_DECL | K::CXX_METHOD | K::CONSTRUCTOR | K::FUNCTION_TEMPLATE
    ) {
        return None;
    }
    let fn_sp = parent.spelling();
    let known_rules = PARAM_CONTRACTS_INDEX.get(fn_sp.as_str());
    let maybe_mojo_proxy = param.spelling() == "callback";
    if known_rules.is_none() && !maybe_mojo_proxy {
        return None;
    }
    let (idx, argc) = param_position(param, parent)?;
    if maybe_mojo_proxy && is_mojo_proxy_response_callback(param, parent, idx, argc) {
        return Some((
            None,
            &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"],
        ));
    }
    let rules = known_rules?;
    let qn = crate::analyzer::canonical_qualified_name(parent);
    for rule in rules {
        if rule.qname == qn && rule.cond.matches(param, parent, idx, argc) {
            return Some((Some(rule.qname), rule.contracts));
        }
    }
    None
}

fn param_contracts(param: Cursor<'_>) -> &'static [&'static str] {
    param_contract_rule(param).map_or(&[], |(_, contracts)| contracts)
}

/// Out-of-line contract annotations for core Chromium libraries (`//base`,
/// `//mojo`, `//third_party/jni_zero`, `//third_party/blink`, `//content`,
/// `//components`, `//url`, `//gpu`, `//services/metrics`, `//chrome`).
/// Returns only annotations that belong directly on `decl` (not inherited
/// from base classes), matching inline `[[clang::annotate(...)]]` semantics.
pub fn builtin_decl_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    if !crate::config::chrome_contracts_enabled() {
        return &[];
    }
    match decl.kind() {
        K::ENUM_CONSTANT_DECL => lookup_static_table(&ENUM_CONTRACTS_INDEX, decl),
        K::CLASS_DECL
        | K::STRUCT_DECL
        | K::CLASS_TEMPLATE
        | K::CLASS_TEMPLATE_PARTIAL_SPECIALIZATION => type_contracts(decl),
        K::FUNCTION_DECL | K::CXX_METHOD | K::CONSTRUCTOR | K::FUNCTION_TEMPLATE => {
            func_contracts(decl)
        }
        K::PARM_DECL => param_contracts(decl),
        _ => &[],
    }
}

/// Out-of-line `EXCLUSIVE_LOCKS_REQUIRED` lock names for core Chromium methods.
pub fn builtin_locks_required(method: Cursor<'_>) -> &'static [&'static str] {
    if !crate::config::chrome_contracts_enabled() {
        return &[];
    }
    lookup_static_table(&LOCKS_REQUIRED_INDEX, method)
}

/// Summary of which static Chromium contract rules matched declarations in a
/// parsed translation unit (including all included headers).
pub struct ContractAuditReport {
    pub total_rules: usize,
    pub matched_rules: BTreeSet<String>,
    pub unmatched_rules: BTreeSet<String>,
}

fn all_static_rule_keys() -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    for &(q, _) in ENUM_CONTRACTS {
        all.insert(format!("enum:{q}"));
    }
    for &(q, _) in TYPE_CONTRACTS {
        all.insert(format!("type:{q}"));
    }
    for rule in FUNC_CONTRACTS {
        all.insert(format!("func:{}", rule.qname));
    }
    for rule in PARAM_CONTRACTS {
        all.insert(format!("param:{}", rule.qname));
    }
    for &(q, _) in LOCKS_REQUIRED {
        all.insert(format!("lock:{q}"));
    }
    for key in crate::abseil::all_static_rule_keys() {
        all.insert(key);
    }
    all
}

/// Walks every declaration in `tu` (including headers) and reports which
/// built-in Chromium contract rules matched at least one declaration.
pub fn audit_tu_contracts(tu: &TranslationUnit<'_>) -> ContractAuditReport {
    let all = all_static_rule_keys();
    let mut matched = BTreeSet::new();
    fn visit(cur: Cursor<'_>, matched: &mut BTreeSet<String>) {
        match cur.kind() {
            K::ENUM_CONSTANT_DECL => {
                if let Some((q, _)) = lookup_static_rule(&ENUM_CONTRACTS_INDEX, cur) {
                    matched.insert(format!("enum:{q}"));
                }
            }
            K::CLASS_DECL
            | K::STRUCT_DECL
            | K::CLASS_TEMPLATE
            | K::CLASS_TEMPLATE_PARTIAL_SPECIALIZATION => {
                if let Some((q, _)) = lookup_static_rule(&TYPE_CONTRACTS_INDEX, cur) {
                    matched.insert(format!("type:{q}"));
                }
                if let Some(key) = crate::abseil::match_audit_rule(cur) {
                    matched.insert(key);
                }
            }
            K::FUNCTION_DECL | K::CXX_METHOD | K::CONSTRUCTOR | K::FUNCTION_TEMPLATE => {
                if let Some((q, _)) = func_contract_rule(cur) {
                    matched.insert(format!("func:{q}"));
                }
                if let Some((q, _)) = lookup_static_rule(&LOCKS_REQUIRED_INDEX, cur) {
                    matched.insert(format!("lock:{q}"));
                }
            }
            K::PARM_DECL => {
                if let Some((Some(q), _)) = param_contract_rule(cur) {
                    matched.insert(format!("param:{q}"));
                }
            }
            _ => {}
        }
        for ch in cur.children() {
            visit(ch, matched);
        }
    }
    visit(tu.cursor(), &mut matched);
    let unmatched = all.difference(&matched).cloned().collect();
    ContractAuditReport {
        total_rules: all.len(),
        matched_rules: matched,
        unmatched_rules: unmatched,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    fn assert_unique_static_table(
        entries: &'static [(&'static str, &'static [&'static str])],
        index: &HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
    ) {
        let mut seen = HashSet::new();
        for &(qname, contracts) in entries {
            assert!(seen.insert(qname), "duplicate key {qname}");
            assert!(!contracts.is_empty(), "empty contracts for {qname}");
            let sp = trailing_ident(qname);
            assert!(!sp.is_empty(), "empty trailing ident for {qname}");
            let bucket = index.get(sp).expect("missing spelling bucket");
            assert!(bucket.iter().any(|(q, _)| *q == qname));
        }
    }

    #[test]
    fn static_contract_tables_are_consistent_and_indexed() {
        assert_unique_static_table(TYPE_CONTRACTS, &TYPE_CONTRACTS_INDEX);
        assert_unique_static_table(ENUM_CONTRACTS, &ENUM_CONTRACTS_INDEX);
        assert_unique_static_table(LOCKS_REQUIRED, &LOCKS_REQUIRED_INDEX);

        let mut seen_funcs = HashSet::new();
        for rule in FUNC_CONTRACTS {
            assert!(seen_funcs.insert(rule.qname), "duplicate func rule {}", rule.qname);
            assert!(!rule.contracts.is_empty());
            let bucket = FUNC_CONTRACTS_INDEX
                .get(trailing_ident(rule.qname))
                .expect("missing func spelling bucket");
            assert!(bucket.iter().any(|r| r.qname == rule.qname));
        }

        for rule in PARAM_CONTRACTS {
            assert!(!rule.contracts.is_empty());
            let bucket = PARAM_CONTRACTS_INDEX
                .get(trailing_ident(rule.qname))
                .expect("missing param spelling bucket");
            assert!(bucket.iter().any(|r| r.qname == rule.qname));
        }
    }
}
