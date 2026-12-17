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

//! Chromium, Blink, Oilpan, Abseil, and JNI contract rules separated from the
//! target-agnostic C/C++ analyzer and Rust shadow emitter.

use clang_sys::{Cursor, CursorKind as K, Type, TypeKind as TK};

pub fn is_callback_container(first_ns: Option<&str>, name: &str) -> bool {
    first_ns == Some("base") && name == "circular_deque"
}

pub fn is_sync_primitive(last_ns: Option<&str>, name: &str) -> bool {
    last_ns == Some("absl") && matches!(name, "once_flag" | "Mutex" | "CondVar")
}

pub fn is_lock_guard(last_ns: Option<&str>, name: &str) -> bool {
    last_ns == Some("absl")
        && matches!(name, "MutexLock" | "ReaderMutexLock" | "WriterMutexLock")
}

pub fn is_projection_accessor(qn: &str, method_name: &str) -> bool {
    qn.starts_with("base::")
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
    qname.rsplit("::").next().is_some_and(|n| n.starts_with("Java_"))
}

/// Perfetto TrackEvent / DataSource helpers expanded by `TRACE_EVENT*` /
/// `TRACE_STATE` macros. They invoke their callback argument synchronously on
/// the calling thread when tracing is enabled and never retain it.
pub fn is_sync_trace_callback_callee(qname: &str) -> bool {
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
    Some(crate::analyzer::qualified_name(decl))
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

fn type_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    let sp = decl.spelling();
    let maybe_match = matches!(
        sp.as_str(),
        "raw_ptr"
            | "raw_ref"
            | "FeatureMap"
            | "AtomicSequenceNumberT"
            | "CallbackListSubscription"
            | "FilePath"
            | "OnceCallback"
            | "RepeatingCallback"
            | "FunctionRef"
            | "LazyInstance"
            | "Location"
            | "RefCountedBase"
            | "RefCountedThreadSafeBase"
            | "RefCounted"
            | "RefCountedThreadSafe"
            | "RefCountedDeleteOnSequence"
            | "scoped_refptr"
            | "WeakPtr"
            | "WeakPtrFactoryBase"
            | "WeakPtrFactory"
            | "NoDestructor"
            | "ObserverList"
            | "ObserverListThreadSafe"
            | "ScopedMultiSourceObservation"
            | "ScopedObservation"
            | "SupportsUserData"
            | "Data"
            | "Lock"
            | "BasicAutoLock"
            | "BasicAutoUnlock"
            | "CancelableTaskTracker"
            | "SequencedTaskRunner"
            | "SingleThreadTaskRunner"
            | "TaskRunner"
            | "SequenceBound"
            | "TimeDelta"
            | "Time"
            | "TimeTicks"
            | "TimerBase"
            | "DelayTimer"
            | "WallClockTimer"
            | "KeyedService"
            | "RefcountedKeyedService"
            | "Encryptor"
            | "PrefService"
            | "DocumentServiceBase"
            | "RenderFrameHost"
            | "WebContentsObserver"
            | "RefCountedLock"
            | "AssociatedReceiverBase"
            | "AssociatedReceiver"
            | "AssociatedRemote"
            | "Receiver"
            | "ReceiverSetBase"
            | "Remote"
            | "RemoteSetImpl"
            | "SimpleWatcher"
            | "StringImpl"
            | "JavaRef"
            | "JavaRefBase"
            | "JavaRefTypedBase"
            | "ScopedJavaGlobalRef"
            | "ScopedJavaGlobalWeakRef"
            | "GURL"
    );
    if !maybe_match {
        return &[];
    }
    match crate::analyzer::qualified_name(decl).as_str() {
        "base::raw_ptr" | "base::raw_ref" => &["gsl::Pointer", "rust::raw_ptr"],
        "base::android::FeatureMap"
        | "base::Location"
        | "base::TaskRunner"
        | "base::SequencedTaskRunner"
        | "base::SingleThreadTaskRunner"
        | "base::TimeDelta"
        | "base::Time"
        | "base::TimeTicks"
        | "os_crypt_async::Encryptor"
        | "gpu::RefCountedLock" => &["rust::send", "rust::sync"],
        "base::FilePath" | "GURL" => &["rust::send", "rust::sync", "rust::inert_copy"],
        "base::Lock" => &["rust::send", "rust::sync", "rust::lock"],
        "base::internal::BasicAutoLock" => &["rust::lock_guard"],
        "base::internal::BasicAutoUnlock" => &["rust::lock_release"],
        "base::AtomicSequenceNumberT" => &["rust::atomic"],
        "base::OnceCallback" | "base::RepeatingCallback" => &["rust::fn_mut"],
        "base::FunctionRef" => &["gsl::Pointer", "rust::fn_mut"],
        "base::LazyInstance" | "base::NoDestructor" => &["rust::lazy_lock"],
        "base::subtle::RefCountedBase"
        | "base::RefCounted"
        | "base::RefCountedThreadSafe"
        | "base::RefCountedDeleteOnSequence"
        | "scoped_refptr" => &["rust::rc"],
        "base::subtle::RefCountedThreadSafeBase" => &["rust::rc", "rust::rc_atomic"],
        "base::WeakPtr" => &["rust::weak"],
        "base::internal::WeakPtrFactoryBase" | "base::WeakPtrFactory" => {
            &["rust::weak", "rust::drop_cancels"]
        }
        "base::ObserverList" | "base::ObserverListThreadSafe" => &["rust::snapshot_iter"],
        "base::CallbackListSubscription"
        | "base::ScopedMultiSourceObservation"
        | "base::ScopedObservation"
        | "base::CancelableTaskTracker"
        | "base::internal::TimerBase"
        | "base::DelayTimer"
        | "base::WallClockTimer"
        | "mojo::internal::AssociatedReceiverBase"
        | "mojo::AssociatedReceiver"
        | "mojo::AssociatedRemote"
        | "mojo::Receiver"
        | "mojo::ReceiverSetBase"
        | "mojo::Remote"
        | "mojo::RemoteSetImpl"
        | "mojo::SimpleWatcher" => &["rust::drop_cancels"],
        "base::SequenceBound" => &["rust::sequence_bound"],
        "base::SupportsUserData" | "PrefService" | "content::RenderFrameHost" => {
            &["rust::region(context)"]
        }
        "base::SupportsUserData::Data"
        | "content::internal::DocumentServiceBase"
        | "content::WebContentsObserver" => &["rust::scoped_to(context)"],
        "KeyedService" | "RefcountedKeyedService" => {
            &["rust::region(context)", "rust::scoped_to(context)"]
        }
        "blink::StringImpl" => &["rust::rc_atomic", "rust::send", "rust::sync"],
        "jni_zero::JavaRef"
        | "jni_zero::internal::JavaRefBase"
        | "jni_zero::internal::JavaRefTypedBase" => &["rust::owned_by_peer"],
        "jni_zero::ScopedJavaGlobalRef" => &["rust::owned_by_peer", "rust::send", "rust::sync"],
        "jni_zero::ScopedJavaGlobalWeakRef" => &["rust::owned_by_peer", "rust::weak"],
        _ => &[],
    }
}

fn func_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    let sp = decl.spelling();
    let maybe_match = matches!(
        sp.as_str(),
        "GetSerializedDataProducerForBackgroundSequence"
            | "BindOnce"
            | "BindRepeating"
            | "WrapUnique"
            | "WrapRefCounted"
            | "BindPostTask"
            | "BindPostTaskToCurrentDefault"
            | "GetCurrentDefault"
            | "SequenceBound"
            | "emplace"
            | "Then"
            | "WithArgs"
    );
    if !maybe_match {
        return &[];
    }
    match crate::analyzer::qualified_name(decl).as_str() {
        "base::ImportantFileWriter::BackgroundDataSerializer::GetSerializedDataProducerForBackgroundSequence" => {
            &["rust::returns(Send + 'static)"]
        }
        "base::BindOnce" | "base::BindRepeating" | "base::WrapRefCounted" => &["rust::rc_clone"],
        "base::WrapUnique" => &["rust::box_from_raw"],
        "base::BindPostTask" | "base::BindPostTaskToCurrentDefault" => {
            &["rust::returns_send_callback"]
        }
        "base::SequencedTaskRunner::GetCurrentDefault"
        | "base::SingleThreadTaskRunner::GetCurrentDefault" => &["rust::current_sequence"],
        "base::SequenceBound::SequenceBound"
            if !decl.is_defaulted_method()
                && !decl.is_copy_constructor()
                && !decl.is_move_constructor()
                && first_param_is_scoped_refptr(decl) =>
        {
            &["rust::posts_only"]
        }
        "base::SequenceBound::emplace"
        | "base::SequenceBound::AsyncCallBuilderImpl::Then"
        | "base::SequenceBound::AsyncCallBuilderImpl::WithArgs"
        | "base::SequenceBound::AsyncCallWithBoundArgsBuilder::Then" => &["rust::posts_only"],
        _ => &[],
    }
}

fn param_contracts(param: Cursor<'_>) -> &'static [&'static str] {
    let Some(parent) = param.semantic_parent() else {
        return &[];
    };
    if !matches!(
        parent.kind(),
        K::FUNCTION_DECL | K::CXX_METHOD | K::CONSTRUCTOR | K::FUNCTION_TEMPLATE
    ) {
        return &[];
    }
    let fn_sp = parent.spelling();
    let maybe_known_fn = matches!(
        fn_sp.as_str(),
        "ToJavaByteArray"
            | "ToJavaBooleanArray"
            | "ToJavaIntArray"
            | "ToJavaLongArray"
            | "ToJavaFloatArray"
            | "ToJavaDoubleArray"
            | "ToJavaArrayOfObjects"
            | "ToTypedJavaArrayOfObjects"
            | "ToJavaArrayOfByteArray"
            | "ToJavaArrayOfStrings"
            | "ToJavaArrayOfStringArray"
            | "AppendJavaStringArrayToStringVector"
            | "AppendJavaByteArrayToByteVector"
            | "JavaByteArrayToByteVector"
            | "JavaByteArrayToByteSpan"
            | "JavaByteArrayToString"
            | "JavaBooleanArrayToBoolVector"
            | "JavaIntArrayToIntVector"
            | "JavaLongArrayToLongVector"
            | "JavaFloatArrayToFloatVector"
            | "JavaDoubleArrayToDoubleVector"
            | "JavaArrayOfByteArrayToStringVector"
            | "JavaArrayOfByteArrayToBytesVector"
            | "JavaArrayOfIntArrayToIntVector"
            | "ConvertJavaStringToUTF8"
            | "ConvertJavaStringToUTF16"
            | "ConvertUTF8ToJavaString"
            | "ConvertUTF16ToJavaString"
            | "Add"
            | "AddUnsafe"
            | "set_removal_callback"
            | "QuitWhenIdle"
            | "StrCat"
            | "StrAppend"
            | "RunTask"
            | "ReplyAdapter"
            | "PostNonNestableTask"
            | "PostNonNestableDelayedTask"
            | "PostTask"
            | "PostDelayedTask"
            | "PostTaskAndReply"
            | "PostTaskAndReplyWithResult"
            | "SequenceBound"
            | "emplace"
            | "AsyncCall"
            | "WithArgs"
            | "Then"
            | "Start"
            | "RepeatingTimer"
            | "RetainingOneShotTimer"
            | "Set"
            | "FromBrowserContext"
            | "FromWebContents"
            | "set_disconnect_handler"
            | "set_disconnect_with_reason_handler"
            | "UkmEntryBuilder"
            | "SetMetric"
    );
    let maybe_mojo_proxy = param.spelling() == "callback";
    if !maybe_known_fn && !maybe_mojo_proxy {
        return &[];
    }
    let Some((idx, argc)) = param_position(param, parent) else {
        return &[];
    };
    if maybe_mojo_proxy && is_mojo_proxy_response_callback(param, parent, idx, argc) {
        return &["rust::requires('static)"];
    }
    if !maybe_known_fn {
        return &[];
    }
    match crate::analyzer::qualified_name(parent).as_str() {
        "base::android::ToJavaByteArray" if argc == 2 && idx == 1 => &["rust::noescape"],
        "base::android::ToJavaBooleanArray"
            if argc == 2 && idx == 1 && param.ty().canonical().kind() != TK::LVALUEREFERENCE =>
        {
            &["rust::noescape"]
        }
        "base::android::ToJavaIntArray"
        | "base::android::ToJavaLongArray"
        | "base::android::ToJavaFloatArray"
        | "base::android::ToJavaDoubleArray"
        | "base::android::ToJavaArrayOfObjects"
        | "base::android::ToTypedJavaArrayOfObjects"
        | "base::android::ToJavaArrayOfByteArray"
        | "base::android::ToJavaArrayOfStrings"
        | "base::android::ToJavaArrayOfStringArray"
        | "base::android::AppendJavaStringArrayToStringVector"
        | "base::android::AppendJavaByteArrayToByteVector"
        | "base::android::JavaByteArrayToByteVector"
        | "base::android::JavaByteArrayToByteSpan"
        | "base::android::JavaByteArrayToString"
        | "base::android::JavaBooleanArrayToBoolVector"
        | "base::android::JavaIntArrayToIntVector"
        | "base::android::JavaLongArrayToLongVector"
        | "base::android::JavaFloatArrayToFloatVector"
        | "base::android::JavaDoubleArrayToDoubleVector"
        | "base::android::JavaArrayOfByteArrayToStringVector"
            if idx >= 1 =>
        {
            &["rust::noescape"]
        }
        "base::android::JavaArrayOfByteArrayToBytesVector"
        | "base::android::JavaArrayOfIntArrayToIntVector"
            if idx == 1 =>
        {
            &["rust::noescape"]
        }
        "base::android::ConvertJavaStringToUTF8" | "base::android::ConvertJavaStringToUTF16"
            if (argc == 1 && idx == 0) || (argc >= 2 && idx >= 1) =>
        {
            &["rust::noescape"]
        }
        "base::android::ConvertUTF8ToJavaString" | "base::android::ConvertUTF16ToJavaString"
            if argc == 2 && idx == 1 =>
        {
            &["rust::noescape"]
        }
        "base::StrCat" if idx == 0 => &["rust::noescape"],
        "base::StrAppend" if idx <= 1 => &["rust::noescape"],
        "base::DictValue::Set" if idx == 0 && !parent.is_deleted_method() => &["rust::noescape"],
        "Profile::FromBrowserContext" if idx == 0 => &["rust::noescape"],
        "content::WebContentsUserData::FromWebContents" if idx == 0 => &["rust::noescape"],
        "ukm::UkmEntryBuilder::UkmEntryBuilder" if argc == 2 && idx == 1 => &["rust::noescape"],
        "ukm::UkmEntryBuilder::SetMetric" if argc == 2 && idx == 0 => &["rust::noescape"],
        "base::DefaultDelayedTaskHandleDelegate::RunTask"
        | "base::internal::ReplyAdapter"
            if idx == 0 =>
        {
            &["rust::requires()"]
        }
        "base::internal::CallbackListBase::Add"
        | "base::internal::CallbackListBase::AddUnsafe"
        | "base::internal::CallbackListBase::set_removal_callback"
        | "base::MessagePumpAndroid::QuitWhenIdle"
        | "mojo::internal::AssociatedReceiverBase::set_disconnect_handler"
        | "mojo::internal::AssociatedReceiverBase::set_disconnect_with_reason_handler"
        | "mojo::AssociatedRemote::set_disconnect_handler"
        | "mojo::AssociatedRemote::set_disconnect_with_reason_handler"
        | "mojo::Receiver::set_disconnect_handler"
        | "mojo::Receiver::set_disconnect_with_reason_handler"
        | "mojo::ReceiverSetBase::set_disconnect_handler"
        | "mojo::ReceiverSetBase::set_disconnect_with_reason_handler"
        | "mojo::Remote::set_disconnect_handler"
        | "mojo::Remote::set_disconnect_with_reason_handler"
        | "mojo::RemoteSetImpl::set_disconnect_handler"
        | "mojo::RemoteSetImpl::set_disconnect_with_reason_handler"
        | "blink::HeapMojoAssociatedReceiver::set_disconnect_handler"
        | "blink::HeapMojoAssociatedRemote::set_disconnect_handler"
        | "blink::HeapMojoAssociatedRemote::set_disconnect_with_reason_handler"
        | "blink::HeapMojoReceiver::set_disconnect_handler"
        | "blink::HeapMojoReceiver::set_disconnect_with_reason_handler"
        | "blink::HeapMojoRemote::set_disconnect_handler"
        | "blink::HeapMojoRemote::set_disconnect_with_reason_handler"
            if idx == 0 =>
        {
            &["rust::requires('static)"]
        }
        "PrefChangeRegistrar::Add" if idx == 1 => &["rust::requires('static)"],
        "base::OneShotTimer::Start"
        | "base::RepeatingTimer::RepeatingTimer"
        | "base::RepeatingTimer::Start"
        | "base::RetainingOneShotTimer::RetainingOneShotTimer"
        | "base::RetainingOneShotTimer::Start"
        | "base::DeadlineTimer::Start"
            if idx == 2 && is_base_callback_type(param.ty()) =>
        {
            &["rust::requires('static)"]
        }
        "base::TaskRunner::PostTask"
        | "base::TaskRunner::PostDelayedTask"
        | "base::SequencedTaskRunner::PostNonNestableTask"
        | "base::SequencedTaskRunner::PostNonNestableDelayedTask"
            if idx == 1 =>
        {
            &["rust::requires(Send + 'static)", "rust::runs_on_target_sequence"]
        }
        "base::TaskRunner::PostTaskAndReply" if idx == 2 => &["rust::reply_on_origin"],
        "base::TaskRunner::PostTaskAndReplyWithResult" if idx == 1 => &["rust::result_to_origin"],
        "base::TaskRunner::PostTaskAndReplyWithResult" if idx == 2 => &["rust::reply_on_origin"],
        "base::ThreadPool::PostTask" if is_base_callback_type(param.ty()) => {
            &["rust::requires(Send + 'static)"]
        }
        "base::ThreadPool::PostTaskAndReply" if idx + 1 == argc => &["rust::reply_on_origin"],
        "base::ThreadPool::PostTaskAndReplyWithResult" if idx + 2 == argc => {
            &["rust::result_to_origin"]
        }
        "base::ThreadPool::PostTaskAndReplyWithResult" if idx + 1 == argc => {
            &["rust::reply_on_origin"]
        }
        "base::SequenceBound::SequenceBound"
            if idx >= 1
                && !parent.is_defaulted_method()
                && !parent.is_copy_constructor()
                && !parent.is_move_constructor()
                && first_param_is_scoped_refptr(parent) =>
        {
            &["rust::args_to_target"]
        }
        "base::SequenceBound::emplace" if idx >= 1 => &["rust::args_to_target"],
        "base::SequenceBound::AsyncCall"
            if idx == 0 && param.ty().canonical().kind() == TK::MEMBERPOINTER =>
        {
            &["rust::result_to_origin"]
        }
        "base::SequenceBound::AsyncCallBuilderImpl::WithArgs" => &["rust::args_to_target"],
        "base::SequenceBound::AsyncCallBuilderImpl::Then"
        | "base::SequenceBound::AsyncCallWithBoundArgsBuilder::Then"
            if idx == 0 =>
        {
            &["rust::reply_on_origin"]
        }
        _ => &[],
    }
}

/// Out-of-line contract annotations for core Chromium libraries (`//base`,
/// `//mojo`, `//third_party/jni_zero`, `//third_party/blink`, `//content`,
/// `//components`, `//url`, `//gpu`, `//services/metrics`, `//chrome`).
/// Returns only annotations that belong directly on `decl` (not inherited
/// from base classes), matching inline `[[clang::annotate(...)]]` semantics.
pub fn builtin_decl_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    if !crate::config::default_contracts_enabled() {
        return &[];
    }
    match decl.kind() {
        K::ENUM_CONSTANT_DECL => {
            let sp = decl.spelling();
            if matches!(sp.as_str(), "kMayDangle" | "kNoOpImpl" | "kIsUnprotectedInRelease")
                && matches!(
                    crate::analyzer::qualified_name(decl).as_str(),
                    "partition_alloc::internal::RawPtrTraits::kMayDangle"
                        | "partition_alloc::internal::RawPtrTraits::kNoOpImpl"
                        | "partition_alloc::internal::RawPtrTraits::kIsUnprotectedInRelease"
                )
            {
                &["rust::unverified_trait"]
            } else {
                &[]
            }
        }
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
    if !crate::config::default_contracts_enabled() {
        return &[];
    }
    if !matches!(method.spelling().as_str(), "StartImpl" | "QueueDeferredTask") {
        return &[];
    }
    match crate::analyzer::qualified_name(method).as_str() {
        "base::DeferredSequencedTaskRunner::StartImpl"
        | "base::DeferredSequencedTaskRunner::QueueDeferredTask" => &["lock_"],
        _ => &[],
    }
}
