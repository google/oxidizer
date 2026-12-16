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
