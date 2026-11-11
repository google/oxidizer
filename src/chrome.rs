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

use std::path::Path;

pub const CONTRACT_HEADERS: &[&str] = &[
    "../../tools/oxidizable/oxid_std_contracts.h",
    "tools/oxidizable/oxid_std_contracts.h",
];

pub fn inject_contract_header(out: &mut Vec<String>) {
    for cand in CONTRACT_HEADERS {
        if Path::new(cand).exists() {
            out.push("-include".to_string());
            out.push((*cand).to_string());
            break;
        }
    }
}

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
