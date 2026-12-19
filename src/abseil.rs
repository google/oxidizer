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

//! Out-of-line contract annotations for Abseil C++ (`absl::*`) types.
//!
//! Active under both `--profile=cpp` and `--profile=chromium` unless
//! `--no-default-contracts` is set; inactive under C and Linux kernel profiles.

use std::collections::HashMap;
use std::sync::LazyLock;

use clang_sys::{Cursor, CursorKind as K};

fn is_top_level_absl(namespaces: &[String]) -> bool {
    namespaces.len() == 1 && namespaces[0] == "absl"
}

pub fn is_sync_primitive(namespaces: &[String], name: &str) -> bool {
    crate::config::cpp_default_contracts_enabled()
        && is_top_level_absl(namespaces)
        && matches!(name, "once_flag" | "Mutex" | "CondVar")
}

pub fn is_lock_guard(namespaces: &[String], name: &str) -> bool {
    crate::config::cpp_default_contracts_enabled()
        && is_top_level_absl(namespaces)
        && matches!(
            name,
            "MutexLock"
                | "ReaderMutexLock"
                | "WriterMutexLock"
                | "ReleasableMutexLock"
                | "MutexLockMaybe"
        )
}

pub fn is_trusted_library_decl(decl: Cursor<'_>) -> bool {
    if !crate::config::cpp_default_contracts_enabled() {
        return false;
    }
    let ns = crate::analyzer::qualified_namespaces(decl);
    if ns.last().map(String::as_str) != Some("absl") {
        return false;
    }
    let Some(file) = decl.location().file else {
        return false;
    };
    let norm = file.replace('\\', "/");
    (norm.contains("/absl/") || norm.starts_with("absl/"))
        && (norm.ends_with(".h") || norm.ends_with(".inc"))
}

pub fn is_inert_iterator_base(decl: Cursor<'_>) -> bool {
    is_trusted_library_decl(decl)
        && crate::analyzer::canonical_qualified_name(decl)
            == "absl::container_internal::HashSetIteratorBase"
}

fn trailing_ident(qname: &'static str) -> &'static str {
    qname.rsplit("::").next().unwrap_or(qname)
}

/// Out-of-line contracts for upstream Abseil types.
///
/// `absl::ReaderMutexLock` (shared lock), `absl::ReleasableMutexLock`
/// (supports early `.Release()`), and `absl::MutexLockMaybe` (accepts null)
/// are excluded from `rust::lock_guard` (which authorizes exclusive writes to
/// `GUARDED_BY` members for the full lexical scope of the guard), and instead
/// carry `rust::guard` so they are modeled as non-owning RAII borrows of their
/// mutex.
const TYPE_CONTRACTS: &[(&str, &[&str])] = &[
    ("absl::Mutex", &["rust::send", "rust::sync", "rust::lock"]),
    ("absl::MutexLock", &["rust::lock_guard"]),
    ("absl::WriterMutexLock", &["rust::lock_guard"]),
    ("absl::ReaderMutexLock", &["rust::guard"]),
    ("absl::ReleasableMutexLock", &["rust::guard"]),
    ("absl::MutexLockMaybe", &["rust::guard"]),
    ("absl::Cleanup", &["rust::guard"]),
    ("absl::Notification", &["rust::send", "rust::sync"]),
    ("absl::Duration", &["rust::send", "rust::sync"]),
    ("absl::Time", &["rust::send", "rust::sync"]),
    ("absl::Status", &["rust::send", "rust::sync", "rust::inert_copy"]),
    ("absl::StatusOr", &["rust::owns_args", "rust::container"]),
    ("absl::InlinedVector", &["rust::owns_args", "rust::container"]),
    ("absl::FixedArray", &["rust::owns_args", "rust::container"]),
    ("absl::flat_hash_map", &["rust::owns_args", "rust::container"]),
    ("absl::flat_hash_set", &["rust::owns_args", "rust::container"]),
    ("absl::node_hash_map", &["rust::owns_args", "rust::container"]),
    ("absl::node_hash_set", &["rust::owns_args", "rust::container"]),
    ("absl::btree_map", &["rust::owns_args", "rust::container"]),
    ("absl::btree_set", &["rust::owns_args", "rust::container"]),
    ("absl::btree_multimap", &["rust::owns_args", "rust::container"]),
    ("absl::btree_multiset", &["rust::owns_args", "rust::container"]),
    ("absl::Span", &["gsl::Pointer"]),
    ("absl::FunctionRef", &["gsl::Pointer", "rust::fn_mut"]),
    ("absl::AnyInvocable", &["rust::fn_mut"]),
];

static TYPE_CONTRACTS_INDEX: LazyLock<
    HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>>,
> = LazyLock::new(|| {
    let mut map: HashMap<&'static str, Vec<(&'static str, &'static [&'static str])>> =
        HashMap::new();
    for &(qname, contracts) in TYPE_CONTRACTS {
        map.entry(trailing_ident(qname)).or_default().push((qname, contracts));
    }
    map
});

fn lookup_type_rule(decl: Cursor<'_>) -> Option<(&'static str, &'static [&'static str])> {
    let sp = decl.spelling();
    let entries = TYPE_CONTRACTS_INDEX.get(sp.as_str())?;
    let qn = crate::analyzer::canonical_qualified_name(decl);
    entries.iter().find(|(q, _)| *q == qn).copied()
}

pub fn builtin_decl_contracts(decl: Cursor<'_>) -> &'static [&'static str] {
    if !crate::config::cpp_default_contracts_enabled() {
        return &[];
    }
    if !(decl.is_in_system_header() || is_trusted_library_decl(decl)) {
        return &[];
    }
    match decl.kind() {
        K::CLASS_DECL
        | K::STRUCT_DECL
        | K::CLASS_TEMPLATE
        | K::CLASS_TEMPLATE_PARTIAL_SPECIALIZATION => {
            lookup_type_rule(decl).map_or(&[], |(_, contracts)| contracts)
        }
        _ => &[],
    }
}

pub fn all_static_rule_keys() -> Vec<String> {
    TYPE_CONTRACTS.iter().map(|&(q, _)| format!("type:{q}")).collect()
}

pub fn match_audit_rule(cur: Cursor<'_>) -> Option<String> {
    if !(cur.is_in_system_header() || is_trusted_library_decl(cur)) {
        return None;
    }
    if !matches!(
        cur.kind(),
        K::CLASS_DECL
            | K::STRUCT_DECL
            | K::CLASS_TEMPLATE
            | K::CLASS_TEMPLATE_PARTIAL_SPECIALIZATION
    ) {
        return None;
    }
    lookup_type_rule(cur).map(|(q, _)| format!("type:{q}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn abseil_contract_table_is_consistent_and_indexed() {
        let mut seen = HashSet::new();
        for &(qname, contracts) in TYPE_CONTRACTS {
            assert!(qname.starts_with("absl::"), "expected absl:: prefix for {qname}");
            assert!(seen.insert(qname), "duplicate key {qname}");
            assert!(!contracts.is_empty(), "empty contracts for {qname}");
            let sp = trailing_ident(qname);
            assert!(!sp.is_empty(), "empty trailing ident for {qname}");
            let bucket = TYPE_CONTRACTS_INDEX.get(sp).expect("missing spelling bucket");
            assert!(bucket.iter().any(|(q, _)| *q == qname));
        }
        for name in [
            "absl::ReaderMutexLock",
            "absl::ReleasableMutexLock",
            "absl::MutexLockMaybe",
        ] {
            let contracts = TYPE_CONTRACTS
                .iter()
                .find(|&&(q, _)| q == name)
                .map(|&(_, c)| c)
                .expect("expected guard entry");
            assert!(
                !contracts.contains(&"rust::lock_guard"),
                "{name} must not be marked rust::lock_guard"
            );
            assert!(
                contracts.contains(&"rust::guard"),
                "{name} must be marked rust::guard"
            );
        }
    }

    #[test]
    fn sync_and_guard_predicates_respect_profile_and_namespace() {
        use crate::config::{with_run_config, AnalysisProfile, RunConfig};

        let absl_ns = vec!["absl".to_string()];
        let nested_ns = vec!["internal".to_string(), "absl".to_string()];

        with_run_config(
            &RunConfig { profile: AnalysisProfile::Cpp, ..Default::default() },
            || {
                assert!(is_sync_primitive(&absl_ns, "Mutex"));
                assert!(!is_sync_primitive(&absl_ns, "Notification"));
                assert!(!is_sync_primitive(&nested_ns, "Mutex"));
                assert!(is_lock_guard(&absl_ns, "MutexLock"));
                assert!(is_lock_guard(&absl_ns, "ReaderMutexLock"));
                assert!(is_lock_guard(&absl_ns, "ReleasableMutexLock"));
                assert!(is_lock_guard(&absl_ns, "MutexLockMaybe"));
                assert!(!is_lock_guard(&nested_ns, "MutexLock"));
            },
        );
        with_run_config(
            &RunConfig {
                profile: AnalysisProfile::Cpp,
                no_default_contracts: true,
                ..Default::default()
            },
            || {
                assert!(!is_sync_primitive(&absl_ns, "Mutex"));
                assert!(!is_lock_guard(&absl_ns, "MutexLock"));
            },
        );
        with_run_config(
            &RunConfig { profile: AnalysisProfile::C, ..Default::default() },
            || {
                assert!(!is_sync_primitive(&absl_ns, "Mutex"));
                assert!(!is_lock_guard(&absl_ns, "MutexLock"));
            },
        );
    }
}
