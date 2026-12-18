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

//! Explicit analysis profile and runtime configuration (`RunConfig`).
//!
//! Replaces implicit global flags and hardcoded Chromium paths with structured
//! configuration threaded from the CLI through analysis and `rustc` checking.

use std::cell::Cell;
use std::path::{Path, PathBuf};

/// Target language and domain profile governing translation and verification
/// rules. Pure C++ (`Cpp`) loads standard library and Abseil contracts;
/// Chromium (`Chromium`) additionally enables Chromium/Blink/JNI rules and
/// out-of-line contracts. Standard C (`C`) stays fail-closed on globals and
/// external escapes; Linux kernel assumptions apply only under `LinuxKernel`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AnalysisProfile {
    Cpp,
    Chromium,
    C,
    LinuxKernel,
}

impl AnalysisProfile {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "cpp" | "c++" => Ok(Self::Cpp),
            "chromium" | "chrome" => Ok(Self::Chromium),
            "c" => Ok(Self::C),
            "linux-kernel" | "kernel" => Ok(Self::LinuxKernel),
            other => Err(format!(
                "Unknown --profile `{other}` (expected one of: cpp, chromium, c, linux-kernel)"
            )),
        }
    }

    pub fn infer(abs_path: &str, raw_flags: &[String]) -> Self {
        if has_kernel_define_flag(raw_flags) {
            return Self::LinuxKernel;
        }
        if abs_path.ends_with(".c") || has_c_language_flag(raw_flags) {
            return Self::C;
        }
        Self::Cpp
    }

    pub fn is_chromium(self) -> bool {
        matches!(self, Self::Chromium)
    }

    pub fn is_c_language(self) -> bool {
        matches!(self, Self::C | Self::LinuxKernel)
    }

    pub fn is_linux_kernel(self) -> bool {
        matches!(self, Self::LinuxKernel)
    }
}

pub fn has_kernel_define_flag(raw_flags: &[String]) -> bool {
    let mut i = 0;
    while i < raw_flags.len() {
        let a = raw_flags[i].as_str();
        if a == "-D__KERNEL__"
            || a.starts_with("-D__KERNEL__=")
            || a == "-D__ANDROID_COMMON_KERNEL__"
            || a.starts_with("-D__ANDROID_COMMON_KERNEL__=")
        {
            return true;
        }
        if a == "-D"
            && raw_flags.get(i + 1).is_some_and(|v| {
                v == "__KERNEL__"
                    || v.starts_with("__KERNEL__=")
                    || v == "__ANDROID_COMMON_KERNEL__"
                    || v.starts_with("__ANDROID_COMMON_KERNEL__=")
            })
        {
            return true;
        }
        i += 1;
    }
    false
}

pub fn has_c_language_flag(raw_flags: &[String]) -> bool {
    let mut i = 0;
    while i < raw_flags.len() {
        let a = raw_flags[i].as_str();
        if a == "-x" && raw_flags.get(i + 1).is_some_and(|v| v == "c") {
            return true;
        }
        if let Some(std_val) = a.strip_prefix("-std=") {
            if matches!(
                std_val,
                "c89" | "c90" | "c99" | "c11" | "c17" | "c18" | "c23" | "c2x"
                    | "gnu89" | "gnu90" | "gnu99" | "gnu11" | "gnu17" | "gnu18" | "gnu23"
                    | "gnu2x" | "iso9899:1990" | "iso9899:1999" | "iso9899:2011"
                    | "iso9899:2017" | "iso9899:2018"
            ) {
                return true;
            }
        }
        i += 1;
    }
    false
}

#[derive(Clone, Debug)]
pub struct RunConfig {
    pub profile: AnalysisProfile,
    pub rustc_bin: Option<PathBuf>,
    pub work_dir: Option<PathBuf>,
    pub contract_headers: Vec<PathBuf>,
    pub no_default_contracts: bool,
}

impl Default for RunConfig {
    fn default() -> Self {
        Self {
            profile: AnalysisProfile::Cpp,
            rustc_bin: None,
            work_dir: None,
            contract_headers: Vec::new(),
            no_default_contracts: false,
        }
    }
}

impl RunConfig {
    pub fn resolve_rustc_bin(&self) -> PathBuf {
        if let Some(ref explicit) = self.rustc_bin {
            return explicit.clone();
        }
        for cand in [
            "../../third_party/rust-toolchain/bin/rustc",
            "third_party/rust-toolchain/bin/rustc",
        ] {
            let p = Path::new(cand);
            if p.exists() {
                return p.to_path_buf();
            }
        }
        if let Ok(exe) = std::env::current_exe() {
            for anc in exe.ancestors() {
                let cand = anc.join("third_party/rust-toolchain/bin/rustc");
                if cand.exists() {
                    return cand;
                }
            }
        }
        PathBuf::from("rustc")
    }

    pub fn resolve_contract_headers(&self) -> Vec<PathBuf> {
        let mut out = self.contract_headers.clone();
        if self.no_default_contracts {
            return out;
        }
        let header_names: &[&str] = match self.profile {
            AnalysisProfile::Cpp | AnalysisProfile::Chromium => &["oxid_std_contracts.h"],
            AnalysisProfile::LinuxKernel => &["oxid_kernel_contracts.h"],
            AnalysisProfile::C => &[],
        };
        for name in header_names {
            if let Some(found) = find_bundled_header(name) {
                if !out.iter().any(|p| p == &found) {
                    out.push(found);
                }
            }
        }
        out
    }
}

fn find_bundled_header(file_name: &str) -> Option<PathBuf> {
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let cand = dir.join(file_name);
            if cand.exists() {
                return Some(cand);
            }
        }
    }
    let direct_candidates = [PathBuf::from(file_name)];
    for cand in direct_candidates {
        if cand.exists() {
            return Some(cand);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        for anc in exe.ancestors().skip(1).take(5) {
            let cand = anc.join(file_name);
            if cand.exists() {
                return Some(cand);
            }
        }
    }
    let manifest_cand = Path::new(env!("CARGO_MANIFEST_DIR")).join(file_name);
    if manifest_cand.exists() {
        return Some(manifest_cand);
    }
    None
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct ActiveConfig {
    profile: AnalysisProfile,
    default_contracts: bool,
}

impl ActiveConfig {
    const DEFAULT: Self = Self {
        profile: AnalysisProfile::Cpp,
        default_contracts: true,
    };
}

thread_local! {
    static ACTIVE_CONFIG: Cell<ActiveConfig> = const { Cell::new(ActiveConfig::DEFAULT) };
}

pub fn active_profile() -> AnalysisProfile {
    ACTIVE_CONFIG.with(Cell::get).profile
}

pub fn chrome_rules_enabled() -> bool {
    active_profile().is_chromium()
}

pub fn cpp_default_contracts_enabled() -> bool {
    let cfg = ACTIVE_CONFIG.with(Cell::get);
    !cfg.profile.is_c_language() && cfg.default_contracts
}

pub fn chrome_contracts_enabled() -> bool {
    let cfg = ACTIVE_CONFIG.with(Cell::get);
    cfg.profile.is_chromium() && cfg.default_contracts
}

/// RAII scope guard that restores the previous thread-local `ActiveConfig`
/// when dropped, including across panic unwinds.
#[must_use]
pub struct ConfigScope {
    prev: ActiveConfig,
}

impl Drop for ConfigScope {
    fn drop(&mut self) {
        ACTIVE_CONFIG.with(|c| c.set(self.prev));
    }
}

pub fn enter_run_config(config: &RunConfig) -> ConfigScope {
    let next = ActiveConfig {
        profile: config.profile,
        default_contracts: !config.no_default_contracts,
    };
    let prev = ACTIVE_CONFIG.with(|c| c.replace(next));
    ConfigScope { prev }
}

pub fn with_run_config<R>(config: &RunConfig, f: impl FnOnce() -> R) -> R {
    let _scope = enter_run_config(config);
    f()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn infer_profile_distinguishes_plain_c_from_linux_kernel() {
        assert_eq!(AnalysisProfile::infer("/tmp/foo.cc", &[]), AnalysisProfile::Cpp);
        assert_eq!(AnalysisProfile::infer("/tmp/foo.c", &[]), AnalysisProfile::C);
        assert_eq!(
            AnalysisProfile::infer("/tmp/foo.c", &["-std=gnu11".to_string()]),
            AnalysisProfile::C
        );
        assert_eq!(
            AnalysisProfile::infer("/tmp/foo.c", &["-D__KERNEL__".to_string()]),
            AnalysisProfile::LinuxKernel
        );
        assert_eq!(
            AnalysisProfile::infer(
                "/tmp/foo.c",
                &["-D".to_string(), "__KERNEL__=1".to_string()]
            ),
            AnalysisProfile::LinuxKernel
        );
    }

    #[test]
    fn bundled_contract_headers_resolve_in_standalone_repo() {
        let cpp = RunConfig { profile: AnalysisProfile::Cpp, ..Default::default() };
        let hdrs = cpp.resolve_contract_headers();
        assert!(
            hdrs.iter().any(|p| p.ends_with("oxid_std_contracts.h") && p.exists()),
            "expected oxid_std_contracts.h in {hdrs:?}"
        );
        assert!(
            !hdrs.iter().any(|p| p.ends_with("oxid_chrome_contracts.h")),
            "pure cpp profile must not load oxid_chrome_contracts.h: {hdrs:?}"
        );

        let chrome = RunConfig { profile: AnalysisProfile::Chromium, ..Default::default() };
        let chdrs = chrome.resolve_contract_headers();
        assert!(chdrs.iter().any(|p| p.ends_with("oxid_std_contracts.h") && p.exists()));
        assert!(!chdrs.iter().any(|p| p.ends_with("oxid_chrome_contracts.h")));

        let kern = RunConfig { profile: AnalysisProfile::LinuxKernel, ..Default::default() };
        let khdrs = kern.resolve_contract_headers();
        assert!(
            khdrs.iter().any(|p| p.ends_with("oxid_kernel_contracts.h") && p.exists()),
            "expected oxid_kernel_contracts.h in {khdrs:?}"
        );

        let c_plain = RunConfig { profile: AnalysisProfile::C, ..Default::default() };
        assert!(c_plain.resolve_contract_headers().is_empty());
    }

    #[test]
    fn config_scope_restores_nested_and_on_unwind() {
        let orig_profile = active_profile();
        let orig_contracts = chrome_contracts_enabled();

        let outer = RunConfig {
            profile: AnalysisProfile::LinuxKernel,
            no_default_contracts: true,
            ..Default::default()
        };
        let inner = RunConfig {
            profile: AnalysisProfile::Chromium,
            no_default_contracts: false,
            ..Default::default()
        };
        with_run_config(&outer, || {
            assert_eq!(active_profile(), AnalysisProfile::LinuxKernel);
            assert!(!chrome_rules_enabled());
            assert!(!cpp_default_contracts_enabled());
            assert!(!chrome_contracts_enabled());
            let panicked = std::panic::catch_unwind(|| {
                let _guard = enter_run_config(&inner);
                assert_eq!(active_profile(), AnalysisProfile::Chromium);
                assert!(chrome_rules_enabled());
                assert!(cpp_default_contracts_enabled());
                assert!(chrome_contracts_enabled());
                panic!("simulated unwind");
            });
            assert!(panicked.is_err());
            assert_eq!(active_profile(), AnalysisProfile::LinuxKernel);
            assert!(!chrome_rules_enabled());
            assert!(!cpp_default_contracts_enabled());
            assert!(!chrome_contracts_enabled());
        });

        with_run_config(
            &RunConfig { profile: AnalysisProfile::Cpp, ..Default::default() },
            || {
                assert!(cpp_default_contracts_enabled());
                assert!(!chrome_contracts_enabled());
            },
        );
        with_run_config(
            &RunConfig {
                profile: AnalysisProfile::Cpp,
                no_default_contracts: true,
                ..Default::default()
            },
            || {
                assert!(!cpp_default_contracts_enabled());
            },
        );
        with_run_config(
            &RunConfig { profile: AnalysisProfile::C, ..Default::default() },
            || {
                assert!(!cpp_default_contracts_enabled());
            },
        );

        assert_eq!(active_profile(), orig_profile);
        assert_eq!(chrome_contracts_enabled(), orig_contracts);
    }

    #[test]
    fn parse_recognizes_chromium_profile() {
        assert_eq!(AnalysisProfile::parse("cpp"), Ok(AnalysisProfile::Cpp));
        assert_eq!(AnalysisProfile::parse("chromium"), Ok(AnalysisProfile::Chromium));
        assert_eq!(AnalysisProfile::parse("chrome"), Ok(AnalysisProfile::Chromium));
        assert_eq!(AnalysisProfile::parse("c"), Ok(AnalysisProfile::C));
        assert_eq!(AnalysisProfile::parse("linux-kernel"), Ok(AnalysisProfile::LinuxKernel));
        assert!(AnalysisProfile::parse("invalid").is_err());
    }
}
