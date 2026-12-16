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
/// rules. Standard C (`C`) stays fail-closed on globals and external escapes;
/// Linux kernel-specific assumptions apply only under `LinuxKernel`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AnalysisProfile {
    Cpp,
    C,
    LinuxKernel,
}

impl AnalysisProfile {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "cpp" | "c++" => Ok(Self::Cpp),
            "c" => Ok(Self::C),
            "linux-kernel" | "kernel" => Ok(Self::LinuxKernel),
            other => Err(format!(
                "Unknown --profile `{other}` (expected one of: cpp, c, linux-kernel)"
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
        let header_name = match self.profile {
            AnalysisProfile::Cpp => Some("oxid_std_contracts.h"),
            AnalysisProfile::LinuxKernel => Some("oxid_kernel_contracts.h"),
            AnalysisProfile::C => None,
        };
        if let Some(name) = header_name {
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
    let direct_candidates = [
        PathBuf::from(file_name),
        PathBuf::from(format!("../../tools/oxidizable/{file_name}")),
        PathBuf::from(format!("tools/oxidizable/{file_name}")),
    ];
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
            let chrome_cand = anc.join("tools/oxidizable").join(file_name);
            if chrome_cand.exists() {
                return Some(chrome_cand);
            }
        }
    }
    let manifest_cand = Path::new(env!("CARGO_MANIFEST_DIR")).join(file_name);
    if manifest_cand.exists() {
        return Some(manifest_cand);
    }
    None
}

thread_local! {
    static ACTIVE_PROFILE: Cell<AnalysisProfile> = const { Cell::new(AnalysisProfile::Cpp) };
    static ACTIVE_DEFAULT_CONTRACTS: Cell<bool> = const { Cell::new(true) };
}

pub fn active_profile() -> AnalysisProfile {
    ACTIVE_PROFILE.with(Cell::get)
}

pub fn default_contracts_enabled() -> bool {
    active_profile() == AnalysisProfile::Cpp && ACTIVE_DEFAULT_CONTRACTS.with(Cell::get)
}

struct ConfigGuard {
    profile: AnalysisProfile,
    default_contracts: bool,
}

impl Drop for ConfigGuard {
    fn drop(&mut self) {
        ACTIVE_PROFILE.with(|p| p.set(self.profile));
        ACTIVE_DEFAULT_CONTRACTS.with(|c| c.set(self.default_contracts));
    }
}

#[allow(dead_code)]
pub fn with_profile<R>(profile: AnalysisProfile, f: impl FnOnce() -> R) -> R {
    let prev_profile = ACTIVE_PROFILE.with(|p| p.replace(profile));
    let prev_contracts = ACTIVE_DEFAULT_CONTRACTS.with(Cell::get);
    let _guard = ConfigGuard { profile: prev_profile, default_contracts: prev_contracts };
    f()
}

pub fn with_run_config<R>(config: &RunConfig, f: impl FnOnce() -> R) -> R {
    let prev_profile = ACTIVE_PROFILE.with(|p| p.replace(config.profile));
    let prev_contracts =
        ACTIVE_DEFAULT_CONTRACTS.with(|c| c.replace(!config.no_default_contracts));
    let _guard = ConfigGuard { profile: prev_profile, default_contracts: prev_contracts };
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

        let kern = RunConfig { profile: AnalysisProfile::LinuxKernel, ..Default::default() };
        let khdrs = kern.resolve_contract_headers();
        assert!(
            khdrs.iter().any(|p| p.ends_with("oxid_kernel_contracts.h") && p.exists()),
            "expected oxid_kernel_contracts.h in {khdrs:?}"
        );

        let c_plain = RunConfig { profile: AnalysisProfile::C, ..Default::default() };
        assert!(c_plain.resolve_contract_headers().is_empty());
    }
}
