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

#![forbid(unsafe_code)]

extern crate clang_sys;

mod abseil;
mod analyzer;
mod attrs;
mod chrome;
mod config;
mod diag;
mod kernel;
mod oxidizer;
mod symbols;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use config::{AnalysisProfile, RunConfig};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn format_cpp_span(s: &diag::CppSpan) -> String {
    let line = s.cpp_line.map_or_else(|| "null".to_string(), |l| l.to_string());
    format!("{{\"cpp_line\": {line}, \"label\": {}}}", json_escape(&s.label))
}

fn ensure_parent_dir(path: &str) -> Result<(), String> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

fn next_arg_value<'a>(args: &'a [String], i: usize, flag: &str) -> Result<&'a String, String> {
    args.get(i + 1).ok_or_else(|| format!("Missing value for {flag}"))
}

fn run_scan_file(args: &[String]) -> Result<(), String> {
    let (own_args, raw_clang_flags) = if let Some(sep) = args.iter().position(|a| a == "--") {
        (&args[..sep], &args[sep + 1..])
    } else {
        (args, &[][..])
    };
    let mut source = None;
    let mut report_out = None;
    let mut audit_contracts_out = None;
    let mut emit_rust = None;
    let mut explicit_profile = None;
    let mut run_config = RunConfig::default();
    let mut i = 0;
    while i < own_args.len() {
        let arg = own_args[i].as_str();
        if let Some(val) = arg.strip_prefix("--profile=") {
            explicit_profile = Some(AnalysisProfile::parse(val)?);
            i += 1;
            continue;
        }
        match arg {
            "--report" => {
                report_out = Some(next_arg_value(own_args, i, "--report")?.clone());
                i += 2;
            }
            "--audit-chrome-contracts" => {
                audit_contracts_out =
                    Some(next_arg_value(own_args, i, "--audit-chrome-contracts")?.clone());
                i += 2;
            }
            "--emit-rust" => {
                emit_rust = Some(next_arg_value(own_args, i, "--emit-rust")?.clone());
                i += 2;
            }
            "--rustc" => {
                run_config.rustc_bin =
                    Some(PathBuf::from(next_arg_value(own_args, i, "--rustc")?));
                i += 2;
            }
            "--work-dir" => {
                run_config.work_dir =
                    Some(PathBuf::from(next_arg_value(own_args, i, "--work-dir")?));
                i += 2;
            }
            "--profile" => {
                let val = next_arg_value(own_args, i, "--profile")?;
                explicit_profile = Some(AnalysisProfile::parse(val)?);
                i += 2;
            }
            "--contracts" => {
                run_config
                    .contract_headers
                    .push(PathBuf::from(next_arg_value(own_args, i, "--contracts")?));
                i += 2;
            }
            "--no-default-contracts" => {
                run_config.no_default_contracts = true;
                i += 1;
            }
            other if !other.starts_with("--") && source.is_none() => {
                source = Some(other.to_string());
                i += 1;
            }
            other => return Err(format!("Unexpected argument: {other}")),
        }
    }
    let cc_rel = source.ok_or("Missing source path")?;
    if report_out.is_none() && audit_contracts_out.is_none() {
        return Err("Missing --report (or --audit-chrome-contracts)".to_string());
    }
    let abs_cc = analyzer::abs_normpath(&cc_rel);
    run_config.profile =
        explicit_profile.unwrap_or_else(|| AnalysisProfile::infer(&abs_cc, raw_clang_flags));

    let base = Path::new(&cc_rel)
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = oxidizer::sanitize_local_ident(&base);
    let t_parse = std::time::Instant::now();
    let idx = clang_sys::Index::create();
    let clang_flags = oxidizer::filter_clang_flags(raw_clang_flags, &run_config);
    let tu = idx.parse(&abs_cc, &clang_flags)?;
    let parse_ms = t_parse.elapsed().as_millis();
    let clang_errors = tu.error_diagnostics();

    let list = |v: &[String]| v.iter().map(|a| json_escape(a)).collect::<Vec<_>>().join(", ");
    if let Some(audit_path) = audit_contracts_out {
        let audit = chrome::audit_tu_contracts(&tu);
        let matched: Vec<String> = audit.matched_rules.into_iter().collect();
        let unmatched: Vec<String> = audit.unmatched_rules.into_iter().collect();
        let audit_json = format!(
            "{{\n  \"source\": {},\n  \"clang_errors\": [{}],\n  \"total_rules\": {},\n  \"matched_count\": {},\n  \"matched_rules\": [{}],\n  \"unmatched_rules\": [{}]\n}}\n",
            json_escape(&cc_rel),
            list(&clang_errors),
            audit.total_rules,
            matched.len(),
            list(&matched),
            list(&unmatched),
        );
        ensure_parent_dir(&audit_path)?;
        fs::write(&audit_path, audit_json).map_err(|e| format!("{audit_path}: {e}"))?;
        if report_out.is_none() {
            return Ok(());
        }
    }
    let report_path = report_out.ok_or("Missing --report")?;

    let t_trans = std::time::Instant::now();
    let res = oxidizer::oxidize_file_per_function(&tu, &abs_cc, &stem, &run_config);
    let translate_ms = t_trans.elapsed().as_millis();

    if let Some(rust_path) = emit_rust {
        ensure_parent_dir(&rust_path)?;
        let code = if !res.full_rust_code.is_empty() {
            &res.full_rust_code
        } else {
            &res.rust_code
        };
        fs::write(&rust_path, code).map_err(|e| format!("{rust_path}: {e}"))?;
    }

    let mut fn_entries = Vec::new();
    for f in &res.functions {
        if !f.in_main_file || f.verification.starts_with("not_verified:no_body:") {
            continue;
        }
        let sym = &f.rust_symbol;
        let verdict = if f.verification == "unconditional" || f.verification == "conditional" {
            "oxidizable"
        } else if f.verification.starts_with("rejected") {
            "non_oxidizable"
        } else {
            "unknown"
        };
        let own_diags: Vec<&diag::CppDiagnostic> = if verdict == "oxidizable" {
            Vec::new()
        } else {
            res.diagnostics.iter().filter(|d| d.function == *sym).collect()
        };
        let mut diag_json = Vec::new();
        for d in &own_diags {
            let mut notes = Vec::new();
            if !d.primary.label.is_empty() {
                notes.push(format_cpp_span(&d.primary));
            }
            for s in &d.secondary {
                if !s.label.is_empty() {
                    notes.push(format_cpp_span(s));
                }
            }
            let cpp_line = d.primary.cpp_line.unwrap_or(f.line);
            diag_json.push(format!(
                "{{\"code\": {}, \"cpp_line\": {}, \"message\": {}, \"check\": {}, \"notes\": [{}]}}",
                json_escape(&d.code),
                cpp_line,
                json_escape(&d.message),
                d.check.as_deref().map_or("null".to_string(), json_escape),
                notes.join(", ")
            ));
        }
        if verdict == "non_oxidizable" && diag_json.is_empty() {
            let reason = f.verification.strip_prefix("rejected:").unwrap_or(&f.verification);
            let code = reason.split(':').next().unwrap_or("rejected");
            diag_json.push(format!(
                "{{\"code\": {}, \"cpp_line\": {}, \"message\": {}, \"check\": null, \"notes\": [{{\"cpp_line\": {}, \"label\": {}}}]}}",
                json_escape(code),
                f.line,
                json_escape(reason),
                f.line,
                json_escape(reason),
            ));
        }
        fn_entries.push(format!(
            "    {{\"name\": {}, \"usr\": {}, \"line\": {}, \"rust_symbol\": {}, \"verdict\": {}, \"verification\": {}, \"reason\": {}, \"diagnostics\": [{}], \"obligations\": [{}], \"contracts\": [{}], \"checks\": [{}], \"hand_offs\": [{}], \"call_sites\": [{}]}}",
            json_escape(&f.name),
            json_escape(&f.usr),
            f.line,
            json_escape(&format!("__oxidized_{stem}_{sym}")),
            json_escape(verdict),
            json_escape(&f.verification),
            json_escape(if verdict == "oxidizable" { "" } else { &f.verification }),
            diag_json.join(", "),
            list(&f.obligations),
            list(&f.contracts),
            list(&f.checks),
            list(&f.hand_offs),
            list(&f.call_sites),
        ));
    }

    let report_json = format!(
        "{{\n  \"source\": {},\n  \"timing_ms\": {{\"parse\": {}, \"translate\": {}}},\n  \"clang_errors\": [{}],\n  \"functions\": [\n{}\n  ]\n}}\n",
        json_escape(&cc_rel),
        parse_ms,
        translate_ms,
        list(&clang_errors),
        fn_entries.join(",\n"),
    );
    ensure_parent_dir(&report_path)?;
    fs::write(&report_path, report_json).map_err(|e| format!("{report_path}: {e}"))?;
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty()
        || !args
            .iter()
            .any(|a| a == "--report" || a == "--audit-chrome-contracts")
    {
        eprintln!(
            "Usage: oxidizer <source> --report <path> [--emit-rust <path>] [--rustc <path>] [--work-dir <dir>] [--profile <cpp|chromium|c|linux-kernel>] [--contracts <header>] [--no-default-contracts] [--audit-chrome-contracts <path>] [-- <clang-flags...>]"
        );
        return ExitCode::FAILURE;
    }
    if let Err(err) = run_scan_file(&args) {
        eprintln!("oxidizer error: {err}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
