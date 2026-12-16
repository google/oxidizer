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

//! Maps `rustc --error-format=json` diagnostics on a generated `<stem>.rs`
//! back to lines of the original `.cc`, using the `// @cpp:<line>` markers
//! that the translator emits before every statement.

use std::collections::BTreeMap;

pub const CPP_LINE_MARKER: &str = "// @cpp:";
pub const OXID_FN_MARKER: &str = "// @oxid_fn:";

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(m) => m.get(key),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_u32(&self) -> Option<u32> {
        match self {
            Json::Num(n) if *n >= 0.0 => Some(*n as u32),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> &[Json] {
        match self {
            Json::Arr(v) => v,
            _ => &[],
        }
    }
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.b.len() && self.b[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> Option<()> {
        self.ws();
        (self.b.get(self.i) == Some(&c)).then(|| self.i += 1)
    }

    fn lit(&mut self, s: &str, v: Json) -> Option<Json> {
        self.b[self.i..].starts_with(s.as_bytes()).then(|| {
            self.i += s.len();
            v
        })
    }

    fn value(&mut self) -> Option<Json> {
        self.ws();
        match *self.b.get(self.i)? {
            b'{' => self.object(),
            b'[' => self.array(),
            b'"' => self.string().map(Json::Str),
            b't' => self.lit("true", Json::Bool(true)),
            b'f' => self.lit("false", Json::Bool(false)),
            b'n' => self.lit("null", Json::Null),
            _ => self.number(),
        }
    }

    fn object(&mut self) -> Option<Json> {
        self.eat(b'{')?;
        let mut m = BTreeMap::new();
        if self.eat(b'}').is_some() {
            return Some(Json::Obj(m));
        }
        loop {
            self.ws();
            let k = self.string()?;
            self.eat(b':')?;
            m.insert(k, self.value()?);
            if self.eat(b',').is_none() {
                self.eat(b'}')?;
                return Some(Json::Obj(m));
            }
        }
    }

    fn array(&mut self) -> Option<Json> {
        self.eat(b'[')?;
        let mut v = Vec::new();
        if self.eat(b']').is_some() {
            return Some(Json::Arr(v));
        }
        loop {
            v.push(self.value()?);
            if self.eat(b',').is_none() {
                self.eat(b']')?;
                return Some(Json::Arr(v));
            }
        }
    }

    fn hex4(&mut self) -> Option<u32> {
        let s = std::str::from_utf8(self.b.get(self.i..self.i + 4)?).ok()?;
        self.i += 4;
        u32::from_str_radix(s, 16).ok()
    }

    fn string(&mut self) -> Option<String> {
        if self.b.get(self.i) != Some(&b'"') {
            return None;
        }
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let c = *self.b.get(self.i)?;
            self.i += 1;
            match c {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let e = *self.b.get(self.i)?;
                    self.i += 1;
                    let ch = match e {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xD800..0xDC00).contains(&hi)
                                && self.b[self.i..].starts_with(b"\\u")
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                0x10000 + ((hi - 0xD800) << 10) + (lo.wrapping_sub(0xDC00) & 0x3FF)
                            } else {
                                hi
                            };
                            char::from_u32(cp).unwrap_or('\u{FFFD}')
                        }
                        other => other as char,
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                _ => out.push(c),
            }
        }
    }

    fn number(&mut self) -> Option<Json> {
        let start = self.i;
        while self.i < self.b.len()
            && matches!(self.b[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
        {
            self.i += 1;
        }
        std::str::from_utf8(&self.b[start..self.i]).ok()?.parse().ok().map(Json::Num)
    }
}

pub fn parse_json(s: &str) -> Option<Json> {
    let mut p = Parser { b: s.as_bytes(), i: 0 };
    let v = p.value()?;
    p.ws();
    (p.i == p.b.len()).then_some(v)
}

/// The first error of a rustc JSON stderr as `[code] message @file:line`,
/// for a failure whose spans fall outside the module's functions.
pub fn first_error(stderr: &str) -> Option<String> {
    for line in stderr.lines() {
        let Some(d) = parse_json(line.trim()) else {
            continue;
        };
        if d.get("level").and_then(Json::as_str) != Some("error") {
            continue;
        }
        let message = d.get("message").and_then(Json::as_str).unwrap_or("");
        if message.starts_with("aborting due to") {
            continue;
        }
        let code = d.get("code").and_then(|c| c.get("code")).and_then(Json::as_str).unwrap_or("");
        let spans = d.get("spans").map(Json::as_arr).unwrap_or(&[]);
        let at = spans
            .iter()
            .find(|sp| sp.get("is_primary").and_then(Json::as_bool) == Some(true))
            .map(|sp| {
                let file = sp.get("file_name").and_then(Json::as_str).unwrap_or("");
                let file = file.rsplit('/').next().unwrap_or(file);
                let line = sp.get("line_start").and_then(Json::as_u32).unwrap_or(0);
                format!(" @{file}:{line}")
            })
            .unwrap_or_default();
        let message: String = message.chars().take(160).collect();
        return Some(format!("[{code}] {message}{at}"));
    }
    None
}

#[derive(Clone, Debug, PartialEq)]
pub struct CppSpan {
    pub cpp_line: Option<u32>,
    pub label: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CppDiagnostic {
    pub code: String,
    pub message: String,
    /// Generated Rust function the error is in, with the module prefix removed.
    pub function: String,
    pub primary: CppSpan,
    pub secondary: Vec<CppSpan>,
    /// The `oxid_runtime` check whose bound the error failed ("required by
    /// a bound in `..`"), when rustc names one: which check of the body
    /// the rejection is.
    pub check: Option<String>,
}

/// For each 1-based Rust line, the C++ line of the closest preceding marker
/// and the enclosing generated function.
struct LineMap {
    cpp: Vec<Option<u32>>,
    func: Vec<String>,
}

fn build_line_map(rust_code: &str, module_name: &str) -> LineMap {
    let fn_prefix = format!("__oxidized_{module_name}_");
    let mut cpp = vec![None];
    let mut func = vec![String::new()];
    let (mut cur_cpp, mut cur_fn) = (None, String::new());
    for line in rust_code.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix(CPP_LINE_MARKER) {
            cur_cpp = rest.trim().parse().ok();
        } else if let Some(rest) = t.strip_prefix(OXID_FN_MARKER) {
            let sym = rest.trim();
            cur_fn = sym.strip_prefix(&fn_prefix).unwrap_or(sym).to_string();
            cur_cpp = None;
        } else if let Some(rest) = t.strip_prefix("pub fn ") {
            let sym: String =
                rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            cur_fn = sym.strip_prefix(&fn_prefix).unwrap_or(&sym).to_string();
            cur_cpp = None;
        }
        cpp.push(cur_cpp);
        func.push(cur_fn.clone());
    }
    LineMap { cpp, func }
}

pub fn map_rustc_diagnostics(
    stderr: &str,
    module_name: &str,
    rust_code: &str,
    crate_root_code: &str,
) -> Vec<CppDiagnostic> {
    let mod_map = build_line_map(rust_code, module_name);
    let root_map = build_line_map(crate_root_code, module_name);
    let mod_suffix = format!("/{module_name}.rs");
    let root_suffix = "/__oxid_crate_root.rs";
    let lookup_file = |file_name: &str| -> Option<(&LineMap, bool)> {
        if file_name.ends_with(&mod_suffix) || file_name == format!("{module_name}.rs") {
            Some((&mod_map, false))
        } else if file_name.ends_with(root_suffix) || file_name == "__oxid_crate_root.rs" {
            Some((&root_map, true))
        } else {
            None
        }
    };
    let mut out = Vec::new();
    for line in stderr.lines() {
        let Some(d) = parse_json(line.trim()) else {
            continue;
        };
        if d.get("level").and_then(Json::as_str) != Some("error") {
            continue;
        }
        let message = d.get("message").and_then(Json::as_str).unwrap_or("");
        let code = match d.get("code").and_then(|c| c.get("code")).and_then(Json::as_str) {
            Some(c) => c.to_string(),
            // A region error from borrowck ("lifetime may not live long
            // enough") carries no code.
            None if message.ends_with("may not live long enough") => "lifetime".to_string(),
            None => continue,
        };
        let mut primary = None;
        let mut primary_in_root = false;
        let mut secondary = Vec::new();
        let mut function = String::new();
        let spans = d.get("spans").map(Json::as_arr).unwrap_or(&[]);
        for sp in spans {
            let Some(file_name) = sp.get("file_name").and_then(Json::as_str) else {
                continue;
            };
            let Some((map, in_root)) = lookup_file(file_name) else {
                continue;
            };
            let Some(rl) = sp.get("line_start").and_then(Json::as_u32) else {
                continue;
            };
            let idx = (rl as usize).min(map.cpp.len() - 1);
            let mapped_fn = &map.func[idx];
            if in_root && mapped_fn.is_empty() {
                continue;
            }
            let span = CppSpan {
                cpp_line: map.cpp[idx],
                label: sp.get("label").and_then(Json::as_str).unwrap_or("").to_string(),
            };
            if sp.get("is_primary").and_then(Json::as_bool) == Some(true) && primary.is_none() {
                function = mapped_fn.clone();
                primary_in_root = in_root;
                primary = Some(span);
            } else {
                secondary.push(span);
            }
        }
        let Some(primary) = primary else {
            continue;
        };
        let children = d.get("children").map(Json::as_arr).unwrap_or(&[]);
        for ch in children {
            for sp in ch.get("spans").map(Json::as_arr).unwrap_or(&[]) {
                let Some(file_name) = sp.get("file_name").and_then(Json::as_str) else {
                    continue;
                };
                let Some((map, _)) = lookup_file(file_name) else {
                    continue;
                };
                let Some(rl) = sp.get("line_start").and_then(Json::as_u32) else {
                    continue;
                };
                let label = sp.get("label").and_then(Json::as_str).unwrap_or("");
                if !label.is_empty() {
                    let idx = (rl as usize).min(map.cpp.len() - 1);
                    secondary.push(CppSpan { cpp_line: map.cpp[idx], label: label.to_string() });
                }
            }
            if let Some(m) = ch.get("message").and_then(Json::as_str) {
                if !m.is_empty()
                    && !m.starts_with("required by a bound in `")
                    && !m.starts_with("note: Some details are omitted")
                {
                    secondary.push(CppSpan { cpp_line: primary.cpp_line, label: m.to_string() });
                }
            }
        }
        let mut check = children
            .iter()
            .filter_map(|c| c.get("message").and_then(Json::as_str))
            .find_map(|m| {
                let rest = m.strip_prefix("required by a bound in `")?;
                Some(rest.split('`').next()?.rsplit("::").next()?.to_string())
            });
        if primary_in_root {
            check = Some("callback_contract".to_string());
        }
        out.push(CppDiagnostic {
            code,
            message: message.to_string(),
            function,
            primary,
            secondary,
            check,
        });
    }
    out
}

/// Borrow, move and lifetime errors: the solver's verdict on the encoding.
/// `lifetime` stands for the code-less region error.
const VERDICT_CODES: &[&str] = &[
    "E0133", "E0310", "E0373", "E0381", "E0382", "E0499", "E0502", "E0503", "E0505", "E0506",
    "E0515", "E0521", "E0596", "E0597", "E0713", "E0716", "lifetime",
];

/// Wrapper types whose `E0308` mismatches come from contract encodings
/// (`delete this`, unverified pointers) rather than from translator bugs.
const CONTRACT_TYPES: &[&str] = &["CppOwned", "CppUnverifiedPtr"];

fn mentions_wrapper(t: &str, role: &str, name: &str) -> bool {
    t.contains(role) && (t.contains(&format!("`{name}")) || t.contains(&format!("::{name}")))
}

/// A `CppPtr`, the shared view a const method's `T*` result is, reaching
/// a slot typed `CppMut` (a `T*` local, field or parameter): a mutation
/// through the view, which only a const view can produce since C++ admits
/// no other `const T*` to `T*` conversion without `const_cast`.
pub fn is_view_into_exclusive_slot(d: &CppDiagnostic) -> bool {
    if d.code != "E0308" {
        return false;
    }
    let texts: Vec<&String> = std::iter::once(&d.message)
        .chain(std::iter::once(&d.primary.label))
        .chain(d.secondary.iter().map(|s| &s.label))
        .collect();
    texts.iter().any(|t| mentions_wrapper(t, "expected", "CppMut"))
        && texts.iter().any(|t| mentions_wrapper(t, "found", "CppPtr"))
}

pub fn is_verdict_code(code: &str) -> bool {
    VERDICT_CODES.contains(&code)
}

pub fn is_verdict(d: &CppDiagnostic) -> bool {
    if is_verdict_code(&d.code) {
        return true;
    }
    // The `Send` bound of `require_send` at a task boundary, failing on a
    // `!Send` capture or on a shared (`CppRef` / `CppRc`) capture of a
    // `!Sync` pointee.
    if d.code == "E0277"
        && (d.message.contains("cannot be sent between threads safely")
            || d.message.contains("cannot be shared between threads safely"))
    {
        return true;
    }
    // A mutation through the shared view a const method's `T*` result is
    // (`CppPtr::reborrow` under the bound no type satisfies), or a callback
    // contract trait bound (`CanCall<...>`).
    if d.code == "E0277"
        && (d.message.contains("CppMutableThroughConstView") || d.message.contains("CanCall<"))
    {
        return true;
    }
    if d.code == "E0308" {
        let texts: Vec<&String> = std::iter::once(&d.message)
            .chain(std::iter::once(&d.primary.label))
            .chain(d.secondary.iter().map(|s| &s.label))
            .collect();
        if texts
            .iter()
            .any(|t| CONTRACT_TYPES.iter().any(|c| t.contains(c)) || t.contains("'static"))
        {
            return true;
        }
        // A shared receiver (`CppRef`) reaching a thunk that requires an
        // exclusive borrow (`CppMut`) is the const-correctness verdict.
        if texts.iter().any(|t| mentions_wrapper(t, "expected", "CppMut"))
            && texts.iter().any(|t| mentions_wrapper(t, "found", "CppRef"))
        {
            return true;
        }
        return is_view_into_exclusive_slot(d);
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_can_call_error_in_crate_root_to_function() {
        let root_src = "\
pub mod demo;
pub mod demo_ffi {
    // @oxid_fn:bad_contract
    // @cpp:42
    impl<C0> CanCall<(C0,)> for Fn_bad_contract { fn verify() { __leaf_0::<C0>(); } }
}
";
        let stderr = r#"{"level":"error","message":"`C0` cannot be sent between threads safely","code":{"code":"E0277"},"spans":[{"file_name":"/tmp/x/__oxid_crate_root.rs","line_start":5,"is_primary":true,"label":"`C0` cannot be sent"}],"children":[]}"#;
        let diags = map_rustc_diagnostics(stderr, "demo", "", root_src);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].function, "bad_contract");
        assert_eq!(diags[0].primary.cpp_line, Some(42));
        assert_eq!(diags[0].check.as_deref(), Some("callback_contract"));
        assert!(is_verdict(&diags[0]));
    }
}

