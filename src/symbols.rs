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

//! Collision-free nominal type mangling, function symbol deduplication, and
//! reentrant scoped assumption note tracking.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use clang_sys::{CursorKind as K, Type};

fn fnv1a_64(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

pub fn sanitize_ident(s: &str) -> String {
    let mapped: String =
        s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    mapped.trim_matches('_').to_string()
}

pub fn sanitize_local_ident(s: &str) -> String {
    let clean = sanitize_ident(s);
    if clean.is_empty() {
        return "_empty".to_string();
    }
    if clean.starts_with(|c: char| c.is_ascii_digit()) {
        return format!("_{clean}");
    }
    if matches!(
        clean.as_str(),
        "as" | "async" | "await" | "box" | "break" | "const" | "continue" | "crate" | "dyn"
            | "else" | "enum" | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl"
            | "in" | "let" | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref"
            | "return" | "self" | "Self" | "static" | "struct" | "super" | "trait" | "true"
            | "type" | "unsafe" | "use" | "where" | "while" | "abstract" | "become" | "do"
            | "final" | "macro" | "override" | "priv" | "try" | "typeof" | "unsized"
            | "virtual" | "yield"
    ) {
        format!("__kw_{clean}")
    } else {
        clean
    }
}

fn strip_location_dirs(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(pos) = rest.find(" at ") {
        out.push_str(&rest[..pos + 4]);
        let after = &rest[pos + 4..];
        if let Some(colon) = after.find(':') {
            let path_part = &after[..colon];
            let after_colon = &after[colon + 1..];
            if after_colon.starts_with(|c: char| c.is_ascii_digit())
                && (path_part.contains('/') || path_part.contains('\\'))
            {
                let base = path_part.rsplit(['/', '\\']).next().unwrap_or(path_part);
                out.push_str(base);
                rest = &after[colon..];
                continue;
            }
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Strips only top-level `const`/`volatile` and elaborated tag keywords
/// (`class`, `struct`, `enum`, `union`) so `const T*` and `T*` share the
/// pointee nominal `T`, while preserving all nested qualifiers, pointers,
/// references, template brackets, and array dimensions.
pub fn clean_outer_type_spelling(raw: &str) -> String {
    let stripped = strip_location_dirs(raw);
    let mut clean = stripped.as_str().trim();
    for prefix in ["const ", "volatile ", "class ", "struct ", "enum ", "union "] {
        while let Some(rest) = clean.strip_prefix(prefix) {
            clean = rest.trim();
        }
    }
    while let Some(rest) =
        clean.strip_suffix("const").or_else(|| clean.strip_suffix("volatile"))
    {
        if rest.ends_with(|c: char| c.is_ascii_whitespace() || c == '*') {
            clean = rest.trim();
        } else {
            break;
        }
    }
    clean.to_string()
}

/// Structure-preserving nominal identifier encoder: pointer `*`, reference `&`,
/// rvalue reference `&&`, array brackets `[` / `]`, template brackets `<` / `>`,
/// and commas `,` map to distinct alphanumeric tokens BEFORE identifier
/// cleanup, preventing trailing-punctuation erasure (`std::optional<int>` vs
/// `std::optional<int*>`, `int` vs `int*`). When a type contains punctuation
/// outside plain C++ identifiers/namespaces, a deterministic hash of the exact
/// canonical key is appended so distinct types can never collide.
pub fn encode_nominal_name(clean_spelling: &str, decl_usr: &str) -> String {
    if clean_spelling.is_empty() {
        return "CppType_void".to_string();
    }
    let is_plain_ident = clean_spelling
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b':');
    if is_plain_ident && !clean_spelling.contains("__") {
        let ident = sanitize_ident(clean_spelling);
        if ident.is_empty() {
            return "CppType_void".to_string();
        }
        // Local or anonymous-namespace records can share a spelling across
        // scopes; disambiguate them via their USR hash.
        if !decl_usr.is_empty()
            && (clean_spelling.contains("(anonymous")
                || decl_usr.contains("@aN@")
                || decl_usr.contains("@F@"))
        {
            return format!("CppType_{ident}_h{:08x}", fnv1a_64(decl_usr) as u32);
        }
        return format!("CppType_{ident}");
    }

    let mut out = String::with_capacity(clean_spelling.len() + 16);
    let bytes = clean_spelling.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'&' if bytes.get(i + 1) == Some(&b'&') => {
                out.push_str("_rref_");
                i += 2;
            }
            b'&' => {
                out.push_str("_ref_");
                i += 1;
            }
            b'*' => {
                out.push_str("_ptr_");
                i += 1;
            }
            b'<' => {
                out.push_str("_lt_");
                i += 1;
            }
            b'>' => {
                out.push_str("_gt_");
                i += 1;
            }
            b'[' => {
                out.push_str("_arr_");
                i += 1;
            }
            b']' => {
                out.push_str("_earr_");
                i += 1;
            }
            b',' => {
                out.push_str("_c_");
                i += 1;
            }
            b':' if bytes.get(i + 1) == Some(&b':') => {
                out.push_str("__");
                i += 2;
            }
            b if b.is_ascii_alphanumeric() || b == b'_' => {
                out.push(b as char);
                i += 1;
            }
            _ => {
                out.push('_');
                i += 1;
            }
        }
    }
    let clean = out.trim_matches('_');
    let key = if decl_usr.is_empty() {
        clean_spelling.to_string()
    } else {
        format!("{clean_spelling}\0{decl_usr}")
    };
    let h = fnv1a_64(&key) as u32;
    if clean.is_empty() {
        format!("CppType_h{h:08x}")
    } else {
        format!("CppType_{clean}_h{h:08x}")
    }
}

pub fn nominal_type_name(t: Type<'_>) -> String {
    let canon = t.canonical();
    let raw = {
        let c_sp = canon.spelling();
        if c_sp.is_empty() { t.spelling() } else { c_sp }
    };
    let clean = clean_outer_type_spelling(&raw);
    let decl_usr = canon
        .declaration()
        .filter(|d| d.kind() != K::NO_DECL_FOUND)
        .map(|d| d.definition().unwrap_or(d).usr())
        .unwrap_or_default();
    encode_nominal_name(&clean, &decl_usr)
}

/// Single source of truth for unique Rust function symbols within a module.
/// Guarantees injectivity even when an overload's generated `_1` suffix would
/// otherwise collide with a distinct function literally ending in `_1`.
#[derive(Clone, Default)]
pub struct FuncSymbolTable {
    usr_to_sym: HashMap<String, String>,
    used_syms: HashSet<String>,
}

impl FuncSymbolTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern(&mut self, usr: &str, qname: &str) -> String {
        if !usr.is_empty() {
            if let Some(existing) = self.usr_to_sym.get(usr) {
                return existing.clone();
            }
        }
        let base = sanitize_ident(qname);
        let base = if base.is_empty() { "fn".to_string() } else { base };
        let sym = if self.used_syms.insert(base.clone()) {
            base
        } else {
            let mut idx = 1usize;
            loop {
                let cand = format!("{base}_{idx}");
                if self.used_syms.insert(cand.clone()) {
                    break cand;
                }
                idx += 1;
            }
        };
        if !usr.is_empty() {
            self.usr_to_sym.insert(usr.to_string(), sym.clone());
        }
        sym
    }

    pub fn get(&self, usr: &str) -> Option<&str> {
        self.usr_to_sym.get(usr).map(String::as_str)
    }
}

/// Reentrant, stack-based assumption recorder. Each nested `with_deferred_notes`
/// / `without_notes` pushes an isolated frame onto `deferred_stack` and pops it
/// on drop, so nested calls can never overwrite or steal outer deferred notes.
#[derive(Default)]
struct NoteState {
    current_usr: String,
    by_usr: BTreeMap<String, BTreeSet<String>>,
    deferred_stack: Vec<BTreeSet<String>>,
}

thread_local! {
    static NOTE_STATE: RefCell<NoteState> = RefCell::new(NoteState::default());
}

pub fn begin_function_notes(usr: &str) {
    NOTE_STATE.with(|s| s.borrow_mut().current_usr = usr.to_string());
}

pub fn note_assumption(tag: impl Into<String>) {
    NOTE_STATE.with(|s| {
        let mut s = s.borrow_mut();
        if let Some(top) = s.deferred_stack.last_mut() {
            top.insert(tag.into());
        } else if !s.current_usr.is_empty() {
            let usr = s.current_usr.clone();
            s.by_usr.entry(usr).or_default().insert(tag.into());
        }
    });
}

pub fn note_assumptions(notes: BTreeSet<String>) {
    for n in notes {
        note_assumption(n);
    }
}

pub fn merge_notes(notes: BTreeMap<String, BTreeSet<String>>) {
    NOTE_STATE.with(|s| {
        let mut s = s.borrow_mut();
        for (usr, set) in notes {
            s.by_usr.entry(usr).or_default().extend(set);
        }
    });
}

pub fn take_assumptions() -> BTreeMap<String, BTreeSet<String>> {
    NOTE_STATE.with(|s| {
        let mut s = s.borrow_mut();
        s.current_usr.clear();
        std::mem::take(&mut s.by_usr)
    })
}

struct DeferPopGuard {
    active: bool,
}

impl Drop for DeferPopGuard {
    fn drop(&mut self) {
        if self.active {
            NOTE_STATE.with(|s| {
                s.borrow_mut().deferred_stack.pop();
            });
        }
    }
}

pub fn with_deferred_notes<R>(f: impl FnOnce() -> R) -> (R, BTreeSet<String>) {
    NOTE_STATE.with(|s| s.borrow_mut().deferred_stack.push(BTreeSet::new()));
    let mut guard = DeferPopGuard { active: true };
    let r = f();
    guard.active = false;
    let notes = NOTE_STATE.with(|s| s.borrow_mut().deferred_stack.pop().unwrap_or_default());
    (r, notes)
}

pub fn without_notes<R>(f: impl FnOnce() -> R) -> R {
    with_deferred_notes(f).0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_nominal_name_separates_pointers_and_templates() {
        let opt_int = encode_nominal_name("std::optional<int>", "");
        let opt_ptr = encode_nominal_name("std::optional<int *>", "");
        assert_ne!(opt_int, opt_ptr);

        let pair_int = encode_nominal_name("std::pair<int, int>", "");
        let pair_ptr = encode_nominal_name("std::pair<int, int *>", "");
        assert_ne!(pair_int, pair_ptr);

        assert_ne!(encode_nominal_name("int", ""), encode_nominal_name("int *", ""));
        assert_ne!(encode_nominal_name("int *", ""), encode_nominal_name("int **", ""));
        assert_eq!(encode_nominal_name("void", ""), "CppType_void");
        assert_eq!(encode_nominal_name("int", ""), "CppType_int");
    }

    #[test]
    fn func_symbol_table_avoids_overload_and_literal_suffix_collision() {
        let mut tbl = FuncSymbolTable::new();
        let s0 = tbl.intern("u0", "dup_sym");
        let s1 = tbl.intern("u1", "dup_sym");
        let s2 = tbl.intern("u2", "dup_sym_1");
        assert_eq!(s0, "dup_sym");
        assert_eq!(s1, "dup_sym_1");
        assert_eq!(s2, "dup_sym_1_1");
        assert_ne!(s1, s2);
    }

    #[test]
    fn nested_with_deferred_notes_preserves_outer_notes() {
        take_assumptions();
        begin_function_notes("fn_usr");
        let (_, outer) = with_deferred_notes(|| {
            note_assumption("outer_before");
            let (_, inner) = with_deferred_notes(|| {
                note_assumption("inner_only");
            });
            assert!(inner.contains("inner_only"));
            assert!(!inner.contains("outer_before"));
            without_notes(|| {
                note_assumption("discarded");
            });
            note_assumption("outer_after");
        });
        assert!(outer.contains("outer_before"));
        assert!(outer.contains("outer_after"));
        assert!(!outer.contains("inner_only"));
        assert!(!outer.contains("discarded"));
    }
}
