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

//! Typed contract attributes and declaration-scoped thread-safety attribute
//! parsing.

use clang_sys::Token;

/// Canonical representation of Clang / GSL / Oxidizer contract attributes.
/// Parsing raw attribute spellings into this enum eliminates silent string
/// mismatches such as `"lifetimebound"` vs `"clang::lifetimebound"`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ContractAttr {
    GslPointer,
    GslOwner,
    ClangLifetimeBound,
    Noescape,
    RustBox,
    RustRc,
    RustRcAtomic,
    RustRcClone,
    RustWeak,
    RustRawPtr,
    RustRawRef,
    RustFnMut,
    RustGuard,
    RustLock,
    RustLockGuard,
    RustLockRelease,
    RustOnceBox,
    RustLazyLock,
    RustAtomic,
    RustSend,
    RustSync,
    RustInertCopy,
    RustContainer,
    RustOwnsArgs,
    RustRuntimeOwned,
    RustDropCancels,
    RustSnapshotIter,
    RustSequenceBound,
    RustOwnedByPeer,
    RustReentrant,
    RustPostsOnly,
    RustRetainChecked,
    RustRunsOnCaller,
    RustRunsOnTargetSequence,
    RustCurrentSequence,
    RustReplyOnOrigin,
    RustResultToOrigin,
    RustArgsToTarget,
    RustScopedToReceiver,
    RustJoinOnDrop,
    RustBorrowsSelf,
    RustUnverifiedTrait,
    RustReturnsSendCallback,
    RustScopedTo(String),
    RustRegion(String),
    /// Raw suffix after `"rust::requires"` (kept intact for syntax validation).
    RustRequires(String),
    /// Raw suffix after `"rust::returns"` (kept intact for syntax validation).
    RustReturns(String),
    /// Any other unrecognized `rust::*` annotation (fails closed in composition).
    UnknownRust(String),
}

impl ContractAttr {
    pub fn parse(raw: &str) -> Option<Self> {
        let s = raw.trim();
        match s {
            "gsl::Pointer" => Some(Self::GslPointer),
            "gsl::Owner" => Some(Self::GslOwner),
            "clang::lifetimebound" | "lifetimebound" => Some(Self::ClangLifetimeBound),
            "clang::noescape" | "rust::noescape" | "noescape" => Some(Self::Noescape),
            "rust::box" => Some(Self::RustBox),
            "rust::rc" => Some(Self::RustRc),
            "rust::rc_atomic" => Some(Self::RustRcAtomic),
            "rust::rc_clone" => Some(Self::RustRcClone),
            "rust::weak" => Some(Self::RustWeak),
            "rust::raw_ptr" => Some(Self::RustRawPtr),
            "rust::raw_ref" => Some(Self::RustRawRef),
            "rust::fn_mut" => Some(Self::RustFnMut),
            "rust::guard" => Some(Self::RustGuard),
            "rust::lock" => Some(Self::RustLock),
            "rust::lock_guard" => Some(Self::RustLockGuard),
            "rust::lock_release" => Some(Self::RustLockRelease),
            "rust::once_box" => Some(Self::RustOnceBox),
            "rust::lazy_lock" => Some(Self::RustLazyLock),
            "rust::atomic" => Some(Self::RustAtomic),
            "rust::send" => Some(Self::RustSend),
            "rust::sync" => Some(Self::RustSync),
            "rust::inert_copy" => Some(Self::RustInertCopy),
            "rust::container" => Some(Self::RustContainer),
            "rust::owns_args" => Some(Self::RustOwnsArgs),
            "rust::runtime_owned" => Some(Self::RustRuntimeOwned),
            "rust::drop_cancels" => Some(Self::RustDropCancels),
            "rust::snapshot_iter" => Some(Self::RustSnapshotIter),
            "rust::sequence_bound" => Some(Self::RustSequenceBound),
            "rust::owned_by_peer" => Some(Self::RustOwnedByPeer),
            "rust::reentrant" => Some(Self::RustReentrant),
            "rust::posts_only" => Some(Self::RustPostsOnly),
            "rust::retain_checked" => Some(Self::RustRetainChecked),
            "rust::runs_on_caller" => Some(Self::RustRunsOnCaller),
            "rust::runs_on_target_sequence" => Some(Self::RustRunsOnTargetSequence),
            "rust::current_sequence" => Some(Self::RustCurrentSequence),
            "rust::reply_on_origin" => Some(Self::RustReplyOnOrigin),
            "rust::result_to_origin" => Some(Self::RustResultToOrigin),
            "rust::args_to_target" => Some(Self::RustArgsToTarget),
            "rust::scoped_to_receiver" => Some(Self::RustScopedToReceiver),
            "rust::join_on_drop" => Some(Self::RustJoinOnDrop),
            "rust::borrows_self" => Some(Self::RustBorrowsSelf),
            "rust::unverified_trait" => Some(Self::RustUnverifiedTrait),
            "rust::returns_send_callback" => Some(Self::RustReturnsSendCallback),
            _ => {
                if let Some(rest) = s.strip_prefix("rust::scoped_to(").and_then(|r| r.strip_suffix(')')) {
                    return Some(Self::RustScopedTo(rest.trim().to_string()));
                }
                if let Some(rest) = s.strip_prefix("rust::region(").and_then(|r| r.strip_suffix(')')) {
                    return Some(Self::RustRegion(rest.trim().to_string()));
                }
                if let Some(rest) = s.strip_prefix("rust::requires") {
                    return Some(Self::RustRequires(rest.to_string()));
                }
                if let Some(rest) = s.strip_prefix("rust::returns") {
                    return Some(Self::RustReturns(rest.to_string()));
                }
                if s.starts_with("rust::") {
                    return Some(Self::UnknownRust(s.to_string()));
                }
                None
            }
        }
    }

    pub fn canonical_name(&self) -> String {
        match self {
            Self::GslPointer => "gsl::Pointer".to_string(),
            Self::GslOwner => "gsl::Owner".to_string(),
            Self::ClangLifetimeBound => "clang::lifetimebound".to_string(),
            Self::Noescape => "clang::noescape".to_string(),
            Self::RustBox => "rust::box".to_string(),
            Self::RustRc => "rust::rc".to_string(),
            Self::RustRcAtomic => "rust::rc_atomic".to_string(),
            Self::RustRcClone => "rust::rc_clone".to_string(),
            Self::RustWeak => "rust::weak".to_string(),
            Self::RustRawPtr => "rust::raw_ptr".to_string(),
            Self::RustRawRef => "rust::raw_ref".to_string(),
            Self::RustFnMut => "rust::fn_mut".to_string(),
            Self::RustGuard => "rust::guard".to_string(),
            Self::RustLock => "rust::lock".to_string(),
            Self::RustLockGuard => "rust::lock_guard".to_string(),
            Self::RustLockRelease => "rust::lock_release".to_string(),
            Self::RustOnceBox => "rust::once_box".to_string(),
            Self::RustLazyLock => "rust::lazy_lock".to_string(),
            Self::RustAtomic => "rust::atomic".to_string(),
            Self::RustSend => "rust::send".to_string(),
            Self::RustSync => "rust::sync".to_string(),
            Self::RustInertCopy => "rust::inert_copy".to_string(),
            Self::RustContainer => "rust::container".to_string(),
            Self::RustOwnsArgs => "rust::owns_args".to_string(),
            Self::RustRuntimeOwned => "rust::runtime_owned".to_string(),
            Self::RustDropCancels => "rust::drop_cancels".to_string(),
            Self::RustSnapshotIter => "rust::snapshot_iter".to_string(),
            Self::RustSequenceBound => "rust::sequence_bound".to_string(),
            Self::RustOwnedByPeer => "rust::owned_by_peer".to_string(),
            Self::RustReentrant => "rust::reentrant".to_string(),
            Self::RustPostsOnly => "rust::posts_only".to_string(),
            Self::RustRetainChecked => "rust::retain_checked".to_string(),
            Self::RustRunsOnCaller => "rust::runs_on_caller".to_string(),
            Self::RustRunsOnTargetSequence => "rust::runs_on_target_sequence".to_string(),
            Self::RustCurrentSequence => "rust::current_sequence".to_string(),
            Self::RustReplyOnOrigin => "rust::reply_on_origin".to_string(),
            Self::RustResultToOrigin => "rust::result_to_origin".to_string(),
            Self::RustArgsToTarget => "rust::args_to_target".to_string(),
            Self::RustScopedToReceiver => "rust::scoped_to_receiver".to_string(),
            Self::RustJoinOnDrop => "rust::join_on_drop".to_string(),
            Self::RustBorrowsSelf => "rust::borrows_self".to_string(),
            Self::RustUnverifiedTrait => "rust::unverified_trait".to_string(),
            Self::RustReturnsSendCallback => "rust::returns_send_callback".to_string(),
            Self::RustScopedTo(v) => format!("rust::scoped_to({v})"),
            Self::RustRegion(v) => format!("rust::region({v})"),
            Self::RustRequires(rest) => format!("rust::requires{rest}"),
            Self::RustReturns(rest) => format!("rust::returns{rest}"),
            Self::UnknownRust(s) => s.clone(),
        }
    }

    pub fn should_record_note(&self) -> bool {
        !matches!(self, Self::GslOwner)
    }

    pub fn is_composable(&self) -> bool {
        matches!(
            self,
            Self::RustSend
                | Self::RustSync
                | Self::RustAtomic
                | Self::RustInertCopy
                | Self::RustContainer
                | Self::RustOwnsArgs
                | Self::RustRc
                | Self::RustRcAtomic
        )
    }

    pub fn is_pointer_wrapper(&self) -> bool {
        matches!(
            self,
            Self::GslPointer | Self::RustRawPtr | Self::RustWeak | Self::RustBox | Self::RustRc
        )
    }

    pub fn is_owning_wrapper(&self) -> bool {
        matches!(self, Self::RustBox | Self::RustRc)
    }

    pub fn is_contract_class(&self) -> bool {
        matches!(
            self,
            Self::GslPointer
                | Self::RustRawPtr
                | Self::RustWeak
                | Self::RustRc
                | Self::RustBox
                | Self::RustOwnedByPeer
                | Self::RustDropCancels
                | Self::RustSnapshotIter
                | Self::RustFnMut
                | Self::RustSequenceBound
                | Self::RustOnceBox
                | Self::RustGuard
                | Self::RustLock
        )
    }

    pub fn blocks_structural_composition(&self) -> bool {
        matches!(self, Self::GslPointer) || (!matches!(self, Self::GslOwner | Self::ClangLifetimeBound | Self::Noescape) && !self.is_composable())
    }
}

fn is_guarded_by_attr_keyword(s: &str) -> bool {
    matches!(
        s,
        "GUARDED_BY"
            | "ABSL_GUARDED_BY"
            | "PT_GUARDED_BY"
            | "ABSL_PT_GUARDED_BY"
            | "GUARDED_BY_CONTEXT"
            | "guarded_by"
            | "pt_guarded_by"
    )
}

fn is_locks_required_attr_keyword(s: &str) -> bool {
    matches!(
        s,
        "EXCLUSIVE_LOCKS_REQUIRED"
            | "ABSL_EXCLUSIVE_LOCKS_REQUIRED"
            | "REQUIRES"
            | "exclusive_locks_required"
            | "requires_capability"
    )
}

/// Normalizes a single capability expression inside `GUARDED_BY(...)` or
/// `EXCLUSIVE_LOCKS_REQUIRED(...)`, stripping leading `this->`, `*`, `&`, and
/// outer parentheses, returning the member identifier when it is a plain
/// member reference.
fn extract_member_name_from_cap_expr(tokens: &[&str]) -> Option<String> {
    let mut slice = tokens;
    while slice.len() >= 2 && slice.first() == Some(&"(") && slice.last() == Some(&")") {
        let mut depth = 0i32;
        let mut wraps_all = true;
        for (idx, t) in slice.iter().enumerate() {
            match *t {
                "(" => depth += 1,
                ")" => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < slice.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all {
            slice = &slice[1..slice.len() - 1];
        } else {
            break;
        }
    }
    while let Some(&first) = slice.first() {
        if matches!(first, "*" | "&") {
            slice = &slice[1..];
        } else if first == "this" && slice.get(1) == Some(&"->") {
            slice = &slice[2..];
        } else {
            break;
        }
    }
    if slice.len() == 1 {
        let name = slice[0];
        if name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Some(name.to_string());
        }
    }
    None
}

/// Scans `spellings` for any attribute keyword matching `is_kw`, parses its
/// balanced `(...)` argument list, and yields each comma-separated capability's
/// plain member name (plus whether any attribute matched at all).
fn scan_capability_attrs(
    spellings: &[&str],
    is_kw: impl Fn(&str) -> bool,
) -> (bool, Vec<String>) {
    let mut saw_attr = false;
    let mut out = Vec::new();
    let mut i = 0;
    while i < spellings.len() {
        if is_kw(spellings[i]) && spellings.get(i + 1) == Some(&"(") {
            saw_attr = true;
            let mut j = i + 2;
            let mut depth = 1usize;
            let mut arg_start = j;
            while j < spellings.len() && depth > 0 {
                match spellings[j] {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        depth -= 1;
                        if depth == 0 {
                            if let Some(m) = extract_member_name_from_cap_expr(&spellings[arg_start..j])
                            {
                                if !out.contains(&m) {
                                    out.push(m);
                                }
                            }
                            break;
                        }
                    }
                    "," if depth == 1 => {
                        if let Some(m) = extract_member_name_from_cap_expr(&spellings[arg_start..j])
                        {
                            if !out.contains(&m) {
                                out.push(m);
                            }
                        }
                        arg_start = j + 1;
                    }
                    _ => {}
                }
                j += 1;
            }
            i = j + 1;
            continue;
        }
        i += 1;
    }
    (saw_attr, out)
}

/// Isolates the exact token span of a field declaration inside its enclosing
/// record's token stream using the field name's byte offset, handling prefix
/// attributes (`ABSL_GUARDED_BY(mu_) int x_;`), array declarators
/// (`int arr_[4] GUARDED_BY(mu_);`), bitfields, and default member initializers.
pub fn extract_field_guarded_by(
    owner_tokens: &[Token],
    field_name: &str,
    field_name_offset: u32,
) -> Vec<String> {
    let Some(name_idx) = owner_tokens
        .iter()
        .position(|t| t.start_offset == field_name_offset && t.spelling == field_name)
    else {
        return Vec::new();
    };

    // Walk backward to the start of this member declaration (stopping at a
    // top-level `;`, `{`, `}`, or visibility `:` outside nested delimiters).
    let mut start_idx = name_idx;
    let mut depth = 0i32;
    while start_idx > 0 {
        let prev = owner_tokens[start_idx - 1].spelling.as_str();
        match prev {
            ")" | "]" | "}" => depth += 1,
            "(" | "[" | "{" => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            ";" if depth == 0 => break,
            ":" if depth == 0 => {
                let before_colon = start_idx
                    .checked_sub(2)
                    .map(|idx| owner_tokens[idx].spelling.as_str());
                if matches!(before_colon, Some("public" | "private" | "protected")) {
                    break;
                }
            }
            _ => {}
        }
        start_idx -= 1;
    }

    // Walk forward to the terminating `;` of this member declaration at depth 0.
    let mut end_idx = name_idx;
    depth = 0;
    while end_idx < owner_tokens.len() {
        let cur = owner_tokens[end_idx].spelling.as_str();
        match cur {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = (depth - 1).max(0),
            ";" if depth == 0 => break,
            _ => {}
        }
        end_idx += 1;
    }

    let spellings: Vec<&str> = owner_tokens[start_idx..end_idx]
        .iter()
        .map(|t| t.spelling.as_str())
        .collect();
    scan_capability_attrs(&spellings, is_guarded_by_attr_keyword).1
}

/// Extracts lock member names from `EXCLUSIVE_LOCKS_REQUIRED` /
/// `ABSL_EXCLUSIVE_LOCKS_REQUIRED` / `REQUIRES` / `requires_capability`
/// on a method declaration, using the method's own tokens first and falling
/// back to the method's exact declaration span inside `owner_tokens` (working
/// for overloaded methods as well).
pub fn extract_method_locks_required(
    decl_tokens: &[Token],
    owner_tokens: &[Token],
    method_name: &str,
    method_name_offset: u32,
) -> Vec<String> {
    let own_spellings: Vec<&str> = decl_tokens.iter().map(|t| t.spelling.as_str()).collect();
    let (found, locks) = scan_capability_attrs(&own_spellings, is_locks_required_attr_keyword);
    if found {
        return locks;
    }
    let Some(name_idx) = owner_tokens
        .iter()
        .position(|t| t.start_offset == method_name_offset && t.spelling == method_name)
    else {
        return Vec::new();
    };
    let mut end_idx = name_idx;
    let mut depth = 0i32;
    while end_idx < owner_tokens.len() {
        let cur = owner_tokens[end_idx].spelling.as_str();
        match cur {
            "(" | "[" => depth += 1,
            ")" | "]" => depth = (depth - 1).max(0),
            ";" | "{" if depth == 0 => break,
            _ => {}
        }
        end_idx += 1;
    }
    let spellings: Vec<&str> = owner_tokens[name_idx..end_idx]
        .iter()
        .map(|t| t.spelling.as_str())
        .collect();
    scan_capability_attrs(&spellings, is_locks_required_attr_keyword).1
}

fn is_lifetimebound_token(s: &str) -> bool {
    matches!(s, "lifetimebound" | "LIFETIME_BOUND" | "ABSL_ATTRIBUTE_LIFETIME_BOUND")
}

/// Checks whether a method declaration carries a trailing `lifetimebound`
/// attribute (`[[clang::lifetimebound]]`, `LIFETIME_BOUND`,
/// `ABSL_ATTRIBUTE_LIFETIME_BOUND`, `__attribute__((lifetimebound))`) after
/// its parameter list and qualifiers. libclang drops trailing function-type
/// attributes from `CXXMethodDecl`'s children and cursor extent, so we isolate
/// the exact method signature span from `method_name_offset` up to `;` or `{`.
pub fn method_tokens_have_lifetimebound(
    decl_tokens: &[Token],
    owner_tokens: &[Token],
    method_name: &str,
    method_name_offset: u32,
) -> bool {
    fn scan_after_params(slice: &[Token]) -> bool {
        let mut paren_depth = 0i32;
        let mut bracket_depth = 0i32;
        let mut in_params = false;
        let mut past_params = false;
        for t in slice {
            let s = t.spelling.as_str();
            if !past_params {
                match s {
                    "(" => {
                        in_params = true;
                        paren_depth += 1;
                    }
                    ")" if in_params => {
                        paren_depth -= 1;
                        if paren_depth == 0 {
                            past_params = true;
                        }
                    }
                    ";" | "{" if !in_params => break,
                    _ => {}
                }
                continue;
            }
            match s {
                "(" => paren_depth += 1,
                ")" => paren_depth = (paren_depth - 1).max(0),
                "[" => bracket_depth += 1,
                "]" => bracket_depth = (bracket_depth - 1).max(0),
                ";" | "{" if paren_depth == 0 && bracket_depth == 0 => break,
                _ if is_lifetimebound_token(s) => return true,
                _ => {}
            }
        }
        false
    }
    if scan_after_params(decl_tokens) {
        return true;
    }
    let Some(name_idx) = owner_tokens
        .iter()
        .position(|t| t.start_offset == method_name_offset && t.spelling == method_name)
    else {
        return false;
    };
    scan_after_params(&owner_tokens[name_idx..])
}

pub fn tokens_have_guarded_by(tokens: &[Token]) -> bool {
    tokens.iter().any(|t| {
        is_guarded_by_attr_keyword(t.spelling.as_str())
            || matches!(t.spelling.as_str(), "guarded_var" | "pt_guarded_var")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use clang_sys::TokenKind;

    fn mk_tokens(parts: &[&str]) -> Vec<Token> {
        let mut off = 0u32;
        parts
            .iter()
            .map(|s| {
                let start = off;
                off += s.len() as u32 + 1;
                Token {
                    kind: TokenKind(0),
                    spelling: (*s).to_string(),
                    start_offset: start,
                    end_offset: off - 1,
                }
            })
            .collect()
    }

    #[test]
    fn lifetimebound_normalizes_with_or_without_namespace() {
        assert_eq!(
            ContractAttr::parse("clang::lifetimebound"),
            Some(ContractAttr::ClangLifetimeBound)
        );
        assert_eq!(
            ContractAttr::parse("lifetimebound"),
            Some(ContractAttr::ClangLifetimeBound)
        );
    }

    #[test]
    fn guarded_by_handles_arrays_prefix_absl_and_this_arrow() {
        let toks = mk_tokens(&[
            "struct", "S", "{", "public", ":", "int", "arr_", "[", "4", "]", "GUARDED_BY", "(",
            "lock_", ")", ";", "ABSL_GUARDED_BY", "(", "this", "->", "mu_", ")", "int", "val_",
            "=", "0", ";", "}",
        ]);
        let arr_off = toks.iter().find(|t| t.spelling == "arr_").unwrap().start_offset;
        let val_off = toks.iter().find(|t| t.spelling == "val_").unwrap().start_offset;
        assert_eq!(extract_field_guarded_by(&toks, "arr_", arr_off), vec!["lock_"]);
        assert_eq!(extract_field_guarded_by(&toks, "val_", val_off), vec!["mu_"]);
    }

    #[test]
    fn locks_required_handles_requires_and_multiple_locks() {
        let toks = mk_tokens(&[
            "void", "Foo", "(", "int", "x", ")", "const", "REQUIRES", "(", "mu1_", ",", "this",
            "->", "mu2_", ")", ";",
        ]);
        let off = toks.iter().find(|t| t.spelling == "Foo").unwrap().start_offset;
        assert_eq!(
            extract_method_locks_required(&[], &toks, "Foo", off),
            vec!["mu1_", "mu2_"]
        );
    }

    #[test]
    fn method_lifetimebound_detected_after_const_not_from_params() {
        let toks = mk_tokens(&[
            "struct", "Owner", "{",
            "View", "borrow", "(", ")", "const", "[", "[", "clang", "::", "lifetimebound", "]", "]", ";",
            "View", "other", "(", "int", "x", "[", "[", "clang", "::", "lifetimebound", "]", "]", ")", "const", ";",
            "}",
        ]);
        let b_off = toks.iter().find(|t| t.spelling == "borrow").unwrap().start_offset;
        let o_off = toks.iter().find(|t| t.spelling == "other").unwrap().start_offset;
        assert!(method_tokens_have_lifetimebound(&[], &toks, "borrow", b_off));
        assert!(!method_tokens_have_lifetimebound(&[], &toks, "other", o_off));
    }
}
