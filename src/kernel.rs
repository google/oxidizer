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

//! C and Linux kernel analysis and translation rules.

use std::cell::Cell;
use std::collections::HashSet;
use std::path::Path;

use clang_sys::{Cursor, CursorKind as K, Type, TypeKind as TK};

use crate::analyzer::{self, AnalyzedFunc};

thread_local! {
    static KERNEL_MODE: Cell<bool> = const { Cell::new(false) };
}

pub fn set_kernel_mode(enabled: bool) {
    KERNEL_MODE.with(|m| m.set(enabled));
}

pub fn is_kernel_mode() -> bool {
    KERNEL_MODE.with(|m| m.get())
}

pub fn is_c_or_kernel_path(abs_path: &str) -> bool {
    abs_path.ends_with(".c")
}

pub fn is_c_or_kernel_flags(raw_flags: &[String]) -> bool {
    let mut i = 0;
    while i < raw_flags.len() {
        let a = raw_flags[i].as_str();
        if a == "-D__KERNEL__" || a == "-D__ANDROID_COMMON_KERNEL__" {
            return true;
        }
        if a == "-x" && raw_flags.get(i + 1).is_some_and(|v| v == "c") {
            return true;
        }
        if let Some(std_val) = a.strip_prefix("-std=") {
            if std_val.starts_with("gnu89")
                || std_val.starts_with("gnu99")
                || std_val.starts_with("gnu11")
                || std_val.starts_with("gnu17")
                || std_val.starts_with("gnu23")
                || std_val.starts_with("c89")
                || std_val.starts_with("c99")
                || std_val.starts_with("c11")
                || std_val.starts_with("c17")
                || std_val.starts_with("c23")
            {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub const KERNEL_CONTRACT_HEADERS: &[&str] = &[
    "../../tools/oxidizable/oxid_kernel_contracts.h",
    "tools/oxidizable/oxid_kernel_contracts.h",
];

pub fn inject_contract_header(out: &mut Vec<String>) {
    for cand in KERNEL_CONTRACT_HEADERS {
        if Path::new(cand).exists() {
            out.push("-include".to_string());
            out.push((*cand).to_string());
            break;
        }
    }
}

pub fn is_atomic_type(t: Type<'_>) -> bool {
    if !is_kernel_mode() {
        return false;
    }
    let sp = t.spelling();
    let csp = t.canonical().spelling();
    for s in [sp.as_str(), csp.as_str()] {
        let clean = s
            .trim_start_matches("const ")
            .trim_start_matches("volatile ")
            .trim_start_matches("struct ")
            .trim();
        if matches!(
            clean,
            "atomic_t"
                | "atomic64_t"
                | "atomic_long_t"
                | "refcount_t"
                | "refcount_struct"
                | "static_key"
                | "static_key_true"
                | "static_key_false"
                | "jump_entry"
                | "lock_class_key"
                | "ratelimit_state"
                | "_ddebug"
                | "tracepoint"
                | "percpu_ref"
        ) {
            return true;
        }
    }
    false
}

pub fn is_sync_primitive_type(t: Type<'_>) -> bool {
    if !is_kernel_mode() {
        return false;
    }
    let sp = t.spelling();
    let csp = t.canonical().spelling();
    for s in [sp.as_str(), csp.as_str()] {
        let clean = s
            .trim_start_matches("const ")
            .trim_start_matches("volatile ")
            .trim_start_matches("struct ")
            .trim();
        if matches!(
            clean,
            "spinlock_t"
                | "raw_spinlock_t"
                | "rwlock_t"
                | "seqlock_t"
                | "spinlock"
                | "raw_spinlock"
                | "mutex"
                | "rw_semaphore"
                | "completion"
                | "wait_queue_head_t"
                | "wait_queue_head"
        ) {
            return true;
        }
    }
    false
}

/// In C / Linux kernel translation units, subsystem state lives in file-scope
/// or exported globals (`DEFINE_MUTEX`, slab caches, `jiffies`, `init_net`,
/// per-CPU slots, `WARN_ON_ONCE` guards, lockdep keys, tracepoints) rather than
/// C++ class instances. Treating these as safe static storage lets the shadow
/// model verify pointer lifetimes, deallocations, and stack escapes inside the
/// function body while still rejecting any store of a stack address into a
/// static or global (`lhs_is_own_storage` remains false for statics).
pub fn is_safe_static_var(_v: Cursor<'_>) -> bool {
    is_kernel_mode()
}

/// Collects `static inline` `FUNCTION_DECL` definitions from included headers
/// that are transitively called by `funcs` so `compute_tu_effects` can derive
/// their call-inertness and parameter-escape flags directly from their ASTs.
pub fn collect_reachable_header_inlines<'tu>(
    funcs: &[AnalyzedFunc<'tu>],
) -> Vec<AnalyzedFunc<'tu>> {
    if !is_kernel_mode() {
        return Vec::new();
    }
    let mut seen_usrs: HashSet<String> = funcs.iter().map(|f| f.cursor.usr()).collect();
    let mut frontier: Vec<Cursor<'tu>> = funcs.iter().map(|f| f.cursor).collect();
    let mut out = Vec::new();
    for _depth in 0..3 {
        let mut next_frontier = Vec::new();
        for cur in frontier {
            for n in cur.walk() {
                if n.kind() != K::CALL_EXPR {
                    continue;
                }
                let Some(callee) = n.referenced() else {
                    continue;
                };
                if callee.kind() != K::FUNCTION_DECL {
                    continue;
                }
                let Some(def) = callee.definition() else {
                    continue;
                };
                let usr = def.usr();
                if usr.is_empty() || !seen_usrs.insert(usr) {
                    continue;
                }
                if !def.children().iter().any(|ch| ch.kind() == K::COMPOUND_STMT) {
                    continue;
                }
                out.push(AnalyzedFunc {
                    cursor: def,
                    qname: analyzer::qualified_name(def),
                    mutated_fields: HashSet::new(),
                    reassigned_fields: HashSet::new(),
                    unverified_rawptr_fields: HashSet::new(),
                    rawptr_field_basis: std::collections::HashMap::new(),
                });
                next_frontier.push(def);
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        frontier = next_frontier;
    }
    out
}

/// Returns `(arg_index, unconditional)` when `callee_name` is a kernel
/// deallocator or reference-dropping function.
pub fn dealloc_arg_index(callee_name: &str) -> Option<(usize, bool)> {
    match callee_name {
        "kfree"
        | "kvfree"
        | "vfree"
        | "kfree_sensitive"
        | "kfree_const"
        | "__kfree_skb"
        | "sk_free"
        | "__sk_free"
        | "free_netdev"
        | "free_percpu" => Some((0, true)),
        "kmem_cache_free" => Some((1, true)),
        "kfree_skb"
        | "kfree_skb_reason"
        | "__kfree_skb_reason"
        | "consume_skb"
        | "dev_kfree_skb"
        | "dev_kfree_skb_any"
        | "dev_kfree_skb_irq"
        | "sock_put"
        | "put_device"
        | "fput"
        | "iput"
        | "dput"
        | "path_put"
        | "folio_put"
        | "put_page" => Some((0, false)),
        _ => None,
    }
}

fn is_ref_acquire_call(callee_name: &str) -> bool {
    matches!(
        callee_name,
        "skb_get"
            | "skb_clone"
            | "sock_hold"
            | "__sock_hold"
            | "sk_net_refcnt_upgrade"
            | "get_device"
            | "get_file"
            | "get_file_rcu"
            | "get_file_active"
            | "ihold"
            | "igrab"
            | "dget"
            | "dget_parent"
            | "path_get"
            | "folio_get"
            | "get_page"
            | "try_get_page"
            | "refcount_inc"
            | "refcount_inc_not_zero"
            | "kref_get"
            | "kref_get_unless_zero"
            | "atomic_inc"
            | "atomic_inc_not_zero"
            | "atomic64_inc"
            | "atomic_long_inc"
    )
}

fn body_acquires_ref_on_usr(fn_cursor: Cursor<'_>, target_usr: &str) -> bool {
    fn_cursor.walk().into_iter().any(|n| {
        if n.kind() != K::CALL_EXPR {
            return false;
        }
        let Some(callee) = n.referenced() else {
            return false;
        };
        if !is_ref_acquire_call(&callee.spelling()) {
            return false;
        }
        n.walk().into_iter().any(|sub| {
            sub.kind() == K::DECL_REF_EXPR
                && sub.referenced().is_some_and(|r| r.usr() == target_usr)
        })
    })
}

fn peel_c_arg(mut c: Cursor<'_>) -> Cursor<'_> {
    loop {
        c = analyzer::strip_implicit(c);
        if c.kind() == K::CSTYLE_CAST_EXPR {
            let ch: Vec<_> = c
                .children()
                .into_iter()
                .filter(|x| !matches!(x.kind(), K::TYPE_REF | K::TEMPLATE_REF | K::NAMESPACE_REF))
                .collect();
            if ch.len() == 1 {
                c = ch[0];
                continue;
            }
        }
        return c;
    }
}

/// Whether `expr` is a direct call to a kernel deallocation or reference-put
/// function that consumes `target_usr`.
pub fn expr_deallocates_usr(fn_cursor: Cursor<'_>, expr: Cursor<'_>, target_usr: &str) -> bool {
    if !is_kernel_mode() || target_usr.is_empty() {
        return false;
    }
    let clean = analyzer::strip_implicit(expr);
    if clean.kind() != K::CALL_EXPR {
        return false;
    }
    let Some(callee) = clean.referenced() else {
        return false;
    };
    let name = callee.spelling();
    let Some((arg_idx, unconditional)) = dealloc_arg_index(&name) else {
        return false;
    };
    let args = analyzer::call_args(clean);
    let Some(&arg) = args.get(arg_idx) else {
        return false;
    };
    let arg_clean = peel_c_arg(arg);
    if arg_clean.kind() != K::DECL_REF_EXPR {
        return false;
    }
    let Some(r) = arg_clean.referenced() else {
        return false;
    };
    if r.usr() != target_usr {
        return false;
    }
    if !unconditional && body_acquires_ref_on_usr(fn_cursor, target_usr) {
        return false;
    }
    true
}

/// Whether any top-level call in `fn_cursor` deallocates `target_usr`, so a
/// `const T*` binding passed to `kfree` is typed as move-only `CppMut` rather
/// than `Copy` `CppPtr`.
pub fn fn_deallocates_usr(fn_cursor: Cursor<'_>, target_usr: &str) -> bool {
    if !is_kernel_mode() || target_usr.is_empty() {
        return false;
    }
    fn_cursor
        .walk()
        .into_iter()
        .any(|n| n.kind() == K::CALL_EXPR && expr_deallocates_usr(fn_cursor, n, target_usr))
}

/// Whether an external kernel function retains its pointer argument beyond the
/// call (for example, registering a timer, work item, or RCU callback).
pub fn external_callee_retains_arg(callee: Cursor<'_>) -> bool {
    let name = callee.spelling();
    matches!(
        name.as_str(),
        "call_rcu"
            | "call_rcu_hurry"
            | "call_srcu"
            | "queue_work"
            | "queue_work_on"
            | "queue_delayed_work"
            | "queue_delayed_work_on"
            | "mod_delayed_work"
            | "mod_delayed_work_on"
            | "schedule_work"
            | "schedule_work_on"
            | "schedule_delayed_work"
            | "add_timer"
            | "add_timer_on"
            | "mod_timer"
            | "mod_timer_pending"
            | "kthread_create_on_node"
            | "kthread_run"
    )
}

/// Whether `fn_cursor` removes a stack list/wait node before returning, making
/// a temporary `list_add(&local, ...)` + `list_del(&local)` pair call-scoped.
pub fn body_unlinks_local(fn_cursor: Cursor<'_>, local_usr: &str) -> bool {
    fn_cursor.walk().into_iter().any(|n| {
        if n.kind() != K::CALL_EXPR {
            return false;
        }
        let Some(callee) = n.referenced() else {
            return false;
        };
        let name = callee.spelling();
        if !matches!(
            name.as_str(),
            "list_del"
                | "list_del_init"
                | "list_del_rcu"
                | "__list_del_entry"
                | "hlist_del"
                | "hlist_del_init"
                | "hlist_del_rcu"
                | "finish_wait"
                | "remove_wait_queue"
                | "__remove_wait_queue"
        ) {
            return false;
        }
        n.walk().into_iter().any(|sub| {
            sub.kind() == K::DECL_REF_EXPR && sub.referenced().is_some_and(|r| r.usr() == local_usr)
        })
    })
}

/// Whether `expr` loads a pointer stored inside a struct field (`p->next`) or
/// returns a newly resolved pointer from a call/statement-expression rather
/// than taking the address of a sub-object embedded inside `p` (`&p->member`).
pub fn is_independent_ptr_load(expr: Cursor<'_>) -> bool {
    if !is_kernel_mode() {
        return false;
    }
    let clean = peel_c_arg(expr);
    match clean.kind() {
        K::MEMBER_REF_EXPR => clean
            .referenced()
            .is_some_and(|f| f.kind() == K::FIELD_DECL && f.ty().canonical().kind() == TK::POINTER),
        K::CALL_EXPR | K::STMT_EXPR => clean.ty().canonical().kind() == TK::POINTER,
        _ => false,
    }
}
