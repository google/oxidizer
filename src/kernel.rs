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

use std::collections::HashSet;

use clang_sys::{Cursor, CursorKind as K, Type, TypeKind as TK};

use crate::analyzer::{self, AnalyzedFunc};
use crate::config;

/// True only when the active profile is explicitly `AnalysisProfile::LinuxKernel`.
/// Plain C files (`AnalysisProfile::C`) do NOT inherit kernel waivers.
pub fn is_kernel_mode() -> bool {
    config::active_profile().is_linux_kernel()
}

/// True for both plain C and Linux kernel C translation units.
pub fn is_c_mode() -> bool {
    config::active_profile().is_c_language()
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

/// Under the `LinuxKernel` profile, subsystem state lives in file-scope or
/// exported globals (`DEFINE_MUTEX`, slab caches, `jiffies`, `init_net`,
/// per-CPU slots, `WARN_ON_ONCE` guards, lockdep keys, tracepoints).
/// Under plain `C`, mutable globals remain rejected (fail-closed).
pub fn is_safe_static_var(_v: Cursor<'_>) -> bool {
    is_kernel_mode()
}

/// Collects `static inline` `FUNCTION_DECL` definitions from included headers
/// that are transitively called by `funcs` so `compute_tu_effects` can derive
/// their call-inertness and parameter-escape flags directly from their ASTs.
pub fn collect_reachable_header_inlines<'tu>(
    funcs: &[AnalyzedFunc<'tu>],
) -> Vec<AnalyzedFunc<'tu>> {
    if !is_c_mode() {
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

fn is_unlink_call_name(name: &str) -> bool {
    matches!(
        name,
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
            | "del_timer"
            | "del_timer_sync"
            | "timer_delete"
            | "timer_delete_sync"
            | "timer_shutdown_sync"
    )
}

fn cursor_contains_key(root: Cursor<'_>, target: clang_sys::CursorKey) -> bool {
    root.key() == target || root.children().into_iter().any(|ch| cursor_contains_key(ch, target))
}

fn find_cursor_path<'tu>(
    root: Cursor<'tu>,
    target: clang_sys::CursorKey,
    path: &mut Vec<Cursor<'tu>>,
) -> bool {
    path.push(root);
    if root.key() == target {
        return true;
    }
    for ch in root.children() {
        if find_cursor_path(ch, target, path) {
            return true;
        }
    }
    path.pop();
    false
}

fn call_mentions_usr(call: Cursor<'_>, target_usr: &str) -> bool {
    call.walk().into_iter().any(|sub| {
        sub.kind() == K::DECL_REF_EXPR && sub.referenced().is_some_and(|r| r.usr() == target_usr)
    })
}

fn stmt_always_exits(stmt: Cursor<'_>) -> bool {
    match stmt.kind() {
        K::RETURN_STMT | K::GOTO_STMT => true,
        K::COMPOUND_STMT => stmt.children().last().is_some_and(|last| stmt_always_exits(*last)),
        K::IF_STMT => {
            let ch = stmt.children();
            ch.len() >= 3 && stmt_always_exits(ch[1]) && stmt_always_exits(ch[2])
        }
        K::LABEL_STMT => stmt.children().into_iter().any(stmt_always_exits),
        _ => false,
    }
}

/// Counts ref-acquire calls on `target_usr` that execute unconditionally when
/// control passes through `stmt` (i.e., skipping conditional branches, loops,
/// and short-circuiting RHS expressions, while recognizing the idiomatic guard
/// `if (!refcount_inc_not_zero(...)) return;`).
fn count_unconditional_acquires_in_stmt(stmt: Cursor<'_>, target_usr: &str) -> usize {
    match stmt.kind() {
        K::IF_STMT => {
            let ch = stmt.children();
            // `if (!ref_acquire(x)) return/goto;` acquires a reference along the
            // fallthrough path.
            if ch.len() == 2 && stmt_always_exits(ch[1]) {
                let cond = analyzer::strip_implicit(ch[0]);
                if cond.kind() == K::UNARY_OPERATOR {
                    let inner_ch = cond.children();
                    if inner_ch.len() == 1 {
                        return count_unconditional_acquires_in_expr(inner_ch[0], target_usr);
                    }
                }
            }
            0
        }
        K::SWITCH_STMT | K::WHILE_STMT | K::FOR_STMT | K::DO_STMT => 0,
        K::COMPOUND_STMT => {
            let ch = stmt.children();
            if ch.iter().any(|c| c.kind() == K::LABEL_STMT) {
                return 0;
            }
            ch.into_iter().map(|c| count_unconditional_acquires_in_stmt(c, target_usr)).sum()
        }
        K::LABEL_STMT => 0,
        _ => count_unconditional_acquires_in_expr(stmt, target_usr),
    }
}

fn count_unconditional_acquires_in_expr(expr: Cursor<'_>, target_usr: &str) -> usize {
    let clean = analyzer::strip_implicit(expr);
    match clean.kind() {
        K::CALL_EXPR => {
            let own = usize::from(
                clean
                    .referenced()
                    .is_some_and(|r| is_ref_acquire_call(&r.spelling()))
                    && call_mentions_usr(clean, target_usr),
            );
            let from_args: usize = analyzer::call_args(clean)
                .into_iter()
                .map(|a| count_unconditional_acquires_in_expr(a, target_usr))
                .sum();
            own + from_args
        }
        K::CONDITIONAL_OPERATOR => {
            clean.children().first().map_or(0, |c| count_unconditional_acquires_in_expr(*c, target_usr))
        }
        K::BINARY_OPERATOR => {
            let ch = clean.children();
            let op = clean.binary_operator_spelling();
            if matches!(op.as_str(), "&&" | "||") {
                ch.first().map_or(0, |lhs| count_unconditional_acquires_in_expr(*lhs, target_usr))
            } else {
                ch.into_iter().map(|c| count_unconditional_acquires_in_expr(c, target_usr)).sum()
            }
        }
        K::IF_STMT | K::SWITCH_STMT | K::WHILE_STMT | K::FOR_STMT | K::DO_STMT | K::LAMBDA_EXPR => 0,
        _ => clean.children().into_iter().map(|c| count_unconditional_acquires_in_expr(c, target_usr)).sum(),
    }
}

fn stmt_has_label(stmt: Cursor<'_>) -> bool {
    stmt.walk().into_iter().any(|n| n.kind() == K::LABEL_STMT)
}

fn is_ref_put_on_usr(call: Cursor<'_>, target_usr: &str) -> bool {
    if call.kind() != K::CALL_EXPR {
        return false;
    }
    let Some(callee) = call.referenced() else {
        return false;
    };
    let Some((arg_idx, unconditional)) = dealloc_arg_index(&callee.spelling()) else {
        return false;
    };
    if unconditional {
        return false;
    }
    let args = analyzer::call_args(call);
    let Some(&arg) = args.get(arg_idx) else {
        return false;
    };
    let arg_clean = peel_c_arg(arg);
    arg_clean.kind() == K::DECL_REF_EXPR
        && arg_clean.referenced().is_some_and(|r| r.usr() == target_usr)
}

/// Counts non-exiting prior ref-puts on `target_usr` that may have executed on
/// a path reaching `put_call`, ignoring puts inside early-return branches such
/// as `if (err) { sock_put(sk); return; }`.
fn count_may_precede_puts_in_stmt(stmt: Cursor<'_>, target_usr: &str, put_key: clang_sys::CursorKey) -> usize {
    if stmt_always_exits(stmt) && !cursor_contains_key(stmt, put_key) {
        return 0;
    }
    match stmt.kind() {
        K::CALL_EXPR => {
            if stmt.key() == put_key {
                return 0;
            }
            usize::from(is_ref_put_on_usr(stmt, target_usr))
        }
        K::IF_STMT => {
            let ch = stmt.children();
            let cond_puts = ch.first().map_or(0, |c| count_may_precede_puts_in_stmt(*c, target_usr, put_key));
            let then_puts = ch.get(1).map_or(0, |c| count_may_precede_puts_in_stmt(*c, target_usr, put_key));
            let else_puts = ch.get(2).map_or(0, |c| count_may_precede_puts_in_stmt(*c, target_usr, put_key));
            // On any single path, at most one of then/else executes.
            cond_puts + then_puts.max(else_puts)
        }
        _ => stmt
            .children()
            .into_iter()
            .map(|c| count_may_precede_puts_in_stmt(c, target_usr, put_key))
            .sum(),
    }
}

/// Returns true only when `put_call` is strictly dominated by more unconditional
/// ref-acquires on `target_usr` than the maximum number of prior ref-puts on
/// any path reaching `put_call` (with no intervening `goto` label that could
/// skip an acquire).
fn put_is_balanced_by_dominating_acquire(
    fn_cursor: Cursor<'_>,
    put_call: Cursor<'_>,
    target_usr: &str,
) -> bool {
    let mut path = Vec::new();
    if !find_cursor_path(fn_cursor, put_call.key(), &mut path) {
        return false;
    }
    let mut dominating_acquires = 0usize;
    let mut prior_puts = 0usize;
    for win in path.windows(2) {
        let parent = win[0];
        let child_on_path = win[1];
        if parent.kind() != K::COMPOUND_STMT {
            continue;
        }
        let stmts = parent.children();
        let Some(pos) = stmts.iter().position(|s| s.key() == child_on_path.key()) else {
            continue;
        };
        // Any `LABEL_STMT` between a prior statement and `pos` means a `goto`
        // could jump past the prior statement and reach `put_call` without
        // executing that acquire.
        let mut label_seen_after = stmt_has_label(stmts[pos]);
        for s in stmts[..pos].iter().rev() {
            prior_puts += count_may_precede_puts_in_stmt(*s, target_usr, put_call.key());
            if !label_seen_after {
                dominating_acquires += count_unconditional_acquires_in_stmt(*s, target_usr);
            }
            if stmt_has_label(*s) {
                label_seen_after = true;
            }
        }
    }
    dominating_acquires > prior_puts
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
    if !unconditional && put_is_balanced_by_dominating_acquire(fn_cursor, clean, target_usr) {
        return false;
    }
    true
}

/// Whether any call in `fn_cursor` deallocates `target_usr`, so a `const T*`
/// binding passed to `kfree` is typed as move-only `CppMut` rather than `Copy`
/// `CppPtr`.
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
/// call (registering a timer, work item, RCU callback, wait-queue entry, or
/// intrusive list node).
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
            | "timer_setup"
            | "init_timer_key"
            | "kthread_create_on_node"
            | "kthread_run"
            | "list_add"
            | "list_add_tail"
            | "list_add_rcu"
            | "list_add_tail_rcu"
            | "hlist_add_head"
            | "hlist_add_head_rcu"
            | "add_wait_queue"
            | "add_wait_queue_exclusive"
            | "prepare_to_wait"
            | "prepare_to_wait_exclusive"
            | "netif_napi_add"
    )
}

fn stmt_unconditionally_unlinks(stmt: Cursor<'_>, local_usr: &str) -> bool {
    match stmt.kind() {
        K::CALL_EXPR => {
            stmt.referenced().is_some_and(|r| is_unlink_call_name(&r.spelling()))
                && call_mentions_usr(stmt, local_usr)
        }
        K::LABEL_STMT => stmt.children().into_iter().any(|c| stmt_unconditionally_unlinks(c, local_usr)),
        K::COMPOUND_STMT => stmt.children().into_iter().any(|c| stmt_unconditionally_unlinks(c, local_usr)),
        K::IF_STMT | K::SWITCH_STMT | K::WHILE_STMT | K::FOR_STMT | K::DO_STMT => false,
        _ => stmt.children().into_iter().any(|c| stmt_unconditionally_unlinks(c, local_usr)),
    }
}

fn collect_label_names(stmt: Cursor<'_>, out: &mut HashSet<String>) {
    for n in stmt.walk() {
        if n.kind() == K::LABEL_STMT {
            let name = n.spelling();
            if !name.is_empty() {
                out.insert(name);
            }
        }
    }
}

/// Checks whether `stmt` contains a control-flow exit that can bypass a
/// subsequent statement in the same enclosing block (`return`, an unenclosed
/// `break`/`continue`, or a `goto` whose target label is not in `allowed_labels`).
fn stmt_can_bypass_following(
    stmt: Cursor<'_>,
    loop_or_switch_depth: usize,
    allowed_labels: &HashSet<String>,
) -> bool {
    match stmt.kind() {
        K::RETURN_STMT => true,
        K::BREAK_STMT => loop_or_switch_depth == 0,
        K::CONTINUE_STMT => loop_or_switch_depth == 0,
        K::GOTO_STMT => {
            let target = stmt.referenced().map(|r| r.spelling()).unwrap_or_else(|| stmt.spelling());
            target.is_empty() || !allowed_labels.contains(&target)
        }
        K::FOR_STMT | K::WHILE_STMT | K::DO_STMT | K::SWITCH_STMT => stmt
            .children()
            .into_iter()
            .any(|c| stmt_can_bypass_following(c, loop_or_switch_depth + 1, allowed_labels)),
        _ => stmt
            .children()
            .into_iter()
            .any(|c| stmt_can_bypass_following(c, loop_or_switch_depth, allowed_labels)),
    }
}

/// Whether `fn_cursor` unconditionally removes a stack list/wait/timer node
/// after `add_call` on every exit path from `add_call`'s enclosing block,
/// making a temporary `list_add(&local, ...)` + `list_del(&local)` pair
/// call-scoped.
pub fn body_unlinks_local(fn_cursor: Cursor<'_>, add_call: Cursor<'_>, local_usr: &str) -> bool {
    let mut path = Vec::new();
    if !find_cursor_path(fn_cursor, add_call.key(), &mut path) {
        return false;
    }
    // Check from innermost enclosing `COMPOUND_STMT` outward.
    for win in path.windows(2).rev() {
        let parent = win[0];
        let child_on_path = win[1];
        if parent.kind() != K::COMPOUND_STMT {
            continue;
        }
        let stmts = parent.children();
        let Some(pos) = stmts.iter().position(|s| s.key() == child_on_path.key()) else {
            continue;
        };
        let Some(unlink_offset) = stmts[pos + 1..]
            .iter()
            .position(|s| stmt_unconditionally_unlinks(*s, local_usr))
        else {
            continue;
        };
        let unlink_pos = pos + 1 + unlink_offset;
        // Labels defined inside `(pos + 1)..=unlink_pos` still fall through to
        // (or land on) the unconditional unlink statement.
        let mut allowed_labels = HashSet::new();
        for s in &stmts[pos + 1..=unlink_pos] {
            collect_label_names(*s, &mut allowed_labels);
        }
        // Reject if any statement in `pos..unlink_pos` can exit early and skip
        // the unlink.
        let can_bypass = stmts[pos..unlink_pos]
            .iter()
            .any(|s| stmt_can_bypass_following(*s, 0, &allowed_labels));
        if !can_bypass {
            return true;
        }
    }
    false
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
