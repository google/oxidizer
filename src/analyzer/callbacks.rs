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


//! Callback contract bounds, hand-off/sink classification, and value/capture
//! composability helpers.

use super::*;

/// Attributes a structured requirement record (a JSON object) to the
/// current function; `FunctionReport::requirements` lists them.
pub fn note_record(json: String) {
    note_assumption(format!("record:{json}"));
}

/// A JSON object describing one requirement: `subject` is `parameter`
/// (a callback parameter of this function), `hand_off` (a bind this body
/// handed to `callee`) or `producer`; `basis` is `declaration`, `body` or
/// `default`; `status` is `holds` (the body meets its declaration),
/// `mismatch`, `checked` (the hand-off check is in this verdict) or
/// `obligation` (left to the caller or producer).
pub fn requirement_record(
    subject: &str,
    name: &str,
    usr: &str,
    param_index: Option<usize>,
    req: &Requirement,
    basis: &str,
    status: &str,
) -> String {
    requirement_record_admitting(subject, name, usr, param_index, req, basis, status, &[])
}

/// `requirement_record` for a parameter that admits a weaker check under
/// a context: `admits` lists the contexts (`origin_post` for a
/// `rust::runs_on_target_sequence` parameter, `origin_reply` for a
/// `rust::reply_on_origin` one). A hand-off record states the `context`
/// it was checked under and the bounds that context `waived`; the linker
/// compares the two.
pub fn requirement_record_admitting(
    subject: &str,
    name: &str,
    usr: &str,
    param_index: Option<usize>,
    req: &Requirement,
    basis: &str,
    status: &str,
    admits: &[&str],
) -> String {
    let idx = param_index.map_or("null".to_string(), |i| i.to_string());
    let recv: Vec<String> = req.receivers.iter().map(|r| format!("\"{}\"", json_escape(r))).collect();
    let admits: Vec<String> = admits.iter().map(|a| format!("\"{a}\"")).collect();
    format!(
        "{{\"subject\": \"{subject}\", \"name\": \"{}\", \"usr\": \"{}\", \"param_index\": {idx}, \"bounds\": \"{}\", \"call_bounded\": {}, \"receivers\": [{}], \"origin_reply\": {}, \"basis\": \"{basis}\", \"status\": \"{status}\", \"context\": {}, \"waived\": \"{}\", \"admits\": [{}]}}",
        json_escape(name),
        json_escape(usr),
        req.bounds.normalized(),
        req.call_bounded,
        recv.join(", "),
        req.origin_reply,
        req.context.map_or("null".to_string(), |c| format!("\"{c}\"")),
        req.waived.normalized(),
        admits.join(", "),
    )
}

pub(super) fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// The capture bounds a callee's declaration states for a by-value callback
/// parameter with `[[clang::annotate("rust::requires(<bounds>)")]]`: a
/// subset of `Send`, `Sync` and `'static`, joined by `+`. An empty list,
/// `requires()`, is the explicit statement that nothing is required and is
/// distinct from no annotation.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Bounds {
    pub send: bool,
    pub sync: bool,
    pub static_: bool,
}

impl Bounds {
    /// Canonical spelling: `Send + Sync + 'static` in that order, or empty.
    pub fn normalized(&self) -> String {
        let mut parts = Vec::new();
        if self.send {
            parts.push("Send");
        }
        if self.sync {
            parts.push("Sync");
        }
        if self.static_ {
            parts.push("'static");
        }
        parts.join(" + ")
    }

    /// The `oxid_runtime` identity function whose generic bound is this set.
    pub fn check_fn(&self) -> &'static str {
        match (self.send, self.sync, self.static_) {
            (false, false, false) => "require_declared_none",
            (true, false, false) => "require_declared_send",
            (false, true, false) => "require_declared_sync",
            (false, false, true) => "require_declared_static",
            (true, true, false) => "require_declared_send_sync",
            (true, false, true) => "require_declared_send_static",
            (false, true, true) => "require_declared_sync_static",
            (true, true, true) => "require_declared_send_sync_static",
        }
    }

    pub fn union(self, other: Bounds) -> Bounds {
        Bounds {
            send: self.send || other.send,
            sync: self.sync || other.sync,
            static_: self.static_ || other.static_,
        }
    }

    pub fn intersection(self, other: Bounds) -> Bounds {
        Bounds {
            send: self.send && other.send,
            sync: self.sync && other.sync,
            static_: self.static_ && other.static_,
        }
    }

    /// Whether every bound here is also in `other`.
    pub fn subset_of(self, other: Bounds) -> bool {
        (!self.send || other.send) && (!self.sync || other.sync) && (!self.static_ || other.static_)
    }

    /// What a caller checks for a callback parameter without any
    /// declaration: the hand-off to code the TU does not define.
    pub const DEFAULT: Bounds = Bounds { send: true, sync: false, static_: true };
}

/// What callers through one base of a virtual method rely on for a
/// callback parameter: the `rust::requires` of the nearest base that
/// declares one along that override chain, or `Bounds::DEFAULT` at a root
/// without one. An override may require no more than this.
pub struct BaseContract {
    pub qname: String,
    pub usr: String,
    pub bounds: Bounds,
    pub declared: bool,
}

pub fn base_contracts(method: Cursor<'_>, i: usize) -> Result<Vec<BaseContract>, String> {
    let mut out = Vec::new();
    for base in method.overridden_methods() {
        let Some(&p) = base.arguments().get(i) else { continue };
        if let Some(bounds) = param_requires(p)? {
            out.push(BaseContract { qname: qualified_name(base), usr: base.usr(), bounds, declared: true });
            continue;
        }
        let inherited = base_contracts(base, i)?;
        if inherited.is_empty() {
            out.push(BaseContract {
                qname: qualified_name(base),
                usr: base.usr(),
                bounds: Bounds::DEFAULT,
                declared: false,
            });
        } else {
            out.extend(inherited);
        }
    }
    Ok(out)
}

/// The guarantee a function declares for the callback it returns:
/// `rust::returns(<bounds>)` (`rust::returns_send_callback` is
/// `returns(Send + 'static)`). A virtual method without one inherits the
/// union of what its bases declare, since a caller through any base relies
/// on that base's; one that declares less than a base is an error, as its
/// callers through the base would be misled. The body's returns are
/// checked against this bound; a caller treats the result as providing
/// exactly it.
pub fn returns_contract(callee: Cursor<'_>) -> Result<Option<Bounds>, String> {
    let def = callee.definition().unwrap_or(callee);
    let mut own: Option<Bounds> = None;
    for a in decl_annotations(def).into_iter().chain(decl_annotations(callee)) {
        let b = if a == "rust::returns_send_callback" {
            Bounds { send: true, static_: true, ..Bounds::default() }
        } else if let Some(rest) = a.strip_prefix("rust::returns") {
            let inner = rest
                .trim()
                .strip_prefix('(')
                .and_then(|r| r.strip_suffix(')'))
                .ok_or_else(|| format!("malformed `{a}` on `{}`", qualified_name(callee)))?;
            parse_requires(inner).map_err(|e| format!("{e} on `{}`", qualified_name(callee)))?
        } else {
            continue;
        };
        match own {
            Some(prev) if prev != b => {
                return Err(format!(
                    "conflicting returns on `{}`: `{}` and `{}`",
                    qualified_name(callee),
                    prev.normalized(),
                    b.normalized()
                ))
            }
            _ => own = Some(b),
        }
    }
    let mut inherited: Option<Bounds> = None;
    for base in callee.overridden_methods() {
        if let Some(b) = returns_contract(base)? {
            inherited = Some(inherited.map_or(b, |i| i.union(b)));
        }
    }
    if let Some(o) = own {
        // The declaration goes on a function returning a callback by value;
        // this version covers `'static` callbacks only, a borrowed result
        // would need a lifetime the bound grammar does not spell.
        let ret = callee.result_type();
        let by_value = !matches!(ret.canonical().kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER);
        if !by_value || !type_has_attr(ret, "rust::fn_mut") {
            return Err(format!(
                "`rust::returns` on `{}`, which does not return a callback by value",
                qualified_name(callee)
            ));
        }
        if !o.static_ {
            return Err(format!("`rust::returns({})` on `{}` must include `'static`", o.normalized(), qualified_name(callee)));
        }
    }
    let found = match (own, inherited) {
        (Some(o), Some(i)) if !i.subset_of(o) => {
            return Err(format!(
                "override `{}` returns `{}`, less than a base promises (`{}`)",
                qualified_name(callee),
                o.normalized(),
                i.normalized()
            ))
        }
        (Some(o), _) => Some(o),
        (None, i) => i,
    };
    if let Some(b) = found {
        note_assumption(format!("contract:rust::returns({})", b.normalized()));
    }
    Ok(found)
}

/// The bound a caller through `callee`'s static type checks for its
/// parameter `i`: the parameter's own `rust::requires`, else for a
/// virtual method the intersection of what its bases allow (the most an
/// override may require), when at least one base declares a bound.
pub fn effective_param_requires(callee: Cursor<'_>, i: usize) -> Result<Option<Bounds>, String> {
    let Some(&p) = callee.arguments().get(i) else { return Ok(None) };
    if let Some(b) = param_requires(p)? {
        return Ok(Some(b));
    }
    if !callee.is_virtual_method() {
        return Ok(None);
    }
    let bases = base_contracts(callee, i)?;
    if !bases.iter().any(|b| b.declared) {
        return Ok(None);
    }
    Ok(Some(bases.iter().fold(Bounds { send: true, sync: true, static_: true }, |acc, b| acc.intersection(b.bounds))))
}

/// Parses the text inside `rust::requires(` `)`. The grammar is
/// `bound ("+" bound)*` over `Send`, `Sync` and `'static`, with ASCII
/// whitespace around tokens; anything else (a lowercase name, `static`
/// without the quote, a duplicate, a trailing `+`, a comma) is an error
/// naming the offending text, so that a misspelt contract never reads as
/// a weaker one.
pub fn parse_requires(text: &str) -> Result<Bounds, String> {
    let body = text.trim();
    if body.is_empty() {
        return Ok(Bounds::default());
    }
    let mut b = Bounds::default();
    for raw in body.split('+') {
        let tok = raw.trim();
        let slot = match tok {
            "Send" => &mut b.send,
            "Sync" => &mut b.sync,
            "'static" => &mut b.static_,
            "" => return Err(format!("empty bound in `{text}`")),
            other => return Err(format!("unknown bound `{other}` in `{text}`")),
        };
        if *slot {
            return Err(format!("duplicate bound `{tok}` in `{text}`"));
        }
        *slot = true;
    }
    Ok(b)
}

/// The `rust::requires` contract on `param`, if any. Several annotations
/// with the same normalized bounds are one contract; different ones are a
/// conflict. A `rust::requires` next to an older callback contract on the
/// same parameter is accepted only when both say the same thing
/// (`reply_on_origin` with `'static`, `noescape` / `runs_on_caller` with a
/// set that has no `'static`); `scoped_to_receiver` carries a receiver
/// lifetime no bound set expresses.
pub fn param_requires(param: Cursor<'_>) -> Result<Option<Bounds>, String> {
    let mut found: Option<Bounds> = None;
    for a in decl_annotations(param) {
        let Some(rest) = a.strip_prefix("rust::requires") else {
            continue;
        };
        let inner = rest
            .trim()
            .strip_prefix('(')
            .and_then(|r| r.strip_suffix(')'))
            .ok_or_else(|| format!("malformed `{a}` on parameter `{}`", param.spelling()))?;
        let b = parse_requires(inner).map_err(|e| format!("{e} on parameter `{}`", param.spelling()))?;
        match found {
            Some(prev) if prev != b => {
                return Err(format!(
                    "conflicting requires on parameter `{}`: `{}` and `{}`",
                    param.spelling(),
                    prev.normalized(),
                    b.normalized()
                ));
            }
            _ => found = Some(b),
        }
    }
    let Some(b) = found else {
        return Ok(None);
    };
    note_assumption(format!("contract:rust::requires({})", b.normalized()));
    let has = |attr: &str| decl_annotations(param).iter().any(|x| x == attr);
    let conflict = (has("rust::reply_on_origin") && b != Bounds { static_: true, ..Bounds::default() })
        || ((has("rust::runs_on_caller") || has("rust::noescape") || has("clang::noescape") || has("noescape"))
            && b.static_)
        || has("rust::scoped_to_receiver");
    if conflict {
        return Err(format!(
            "requires(`{}`) conflicts with another callback contract on parameter `{}`",
            b.normalized(),
            param.spelling()
        ));
    }
    Ok(Some(b))
}

/// A `rust::requires` contract belongs on a by-value callback parameter
/// (`rust::fn_mut`, neither a reference nor a view). Anywhere else on a
/// callee's parameters it is an error rather than a contract silently
/// read as the unannotated default.
pub fn check_requires_placement(callee: Cursor<'_>) -> Result<(), String> {
    for p in callee.arguments() {
        if !decl_annotations(p).iter().any(|a| a.starts_with("rust::requires")) {
            continue;
        }
        let ct = p.ty().canonical();
        let by_value_callback = !matches!(ct.kind(), TK::LVALUEREFERENCE | TK::RVALUEREFERENCE | TK::POINTER)
            && type_has_attr(p.ty(), "rust::fn_mut")
            && !is_pointer_like(p.ty());
        if !by_value_callback {
            return Err(format!(
                "rust::requires on `{}` of `{}`, which is not a by-value callback parameter",
                p.spelling(),
                qualified_name(callee)
            ));
        }
        param_requires(p)?;
    }
    Ok(())
}

/// What a hand-off requires of the callback's captures. Each variant
/// names its consumer for diagnostics.
#[derive(Clone)]
#[allow(dead_code)]
pub enum HandOff<'tu> {
    /// Reaches code the TU does not define with no retention contract: may
    /// run or be dropped on any thread at any later time (`Send + 'static`).
    Escapes(String),
    /// Argument of a parameter with a retention-only contract
    /// (`noescape`): run or dropped before the call returns, on a thread
    /// the contract does not name (`Send`, the frame may be borrowed).
    Call(String),
    /// Argument of a `rust::scoped_to_receiver` parameter whose receiver
    /// is a `rust::join_on_drop` local: run before that local is
    /// destroyed (`Send`, borrows must outlive the local).
    Scoped { consumer: String, receiver: Cursor<'tu> },
    /// Argument of a `rust::reply_on_origin` parameter: run or dropped on
    /// the calling sequence at a later time, only transported through
    /// other sequences (`'static`; `Send` is not required).
    OriginReply(String),
    /// Argument of a `rust::runs_on_target_sequence` parameter of a method
    /// called on the runner of the calling sequence (a `rust::current_sequence`
    /// getter's result): run or dropped on the calling sequence later, or
    /// dropped on it at once when the post is refused. `bounds` is the
    /// parameter's declaration without `Send` (`'static` when there is
    /// none): what the declaration asks beyond crossing threads stays;
    /// `waived` is what was taken out.
    OriginPost { consumer: String, bounds: Bounds, waived: Bounds },
    /// Argument of a parameter whose declaration states the complete
    /// capture bound with `rust::requires(...)`: exactly `bounds`, nothing
    /// implied. Without `'static` the callee consumes the value within
    /// the call, so the frame may be borrowed.
    Declared { consumer: String, bounds: Bounds },
    /// Stored in a field of `this` (directly, or into a container of
    /// callbacks held there): kept past the call, so `'static`; run or
    /// dropped by this object's own methods under the model's
    /// single-sequence assumption, so `Send` is not asked here. Where the
    /// field's own uses hand the value further is joined in separately
    /// (`TuEffects::callback_field_reqs`).
    Stored(String),
}

/// Whether parameter `p` is an owning `rust::fn_mut` callback slot (by value,
/// `const&`, or `&&`, excluding raw pointers, mutable lvalue references, and
/// non-owning pointer-like views such as `absl::FunctionRef`).
pub fn is_callback_slot_param(p: Cursor<'_>) -> bool {
    let ct = p.ty().canonical();
    if ct.kind() == TK::POINTER
        || (ct.kind() == TK::LVALUEREFERENCE && !ct.pointee().is_const_qualified())
    {
        return false;
    }
    let inner = strip_ref(p.ty());
    type_has_attr(inner, "rust::fn_mut") && !is_pointer_like(inner)
}

/// The indices of a function's owning `rust::fn_mut` callback parameters: the
/// slots of its callback contract (`oxidizer::contract_graph`).
pub fn callback_slots(f: Cursor<'_>) -> Vec<usize> {
    f.arguments()
        .iter()
        .enumerate()
        .filter(|(_, p)| is_callback_slot_param(**p))
        .map(|(i, _)| i)
        .collect()
}

/// What one hand-off, or the join of several, requires of a callback's
/// captures: the trait and lifetime bounds, whether every consumer keeps
/// the value no longer than its call, the `rust::join_on_drop` receivers
/// it must not outlive, and whether an origin-reply protocol is involved.
/// Nothing is collapsed to a rank: a join keeps every condition.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Requirement {
    pub bounds: Bounds,
    /// Every consumer consumes the value before its call returns.
    pub call_bounded: bool,
    /// USRs of the `rust::join_on_drop` locals the value must not outlive.
    pub receivers: BTreeSet<String>,
    /// A consumer runs and destroys the value on the calling sequence and
    /// only transports it in between (`rust::reply_on_origin`).
    pub origin_reply: bool,
    /// The context that let a consumer ask less than its declaration or
    /// the default (`origin_post`, `origin_reply`), and the bounds it
    /// waived; a caller's record carries both so that the callee's
    /// requirement can be compared under the same context.
    pub context: Option<&'static str>,
    pub waived: Bounds,
    /// At least one consumer stated its bound with `rust::requires`.
    pub declared: bool,
}

impl Requirement {
    /// The requirement of a single hand-off.
    pub fn of(h: &HandOff<'_>) -> Requirement {
        let mut r = Requirement::default();
        match h {
            HandOff::Escapes(_) => {
                r.bounds = Bounds { send: true, static_: true, ..Bounds::default() };
            }
            HandOff::Call(_) => {
                r.bounds = Bounds { send: true, ..Bounds::default() };
                r.call_bounded = true;
            }
            HandOff::Scoped { receiver, .. } => {
                r.bounds = Bounds { send: true, ..Bounds::default() };
                r.receivers.insert(receiver.usr());
            }
            HandOff::OriginReply(_) => {
                r.bounds = Bounds { static_: true, ..Bounds::default() };
                r.origin_reply = true;
                r.context = Some("origin_reply");
                r.waived = Bounds { send: true, ..Bounds::default() };
            }
            HandOff::OriginPost { bounds, waived, .. } => {
                r.bounds = *bounds;
                r.origin_reply = true;
                r.context = Some("origin_post");
                r.waived = *waived;
            }
            HandOff::Stored(_) => {
                r.bounds = Bounds { static_: true, ..Bounds::default() };
            }
            HandOff::Declared { bounds, .. } => {
                r.bounds = *bounds;
                r.call_bounded = !bounds.static_;
                r.declared = true;
            }
        }
        r
    }

    /// Both requirements at once: the union of the bounds and receivers,
    /// call-bounded only when both are.
    pub fn join(&self, o: &Requirement) -> Requirement {
        let bounds = self.bounds.union(o.bounds);
        let waived = self.waived.union(o.waived);
        Requirement {
            bounds,
            call_bounded: self.call_bounded && o.call_bounded,
            receivers: self.receivers.union(&o.receivers).cloned().collect(),
            origin_reply: self.origin_reply || o.origin_reply,
            context: self.context.or(o.context),
            // A bound another consumer requires is not waived.
            waived: Bounds {
                send: waived.send && !bounds.send,
                sync: waived.sync && !bounds.sync,
                static_: waived.static_ && !bounds.static_,
            },
            declared: self.declared || o.declared,
        }
    }

    /// The requirement a caller sees for a value it stored in a local, a
    /// field or a TU-local callee's parameter before the consumer: the
    /// storage loses the frame lifetime and the receiver identity, so a
    /// value that is kept past a call must be `Send + 'static` (an
    /// origin reply through storage included), and one that is not is
    /// call-bounded.
    pub fn via_storage(&self) -> Requirement {
        let mut r = self.clone();
        r.receivers.clear();
        r.origin_reply = false;
        r.context = None;
        r.waived = Bounds::default();
        if r.bounds.static_ {
            r.bounds.send = true;
            r.call_bounded = false;
        } else {
            r.call_bounded = true;
        }
        r
    }

    /// The requirement a caller sees for a value it forwards into a
    /// TU-local callee's parameter: the callee runs on the caller's
    /// sequence within the call, so the callee's own requirement carries
    /// over as it is, its `join_on_drop` receivers (locals of the callee,
    /// joined before it returns) becoming a call-bounded `Send` for the
    /// caller.
    pub fn via_param(&self) -> Requirement {
        let mut r = self.clone();
        if !r.receivers.is_empty() {
            r.receivers.clear();
            r.bounds.send = true;
            if !r.bounds.static_ {
                r.call_bounded = true;
            }
        }
        r
    }

    /// Whether `self` asks no more of the captures than `declared`, bound
    /// by bound. An origin reply asks `'static` of the captures and offers
    /// the origin sequence in return, so a `'static` declaration covers
    /// it; a `join_on_drop` receiver is a local of the body, joined before
    /// the body returns, so it asks nothing of the caller beyond `Send`.
    pub fn within(&self, declared: Bounds) -> bool {
        (!self.bounds.send || declared.send)
            && (!self.bounds.sync || declared.sync)
            && (!self.bounds.static_ || declared.static_)
            && (!self.origin_reply || declared.static_)
    }

    /// Whether the value is kept no longer than something the frame can
    /// see: the call, or a `join_on_drop` local.
    pub fn retention_bounded(&self) -> bool {
        !self.bounds.static_ && (self.call_bounded || !self.receivers.is_empty())
    }

    /// `Send + 'static`, `Send; call`, `Send; scoped`, `'static;
    /// origin_reply`, or empty.
    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        let b = self.bounds.normalized();
        if !b.is_empty() {
            parts.push(b);
        }
        if self.call_bounded && !self.bounds.static_ {
            parts.push("call".to_string());
        }
        if !self.receivers.is_empty() {
            parts.push("scoped".to_string());
        }
        if self.origin_reply {
            parts.push("origin_reply".to_string());
        }
        parts.join("; ")
    }

    /// The `oxid_runtime` identity function for the bounds alone; the
    /// receivers are checked by `require_send_scoped` around it.
    pub fn check_fn(&self) -> &'static str {
        self.bounds.check_fn()
    }
}

impl HandOff<'_> {
    pub fn kind(&self) -> String {
        match self {
            HandOff::Escapes(_) => "escapes".to_string(),
            HandOff::Stored(_) => "stored".to_string(),
            HandOff::Call(_) => "call".to_string(),
            HandOff::OriginReply(_) => "origin_reply".to_string(),
            HandOff::OriginPost { bounds, .. } => format!("origin_post[{}]", bounds.normalized()),
            HandOff::Scoped { .. } => "scoped".to_string(),
            HandOff::Declared { bounds, .. } => format!("declared[{}]", bounds.normalized()),
        }
    }

    pub fn consumer(&self) -> &str {
        match self {
            HandOff::Escapes(c) | HandOff::Call(c) | HandOff::OriginReply(c) | HandOff::Stored(c) => c,
            HandOff::Scoped { consumer, .. }
            | HandOff::Declared { consumer, .. }
            | HandOff::OriginPost { consumer, .. } => consumer,
        }
    }
}

/// The hand-offs a bound value reaches (`callback_value_is_handed`).
pub struct HandOffReport<'tu> {
    /// The join of every hand-off's requirement, or `None` when the value
    /// is consumed before the enclosing full expression ends.
    pub requirement: Option<Requirement>,
    /// Every hand-off found, with the declaration it went to when known.
    pub consumers: Vec<(HandOff<'tu>, Option<HandOffSite>)>,
    /// Parameters of TU-local callees the value was forwarded into, as
    /// (callee USR, parameter index): the edges of the callback contract
    /// graph (`oxidizer::contract_graph`).
    pub forwards: Vec<(String, usize)>,
    /// The contracts the requirement rests on (see `ContractDep`).
    pub deps: Vec<ContractDep>,
    /// Whether the value passed through a local, a field or a parameter
    /// before any consumer. Only a value that did not is retained no
    /// longer than its strongest hand-off says, which lets the bind's
    /// pointer arguments borrow the frame rather than escape it.
    pub through_storage: bool,
    /// A malformed or conflicting `rust::requires` on a consumer the value
    /// reached: the verdict is a contract error, not a hand-off.
    pub contract_error: Option<String>,
}

impl HandOffReport<'_> {
    pub fn retention_is_bounded(&self) -> bool {
        !self.through_storage && self.requirement.as_ref().is_none_or(|r| r.retention_bounded())
    }
}

/// The declaration a hand-off went to: the callee and its parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandOffSite {
    pub callee_usr: String,
    pub callee_qname: String,
    pub param_index: usize,
}

/// A contract a function's verdict rests on: the bound of parameter
/// `param_index` of `callee`, taken from its declaration (`declaration`,
/// `origin_post` for a declaration read under a current-sequence
/// receiver) or from its TU-local body (`body`). When that body later
/// refutes its own declaration, every function that used the contract is
/// unresolved (`oxidize_file_per_function`); the linker does the same
/// across files from the `depends` records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractDep {
    pub callee_usr: String,
    pub callee_qname: String,
    /// The contract's subject on the callee: a callback parameter slot, or
    /// the callback it returns.
    pub slot: ContractSlot,
    pub basis: &'static str,
    pub bounds: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractSlot {
    Param(usize),
    Return,
}

impl ContractDep {
    /// The `requirements` record, `via` naming what carried the value:
    /// `bind`, `param <name>`, `field <name>` or `producer`.
    pub fn record(&self, via: &str) -> String {
        let (idx, slot) = match self.slot {
            ContractSlot::Param(i) => (i.to_string(), "parameter"),
            ContractSlot::Return => ("null".to_string(), "return"),
        };
        format!(
            "{{\"subject\": \"depends\", \"name\": \"{}\", \"usr\": \"{}\", \"param_index\": {idx}, \"slot\": \"{slot}\", \"bounds\": \"{}\", \"basis\": \"{}\", \"via\": \"{}\"}}",
            json_escape(&self.callee_qname),
            json_escape(&self.callee_usr),
            self.bounds,
            self.basis,
            json_escape(via),
        )
    }
}

/// Where a callback value ends up once built.
pub(super) enum CallbackSink<'tu> {
    /// Reaches code the TU does not define; see `HandOff`.
    Handed(HandOff<'tu>, Option<HandOffSite>),
    /// Stored in a local, a field of `this`, or a parameter of a TU-local
    /// callee; later uses of that declaration continue the search. `reassigned`
    /// is true when overwriting or inserting into existing storage (which
    /// cannot extend a local slot's borrow lifetime).
    Stored { decl: Cursor<'tu>, reassigned: bool },
    /// Consumed in place (run, queried, overwritten) or discarded.
    Dropped,
    /// A consumer whose `rust::requires` contract does not parse or
    /// conflicts with another contract on the same parameter.
    Invalid(String),
}

/// A local, parameter, or field of `this` named by `e`.
pub(super) fn own_storage_decl<'tu>(e: Cursor<'tu>, owner: Option<Cursor<'tu>>) -> Option<Cursor<'tu>> {
    let e = strip_implicit(e);
    let r = e.referenced()?;
    match (e.kind(), r.kind()) {
        (K::DECL_REF_EXPR | K::VARIABLE_REF, K::VAR_DECL | K::PARM_DECL)
            if r.storage_class() != StorageClass::STATIC =>
        {
            Some(r)
        }
        (K::MEMBER_REF_EXPR, K::FIELD_DECL) if owner.is_some() => match e.children().first() {
            None => Some(r),
            Some(&b) if strip_implicit(b).kind() == K::CXX_THIS_EXPR => Some(r),
            Some(_) => None,
        },
        _ => None,
    }
}

/// Follows a callback value upward from `start` to its consumer. Casts,
/// `std::move`, nested `rust::rc_clone` calls (binding the callback into
/// another), the callback type's own constructors, and callback-returning
/// methods on it (`Then`) are transparent.
pub(super) fn callback_sink<'tu>(
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    fx: &TuEffects,
) -> CallbackSink<'tu> {
    use CallbackSink::*;
    let escapes = |c: String| Handed(HandOff::Escapes(c), None);
    let mut cur = start;
    while let Some(up) = parent_of(parents, cur) {
        match up.kind() {
            k if is_cast_kind(k) => {}
            K::CONDITIONAL_OPERATOR | K::MEMBER_REF_EXPR | K::LAMBDA_EXPR => {}
            K::CALL_EXPR => {
                let Some(callee) = up.referenced() else {
                    return escapes("<unresolved call>".to_string());
                };
                let ctor_of_callback = callee.kind() == K::CONSTRUCTOR
                    && (decl_has_attr(owning_class(callee), "rust::fn_mut") || is_callback_container(up.ty()));
                // `a.Then(b)`: the result holds `b`, and the result's own
                // hand-off decides.
                if is_std_forwarding_fn(callee)
                    || decl_has_attr(Some(callee), "rust::rc_clone")
                    || ctor_of_callback
                    || composes_callback(callee, up.ty())
                {
                    cur = up;
                    continue;
                }
                match call_position(up, cur, parents) {
                    CallPos::Callee | CallPos::Receiver => {
                        if callee.spelling() == "swap" {
                            return match call_parts(up)
                                .args
                                .first()
                                .and_then(|a| own_storage_decl(*a, owner))
                            {
                                Some(decl) => Stored { decl, reassigned: true },
                                None => escapes(qualified_name(callee)),
                            };
                        }
                        if !type_has_attr(strip_ref(callee.result_type()), "rust::fn_mut") {
                            return Dropped;
                        }
                    }
                    CallPos::Arg(i, param) => {
                        if callee.spelling() == "operator=" {
                            return match call_parts(up).receiver.and_then(|r| own_storage_decl(r, owner)) {
                                Some(decl) => Stored { decl, reassigned: true },
                                None => escapes(qualified_name(callee)),
                            };
                        }
                        // Put into a container of callbacks this frame or
                        // object owns: stored there, followed from there.
                        if is_container_insertion(callee) {
                            if let Some(decl) = call_parts(up)
                                .receiver
                                .and_then(|r| own_storage_decl(r, owner))
                                .filter(|d| is_callback_container(d.ty()))
                            {
                                return Stored { decl, reassigned: true };
                            }
                        }
                        let site = Some(HandOffSite {
                            callee_usr: callee.usr(),
                            callee_qname: qualified_name(callee),
                            param_index: i,
                        });
                        // A declared bound applies at the call site whether
                        // or not the callee's body is in this TU; the body
                        // is checked against its own declaration separately.
                        let declared = match effective_param_requires(callee, i) {
                            Err(e) => return Invalid(e),
                            Ok(d) => d,
                        };
                        // A task posted to the runner of the calling sequence
                        // runs there later, or is dropped there (at once if
                        // the post is refused): crossing threads is not
                        // asked, the rest of the declaration is.
                        if decl_has_attr(Some(param), "rust::runs_on_target_sequence")
                            && call_parts(up).receiver.is_some_and(receiver_is_current_sequence)
                        {
                            let full = declared.unwrap_or(Bounds { send: true, static_: true, ..Bounds::default() });
                            let bounds = Bounds { send: false, ..full };
                            let waived = Bounds { send: full.send, ..Bounds::default() };
                            return Handed(
                                HandOff::OriginPost { consumer: qualified_name(callee), bounds, waived },
                                site,
                            );
                        }
                        if let Some(bounds) = declared {
                            return Handed(HandOff::Declared { consumer: qualified_name(callee), bounds }, site);
                        }
                        // A virtual callee's body in this TU is not the one
                        // dispatch necessarily reaches; without a declaration
                        // the call is checked like one to unknown code.
                        if fx.local_fns.contains(&callee.usr()) && !callee.is_virtual_method() {
                            let def = callee.definition().unwrap_or(callee);
                            if let Some(&p) = def.arguments().get(i) {
                                return Stored { decl: p, reassigned: false };
                            }
                        }
                        if decl_has_attr(Some(param), "rust::runs_on_caller") {
                            return Dropped;
                        }
                        if decl_has_attr(Some(param), "rust::scoped_to_receiver") {
                            let receiver = call_parts(up)
                                .receiver
                                .and_then(|r| own_storage_decl(r, owner))
                                .filter(|d| {
                                    d.kind() == K::VAR_DECL
                                        && type_has_attr(strip_ref(d.ty()), "rust::join_on_drop")
                                });
                            // A worker that is not a local of this frame
                            // (a field, a parameter) joins at a point the
                            // frame does not see.
                            return match receiver {
                                Some(receiver) => Handed(
                                    HandOff::Scoped { consumer: qualified_name(callee), receiver },
                                    site,
                                ),
                                None => Handed(HandOff::Escapes(qualified_name(callee)), site),
                            };
                        }
                        if decl_has_attr(Some(param), "rust::reply_on_origin") {
                            return Handed(HandOff::OriginReply(qualified_name(callee)), site);
                        }
                        if callback_param_is_noescape(callee, param) {
                            return Handed(HandOff::Call(qualified_name(callee)), site);
                        }
                        if is_sync_callback_callee(callee) {
                            return Dropped;
                        }
                        return Handed(HandOff::Escapes(qualified_name(callee)), site);
                    }
                    CallPos::UnmatchedArg => {
                        if is_sync_callback_callee(callee) {
                            return Dropped;
                        }
                        return escapes(qualified_name(callee));
                    }
                }
            }
            K::BINARY_OPERATOR => {
                let op = up.binary_operator_spelling();
                if op != "=" {
                    return escapes(format!("operator{op}"));
                }
                let lhs = up.children().first().copied();
                if lhs.is_some_and(|l| is_ancestor_of(parents, l, cur)) {
                    return Dropped;
                }
                return match lhs.and_then(|l| own_storage_decl(l, owner)) {
                    Some(decl) => Stored { decl, reassigned: true },
                    None => escapes("assignment".to_string()),
                };
            }
            K::VAR_DECL => {
                // An init-capture is a member of the closure, not a local:
                // the lambda carries the value from here on.
                match parent_of(parents, up) {
                    Some(l) if l.kind() == K::LAMBDA_EXPR => {
                        cur = l;
                        continue;
                    }
                    _ => return Stored { decl: up, reassigned: false },
                }
            }
            K::CONSTRUCTOR => {
                let ch = up.children();
                let field = ch
                    .iter()
                    .position(|c| c.key() == cur.key())
                    .and_then(|i| i.checked_sub(1))
                    .and_then(|i| ch.get(i))
                    .filter(|c| c.kind() == K::MEMBER_REF)
                    .and_then(|c| c.referenced());
                return match field {
                    Some(f) if owner.is_some() => Stored { decl: f, reassigned: false },
                    _ => escapes("member_initializer".to_string()),
                };
            }
            K::RETURN_STMT => {
                // Returned under a `rust::returns` declaration: exactly that
                // bound; without one, the default of a value that leaves.
                let mut f = up;
                while let Some(p) = parent_of(parents, f) {
                    f = p;
                }
                return match returns_contract(f) {
                    Err(e) => Invalid(e),
                    Ok(Some(bounds)) => Handed(HandOff::Declared { consumer: "return".to_string(), bounds }, None),
                    Ok(None) => escapes("return".to_string()),
                };
            }
            K::CXX_FOR_RANGE_STMT => {
                // A container of callbacks as the range: each element goes
                // to the loop variable.
                let ch = up.children();
                let is_range = ch.iter().skip(1).any(|c| c.key() == cur.key());
                return match ch.first() {
                    Some(&var) if is_range && var.kind() == K::VAR_DECL && is_callback_container(cur.ty()) => {
                        Stored { decl: var, reassigned: false }
                    }
                    _ => Dropped,
                };
            }
            K::COMPOUND_STMT
            | K::DECL_STMT
            | K::IF_STMT
            | K::WHILE_STMT
            | K::DO_STMT
            | K::FOR_STMT
            | K::SWITCH_STMT
            | K::CASE_STMT => return Dropped,
            k => return escapes(format!("{k:?}")),
        }
        cur = up;
    }
    Dropped
}

/// Whether the first call that consumes the value at `start` (through
/// casts and `std::move`) receives it in a parameter carrying `attr`.
pub fn direct_consumer_param_has_attr<'tu>(
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    attr: &str,
) -> bool {
    let mut cur = start;
    while let Some(up) = parent_of(parents, cur) {
        if is_cast_kind(up.kind()) {
            cur = up;
            continue;
        }
        if up.kind() != K::CALL_EXPR {
            return false;
        }
        let Some(callee) = up.referenced() else {
            return false;
        };
        if is_std_forwarding_fn(callee) {
            cur = up;
            continue;
        }
        return match call_position(up, cur, parents) {
            CallPos::Arg(_, param) => decl_has_attr(Some(param), attr),
            _ => false,
        };
    }
    false
}

pub(super) fn is_sync_callback_callee(callee: Cursor<'_>) -> bool {
    if is_sync_std_algorithm(callee) {
        return true;
    }
    let qn = qualified_name(callee);
    if crate::chrome::is_sync_trace_callback_callee(&qn) {
        note_assumption("contract:perfetto:sync_trace_callback");
        return true;
    }
    false
}

/// Standard library algorithms that invoke their callable argument strictly
/// synchronously on the calling thread before returning (excluding C++17
/// parallel/unsequenced execution-policy overloads).
pub(super) fn is_sync_std_algorithm(callee: Cursor<'_>) -> bool {
    if !callee.is_in_system_header() {
        return false;
    }
    let qn = qualified_name(callee);
    if !qn.starts_with("std::") {
        return false;
    }
    if callee
        .arguments()
        .first()
        .is_some_and(|p| p.ty().canonical().spelling().contains("execution::"))
    {
        return false;
    }
    let name = callee.spelling();
    matches!(
        name.as_str(),
        "sort"
            | "stable_sort"
            | "partial_sort"
            | "partial_sort_copy"
            | "nth_element"
            | "is_sorted"
            | "is_sorted_until"
            | "find_if"
            | "find_if_not"
            | "adjacent_find"
            | "find_first_of"
            | "find_end"
            | "search"
            | "search_n"
            | "for_each"
            | "for_each_n"
            | "transform"
            | "copy_if"
            | "remove_if"
            | "remove_copy_if"
            | "replace_if"
            | "replace_copy_if"
            | "count_if"
            | "all_of"
            | "any_of"
            | "none_of"
            | "equal"
            | "mismatch"
            | "lexicographical_compare"
            | "partition"
            | "stable_partition"
            | "partition_copy"
            | "partition_point"
            | "is_partitioned"
            | "lower_bound"
            | "upper_bound"
            | "equal_range"
            | "binary_search"
            | "merge"
            | "inplace_merge"
            | "includes"
            | "set_union"
            | "set_intersection"
            | "set_difference"
            | "set_symmetric_difference"
            | "min"
            | "max"
            | "minmax"
            | "min_element"
            | "max_element"
            | "minmax_element"
            | "clamp"
            | "unique"
            | "unique_copy"
            | "erase_if"
            | "accumulate"
            | "inner_product"
            | "partial_sum"
            | "adjacent_difference"
            | "generate"
            | "generate_n"
            | "make_heap"
            | "push_heap"
            | "pop_heap"
            | "sort_heap"
            | "is_heap"
            | "is_heap_until"
            | "visit"
            | "call_once"
    )
}

/// Whether `param` of `callee` carries a retention-only contract: the
/// callback is run or dropped before the call returns. The contract says
/// nothing about the thread that runs it; `rust::runs_on_caller` does.
pub(super) fn callback_param_is_noescape(callee: Cursor<'_>, param: Cursor<'_>) -> bool {
    decl_has(Some(param), crate::attrs::ContractAttr::Noescape)
        || decl_has(Some(callee), crate::attrs::ContractAttr::Noescape)
}

/// The strongest hand-off the callback value at `start` reaches: an
/// argument of a callee without a TU-local body, the function's return
/// value, or a consumer the walk does not understand (see `HandOff`).
/// Storage is followed: later uses of a local in the same function, and
/// the TU-wide verdict for a parameter of a TU-local callee or a field of
/// `this` (`TuEffects::handed_callback_*`, `called_callback_*`).
pub fn callback_value_is_handed<'tu>(
    fn_cursor: Cursor<'tu>,
    parents: &Parents<'tu>,
    start: Cursor<'tu>,
    owner: Option<Cursor<'tu>>,
    fx: &TuEffects,
) -> HandOffReport<'tu> {
    let mut pending = vec![start];
    let mut seen_locals: HashSet<String> = HashSet::new();
    let mut requirement: Option<Requirement> = None;
    let mut consumers: Vec<(HandOff<'tu>, Option<HandOffSite>)> = Vec::new();
    let mut forwards: Vec<(String, usize)> = Vec::new();
    let mut deps: Vec<ContractDep> = Vec::new();
    let mut through_storage = false;
    let mut contract_error = None;
    let mut add = |r: Requirement| {
        requirement = Some(match requirement.take() {
            None => r,
            Some(s) => s.join(&r),
        });
    };
    while let Some(n) = pending.pop() {
        match callback_sink(parents, n, owner, fx) {
            CallbackSink::Handed(h, site) => {
                add(Requirement::of(&h));
                let basis = match h {
                    HandOff::Declared { .. } => Some("declaration"),
                    HandOff::OriginPost { .. } => Some("origin_post"),
                    _ => None,
                };
                if let (Some(basis), Some(site)) = (basis, &site) {
                    deps.push(ContractDep {
                        callee_usr: site.callee_usr.clone(),
                        callee_qname: site.callee_qname.clone(),
                        slot: ContractSlot::Param(site.param_index),
                        basis,
                        bounds: Requirement::of(&h).bounds.normalized(),
                    });
                }
                consumers.push((h, site));
            }
            CallbackSink::Dropped => {}
            CallbackSink::Invalid(e) => {
                if contract_error.is_none() {
                    contract_error = Some(e);
                }
            }
            CallbackSink::Stored { decl: d, reassigned } => {
                through_storage = true;
                let usr = d.usr();
                match d.kind() {
                    K::PARM_DECL | K::FIELD_DECL => {
                        let (reqs, what) = if d.kind() == K::PARM_DECL {
                            (&fx.callback_param_reqs, "param")
                        } else {
                            (&fx.callback_field_reqs, "field")
                        };
                        let site = (d.kind() == K::PARM_DECL)
                            .then(|| d.semantic_parent())
                            .flatten()
                            .filter(|f| is_func_kind(f.kind()))
                            .and_then(|f| {
                                let idx = f.arguments().iter().position(|a| a.usr() == usr)?;
                                Some(HandOffSite {
                                    callee_usr: f.usr(),
                                    callee_qname: qualified_name(f),
                                    param_index: idx,
                                })
                            });
                        if let Some(site) = &site {
                            forwards.push((site.callee_usr.clone(), site.param_index));
                        }
                        if d.kind() == K::FIELD_DECL || reassigned {
                            let h = HandOff::Stored(d.spelling());
                            add(Requirement::of(&h));
                            consumers.push((h, None));
                        }
                        if let Some(r) = reqs.get(&usr) {
                            let stored = if d.kind() == K::PARM_DECL { r.via_param() } else { r.via_storage() };
                            // The requirement came from the callee's body
                            // (a parameter) or from the uses of the field,
                            // each resting on contracts of its own.
                            match (&site, d.kind()) {
                                (Some(site), K::PARM_DECL) => deps.push(ContractDep {
                                    callee_usr: site.callee_usr.clone(),
                                    callee_qname: site.callee_qname.clone(),
                                    slot: ContractSlot::Param(site.param_index),
                                    basis: "body",
                                    bounds: stored.bounds.normalized(),
                                }),
                                _ => {
                                    if let Some(more) = fx.callback_field_deps.get(&usr) {
                                        deps.extend(more.iter().cloned());
                                    }
                                }
                            }
                            let name = format!("{what} {}", d.spelling());
                            consumers.push((
                                if stored.bounds.static_ { HandOff::Escapes(name) } else { HandOff::Call(name) },
                                site,
                            ));
                            add(stored);
                        }
                    }
                    _ => {
                        if reassigned {
                            let h = HandOff::Stored(d.spelling());
                            add(Requirement::of(&h));
                            consumers.push((h, None));
                        }
                        if !seen_locals.insert(usr.clone()) {
                            continue;
                        }
                        for use_ in fn_cursor.walk() {
                            if use_.kind() == K::DECL_REF_EXPR
                                && use_.referenced().is_some_and(|r| r.usr() == usr)
                            {
                                pending.push(use_);
                            }
                        }
                    }
                }
            }
        }
    }
    deps.dedup();
    HandOffReport { requirement, consumers, forwards, deps, through_storage, contract_error }
}

/// A call to a `rust::rc_clone` callee that yields a `rust::fn_mut` value:
/// `base::BindOnce` / `BindRepeating`. Its arguments are the callback's
/// captures.
pub fn is_bind_call(n: Cursor<'_>) -> bool {
    n.kind() == K::CALL_EXPR
        && decl_has_attr(n.referenced(), "rust::rc_clone")
        && type_has_attr(strip_ref(n.ty()), "rust::fn_mut")
}

/// A call with a `rust::args_to_target` parameter: the arguments passed to
/// such parameters are bound into a task that runs on another sequence
/// (`SequenceBound` construction, `emplace`, `AsyncCall(..).WithArgs`).
/// They are typed like a bind's captures and always escape.
pub fn is_args_to_target_call(n: Cursor<'_>) -> bool {
    n.kind() == K::CALL_EXPR
        && n.referenced().is_some_and(|c| {
            c.arguments().iter().any(|p| decl_has_attr(Some(*p), "rust::args_to_target"))
        })
}

/// A bind or a posting call: its (annotated) arguments are captures.
pub fn is_capturing_call(n: Cursor<'_>) -> bool {
    is_bind_call(n) || is_args_to_target_call(n)
}

/// The arguments of a capturing call that become captures: every
/// argument of a bind, the `rust::args_to_target` arguments of a posting
/// call.
pub fn capture_args<'tu>(call: Cursor<'tu>) -> Vec<Cursor<'tu>> {
    if is_bind_call(call) {
        return call_args(call);
    }
    call_arg_param_pairs(call)
        .into_iter()
        .filter(|(_, p)| decl_has_attr(Some(*p), "rust::args_to_target"))
        .map(|(a, _)| a)
        .collect()
}

/// Whether a value of type `t` holds no data at all: a function pointer,
/// or a record with no field through any base (`std::default_delete`, a
/// stateless deleter). What such a value does when invoked is a question
/// of call effects, not of what it carries to another sequence. An
/// incomplete type is not known to be empty.
pub fn value_is_stateless(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize) -> bool {
        if depth > LAYOUT_WALK_DEPTH_LIMIT {
            return false;
        }
        let ct = ty.canonical();
        if ct.kind() != TK::RECORD || ct.size_of() < 0 {
            return false;
        }
        if let Some(d) = type_decl(ct) {
            if is_user_record(d)
                && (ct.methods().iter().any(|m| m.is_virtual_method())
                    || !special_members_are_defaulted(ct))
            {
                return false;
            }
        }
        ct.fields().is_empty() && ct.base_classes().iter().all(|b| walk(b.ty(), depth + 1))
    }
    let ct = t.canonical();
    if ct.kind() == TK::POINTER {
        return matches!(ct.pointee().canonical().kind(), TK::FUNCTIONPROTO | TK::FUNCTIONNOPROTO);
    }
    walk(t, 0)
}

pub fn is_atomic_type(t: Type<'_>) -> bool {
    let ct = t.canonical();
    if ct.kind() == TK::ATOMIC || crate::kernel::is_atomic_type(t) {
        return true;
    }
    if type_has_attr(t, "rust::atomic") {
        return true;
    }
    if ct.kind() == TK::RECORD {
        if let Some(d) = type_decl(ct) {
            return !is_user_record(d)
                && d.spelling() == "atomic"
                && qualified_namespaces(d).last().map(|s| s.as_str()) == Some("std");
        }
    }
    false
}

/// Whether an owned value of type `t` carries nothing another sequence
/// could observe through it: a scalar, or a standard library record (or
/// `rust::container`) that is not a pointer wrapper, whose template
/// arguments are plain data and whose layout reaches no code or user type
/// (`record_layout_carries_code`). A user record is not plain data: no
/// contract says what its members alias.
pub fn is_plain_data_type(t: Type<'_>) -> bool {
    let ct = t.canonical();
    let k = ct.kind();
    if is_scalar_kind(k) {
        return true;
    }
    if matches!(k, TK::CONSTANTARRAY | TK::INCOMPLETEARRAY) {
        return is_plain_data_type(ct.array_element_type());
    }
    if k != TK::RECORD {
        return false;
    }
    let Some(d) = type_decl(ct) else {
        return false;
    };
    if is_user_record(d)
        || is_sync_primitive_type(t)
        || is_atomic_type(t)
        || type_has_attr_matching(ct, crate::attrs::ContractAttr::is_pointer_wrapper)
        || is_non_owning_view_decl(d)
    {
        return false;
    }
    let n = ct.num_template_arguments();
    if !(0..n.max(0)).all(|i| {
        ct.template_argument_type(i as u32)
            .map_or_else(|| special_members_are_defaulted(ct), is_plain_data_type)
    }) {
        return false;
    }
    let mut seen = HashSet::new();
    !record_layout_carries_code(d, 0, &mut seen)
}

pub fn is_provably_self_contained_record(t: Type<'_>) -> bool {
    fn walk(ty: Type<'_>, depth: usize, seen: &mut HashSet<String>) -> bool {
        if depth > 8 || is_non_owning_type(ty) {
            return false;
        }
        if is_plain_data_type(ty) {
            return true;
        }
        let sr = strip_ref(ty);
        if type_has_attr(sr, "rust::box")
            || type_has_attr(sr, "rust::rc")
            || type_has_attr(sr, "rust::rc_atomic")
            || type_has_attr(sr, "rust::container")
        {
            return true;
        }
        let ct = sr.canonical();
        if type_has_attr(sr, "rust::owns_args") || type_has_attr(ct, "rust::owns_args") {
            let n = ct.num_template_arguments();
            return n > 0
                && (0..n).all(|i| {
                    ct.template_argument_type(i as u32)
                        .map_or(true, |arg| walk(arg, depth + 1, seen))
                });
        }
        match ct.kind() {
            k if is_scalar_kind(k) => true,
            TK::CONSTANTARRAY => walk(ct.array_element_type(), depth + 1, seen),
            TK::RECORD => {
                if ct.size_of() < 0 {
                    return false;
                }
                let Some(d) = type_decl(ct) else {
                    return false;
                };
                let def = d.definition().unwrap_or(d);
                if !def.is_definition() {
                    return false;
                }
                let u = def.usr();
                if !u.is_empty() && !seen.insert(u.clone()) {
                    return true;
                }
                let ok = ct.fields().into_iter().all(|f| walk(f.ty(), depth + 1, seen))
                    && ct.base_classes().into_iter().all(|b| walk(b.ty(), depth + 1, seen));
                if !u.is_empty() {
                    seen.remove(&u);
                }
                ok
            }
            _ => false,
        }
    }
    let mut seen = HashSet::new();
    walk(t, 0, &mut seen)
}
