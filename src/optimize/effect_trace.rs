//! Differential check for the flow rewrites in `optimize` (run on every repository spec in
//! the tests; [`rewrite_problems`] exposes it for runtime use).
//!
//! A flow is reduced to its *effect trace*: the ordered calls, writes, spawns, assumes and
//! returns it performs, with every variable rendered as the binding it refers to (name plus
//! the source location of the `let`/parameter that bound it) and every effect annotated with
//! the locks held while it runs. Statement locations survive the rewrites, so a rewrite that
//! keeps the meaning of the flow keeps its trace, up to the deliberate differences each pass
//! is allowed to make:
//!
//! - constant `if`s are evaluated (folding them changes nothing);
//! - unused queries produce no effect (removing them changes nothing);
//! - writes and spawns may run under *more* locks (coalescing, outbox absorption);
//! - calls may run under *fewer* locks (hoisting), but not lose a lock on a row type the
//!   callee (transitively) reads or writes;
//! - an extra `assume` may appear if it is a conjunct of an earlier `assume` (or of the event
//!   dispatch condition, traced as an `assume` at the start of a handler) and no write in
//!   between, including the writes of the calls in between, may have changed a field it reads
//!   (re-check under lock).
//!
//! A pass that changes which row a name refers to, drops or reorders an effect, or copies a
//! stale condition shows up as a trace mismatch.

use std::collections::{HashMap, HashSet};

use super::call_effects::{TypedCell, DELETED};
use super::{dispatch_check, render_expr, SpecNames};
use crate::ast::*;

/// A lock held while an effect runs: the locked binding's id and its row type (the resource
/// itself for a table lock; `None` if unknown).
pub type HeldLock = (String, Option<String>);

#[derive(Debug, Clone, PartialEq)]
pub enum Effect {
    /// A call, with the locks held while it runs and the cells the callee may write and touch
    /// (read or write), transitively.
    Call { text: String, locks: Vec<HeldLock>, writes: Vec<TypedCell>, touches: Vec<TypedCell> },
    /// An assignment, create, upsert or delete, with the field it writes (if any).
    Write { text: String, write: Option<TypedCell>, locks: Vec<HeldLock> },
    Spawn { text: String, locks: Vec<HeldLock> },
    /// An `assume`, with the `(row type, field)` reads of the condition.
    Assume { text: String, reads: Vec<(Option<String>, String)> },
    Return { text: String },
    If { cond: String, then_trace: Vec<Effect>, else_trace: Vec<Effect> },
    For { header: String, body: Vec<Effect> },
}

/// Bindings in scope: name -> (binding id, resource type if a row).
#[derive(Clone, Default)]
struct Scope {
    bindings: HashMap<String, (String, Option<String>)>,
}

impl Scope {
    fn bind(&mut self, name: &str, loc: SrcLoc, row_type: Option<String>) {
        self.bindings.insert(name.to_string(), (format!("{}@{}:{}", name, loc.line, loc.col), row_type));
    }

    fn id(&self, name: &str) -> String {
        self.bindings.get(name).map_or_else(|| name.to_string(), |(id, _)| id.clone())
    }

    fn row_type(&self, name: &str) -> Option<String> {
        self.bindings.get(name).and_then(|(_, ty)| ty.clone())
    }

    /// Renders `e` with variables replaced by their binding ids.
    fn render(&self, e: &Expr) -> String {
        let mut renamed = e.clone();
        self.rename(&mut renamed, &HashSet::new());
        render_expr(&renamed)
    }

    fn rename(&self, e: &mut Expr, quantified: &HashSet<String>) {
        match &mut e.kind {
            ExprKind::Ident { name, .. } if !quantified.contains(name.as_str()) => *name = self.id(name),
            ExprKind::Field { target, .. } => self.rename(target, quantified),
            ExprKind::RelCall { arg0, arg1, .. } => {
                self.rename(arg0, quantified);
                self.rename(arg1, quantified);
            }
            ExprKind::InGroup { actor, .. } => self.rename(actor, quantified),
            ExprKind::Unary { operand, .. } => self.rename(operand, quantified),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.rename(lhs, quantified);
                self.rename(rhs, quantified);
            }
            ExprKind::Quant { var_name, body, .. } => {
                let mut inner = quantified.clone();
                inner.insert(var_name.clone());
                self.rename(body, &inner);
            }
            _ => {}
        }
    }

    fn render_all(&self, args: &[Expr]) -> String {
        args.iter().map(|a| self.render(a)).collect::<Vec<_>>().join(", ")
    }
}

/// Every flow of `spec` as `(name, params, entry checks, body)`; an event handler's entry check
/// is its dispatch condition.
fn flows(spec: &Spec) -> Vec<(String, &[ParamDecl], Vec<Stmt>, &[Stmt])> {
    let actions = spec.actions.iter().flat_map(|a| {
        a.branches
            .iter()
            .map(move |b| (format!("{} :: on {}", a.name, b.category.as_str()), &a.params[..], Vec::new(), &b.body[..]))
    });
    let events = spec.events.iter().flat_map(|e| {
        e.handlers.iter().map(move |h| {
            let dispatch = dispatch_check(&spec.resources, e, h).into_iter().collect();
            (format!("{} :: on {}", e.name, h.state_name), &e.params[..], dispatch, &h.body[..])
        })
    });
    actions.chain(events).collect()
}

/// Compares every flow of `original` with its counterpart in `optimized` (the result of
/// `optimize_spec` on a clone of it) and explains each flow whose rewrite is not allowed.
/// Linear in the size of the flows, so cheap enough to run after every optimization.
pub fn rewrite_problems(original: &Spec, optimized: &Spec) -> Vec<String> {
    let (names_before, names_after) = (SpecNames::of(original), SpecNames::of(optimized));
    let (before, after) = (flows(original), flows(optimized));
    if before.len() != after.len() {
        return vec![format!("the rewrite changed the number of flows from {} to {}", before.len(), after.len())];
    }
    let mut problems = Vec::new();
    for ((flow, params, checks, body), (flow_after, params_after, checks_after, body_after)) in before.into_iter().zip(after) {
        if flow != flow_after {
            problems.push(format!("flow {flow} became {flow_after}"));
            continue;
        }
        let original_trace = flow_trace(&names_before, params, &checks, body);
        let rewritten_trace = flow_trace(&names_after, params_after, &checks_after, body_after);
        if let Some(problem) = trace_mismatch(&original_trace, &rewritten_trace) {
            problems.push(format!("{flow}: {problem}"));
        }
    }
    problems
}

/// The effect trace of a flow whose resource-typed parameters are `params` (all parameters are
/// bound, so a later rebinding of a parameter name is visible as a different id), starting
/// with the `entry_checks` that hold before its body runs.
pub fn flow_trace(names: &SpecNames, params: &[ParamDecl], entry_checks: &[Stmt], body: &[Stmt]) -> Vec<Effect> {
    let mut scope = Scope::default();
    for p in params {
        let row_type = match &p.ty {
            ValueType::Resource { name, .. } => Some(name.clone()),
            _ => None,
        };
        scope.bind(&p._name, p.loc, row_type);
    }
    let mut out = Vec::new();
    trace_block(names, entry_checks, &mut scope, &[], &mut out);
    trace_block(names, body, &mut scope, &[], &mut out);
    out
}

fn trace_block(names: &SpecNames, stmts: &[Stmt], scope: &mut Scope, locks: &[HeldLock], out: &mut Vec<Effect>) {
    for st in stmts {
        trace_stmt(names, st, scope, locks, out);
    }
}

fn trace_stmt(names: &SpecNames, st: &Stmt, scope: &mut Scope, locks: &[HeldLock], out: &mut Vec<Effect>) {
    let held = || {
        let mut held = locks.to_vec();
        held.sort();
        held
    };
    match &st.kind {
        StmtKind::LetCall { var_name, callee, args, retries, best_effort, .. } => {
            // Arguments are evaluated before the result is bound.
            let call = format!("call {}({}) retries {} best_effort {}", callee, scope.render_all(args), retries, best_effort);
            scope.bind(var_name, st.loc, names.returned_resource.get(callee).cloned());
            let access = names.call_access(callee);
            out.push(Effect::Call {
                text: format!("{} = {}", scope.id(var_name), call),
                locks: held(),
                writes: access.writes,
                touches: access.touches,
            });
        }
        StmtKind::Call { callee, args, retries, best_effort, .. } => {
            let access = names.call_access(callee);
            out.push(Effect::Call {
                text: format!("call {}({}) retries {} best_effort {}", callee, scope.render_all(args), retries, best_effort),
                locks: held(),
                writes: access.writes,
                touches: access.touches,
            })
        }
        StmtKind::Spawn { event_name, args, .. } => {
            out.push(Effect::Spawn { text: format!("spawn {}({})", event_name, scope.render_all(args)), locks: held() })
        }
        StmtKind::Assign { target_name, field_name, value } => out.push(Effect::Write {
            text: format!("{}.{} = {}", scope.id(target_name), field_name, scope.render(value)),
            write: Some((scope.row_type(target_name), field_name.clone())),
            locks: held(),
        }),
        StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
            let verb = if matches!(st.kind, StmtKind::Create { .. }) { "create" } else { "upsert" };
            let fields_text: Vec<String> = fields.iter().map(|(f, v)| format!("{}: {}", f, scope.render(v))).collect();
            if let Some(v) = var_name {
                scope.bind(v, st.loc, Some(res_name.clone()));
            }
            let bound = var_name.as_ref().map_or_else(String::new, |v| scope.id(v));
            // An upsert may update an existing row: model it as writing its state.
            let write = (verb == "upsert").then(|| (Some(res_name.clone()), "state".to_string()));
            out.push(Effect::Write {
                text: format!("{} = {} {} {{ {} }}", bound, verb, res_name, fields_text.join(", ")),
                write,
                locks: held(),
            });
        }
        StmtKind::Delete { target_name, by_key } => out.push(Effect::Write {
            text: match by_key {
                Some(k) => format!("delete {} by {}", target_name, scope.render(k)),
                None => format!("delete {}", scope.id(target_name)),
            },
            write: Some((None, DELETED.to_string())),
            locks: held(),
        }),
        // A query reads; only its binding matters (later effects render through it).
        StmtKind::Query { var_name, res_name, .. } => {
            if let Some(v) = var_name {
                scope.bind(v, st.loc, Some(res_name.clone()));
            }
        }
        StmtKind::Return { value } => out.push(Effect::Return { text: scope.render(value) }),
        StmtKind::Assume { cond } => {
            let mut reads = Vec::new();
            collect_typed_reads(cond, scope, &mut reads);
            out.push(Effect::Assume { text: scope.render(cond), reads });
        }
        StmtKind::If { cond, then_body, else_body } => match cond.kind {
            ExprKind::BoolLit(b) => {
                trace_block(names, if b { then_body } else { else_body }, &mut scope.clone(), locks, out)
            }
            _ => {
                let (mut then_trace, mut else_trace) = (Vec::new(), Vec::new());
                trace_block(names, then_body, &mut scope.clone(), locks, &mut then_trace);
                trace_block(names, else_body, &mut scope.clone(), locks, &mut else_trace);
                out.push(Effect::If { cond: scope.render(cond), then_trace, else_trace });
            }
        },
        StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
            let filters: Vec<String> = filter_cols
                .iter()
                .zip(filter_values)
                .map(|(c, v)| v.as_ref().map_or_else(|| c.clone(), |v| format!("{} == {}", c, scope.render(v))))
                .collect();
            let mut body_scope = scope.clone();
            body_scope.bind(var_name, st.loc, Some(res_name.clone()));
            let header = format!("for {} in {} by({})", body_scope.id(var_name), res_name, filters.join(", "));
            let mut body_trace = Vec::new();
            trace_block(names, body, &mut body_scope, locks, &mut body_trace);
            out.push(Effect::For { header, body: body_trace });
        }
        StmtKind::Tx { locks: tx_locks, body, .. } => {
            let mut inner: Vec<HeldLock> = locks.to_vec();
            inner.extend(tx_locks.iter().map(|l| {
                // A lock that is not a row variable names a whole table.
                let row_type = scope.row_type(l).or_else(|| names.resources.contains(l).then(|| l.clone()));
                (scope.id(l), row_type)
            }));
            trace_block(names, body, scope, &inner, out);
        }
    }
}

fn collect_typed_reads(e: &Expr, scope: &Scope, out: &mut Vec<(Option<String>, String)>) {
    match &e.kind {
        ExprKind::Field { target, field, .. } => {
            let row_type = match &target.kind {
                ExprKind::Ident { name, .. } => scope.row_type(name),
                _ => None,
            };
            out.push((row_type, field.clone()));
            collect_typed_reads(target, scope, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_typed_reads(arg0, scope, out);
            collect_typed_reads(arg1, scope, out);
        }
        ExprKind::InGroup { actor, .. } => collect_typed_reads(actor, scope, out),
        ExprKind::Unary { operand, .. } => collect_typed_reads(operand, scope, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_typed_reads(lhs, scope, out);
            collect_typed_reads(rhs, scope, out);
        }
        ExprKind::Quant { body, .. } => collect_typed_reads(body, scope, out),
        _ => {}
    }
}

/// Explains the first way `optimized` is not an allowed rewrite of `original`, if any.
pub fn trace_mismatch(original: &[Effect], optimized: &[Effect]) -> Option<String> {
    compare_traces(original, optimized, &mut Vec::new())
}

/// `history` holds the assumes and writes already seen on this path (for re-check validity).
fn compare_traces(original: &[Effect], optimized: &[Effect], history: &mut Vec<Effect>) -> Option<String> {
    let mut orig = original.iter().peekable();
    for opt in optimized {
        let Some(next) = orig.peek() else {
            return extra_assume_problem(opt, history).map(|p| format!("extra effect {:?}: {}", opt, p));
        };
        if let Some(problem) = compare_effect(next, opt, history) {
            // Not a counterpart: the only effect a rewrite may add is a valid re-check.
            if extra_assume_problem(opt, history).is_some() {
                return Some(problem);
            }
            history.push(opt.clone());
            continue;
        }
        orig.next();
        history.push(opt.clone());
    }
    orig.next().map(|missing| format!("effect {:?} is missing", missing))
}

fn compare_effect(orig: &Effect, opt: &Effect, history: &[Effect]) -> Option<String> {
    let subset = |small: &[HeldLock], big: &[HeldLock]| small.iter().all(|l| big.contains(l));
    let ok = match (orig, opt) {
        (Effect::Call { text: a, locks: la, touches, .. }, Effect::Call { text: b, locks: lb, .. }) => {
            if a == b && subset(lb, la) && !call_lost_needed_lock(la, lb, touches) {
                true
            } else {
                return Some(format!("{:?} became {:?} (a call may only lose locks on rows the callee does not touch)", orig, opt));
            }
        }
        (Effect::Write { text: a, locks: la, .. }, Effect::Write { text: b, locks: lb, .. })
        | (Effect::Spawn { text: a, locks: la }, Effect::Spawn { text: b, locks: lb }) => a == b && subset(la, lb),
        (Effect::Assume { text: a, .. }, Effect::Assume { text: b, .. }) | (Effect::Return { text: a }, Effect::Return { text: b }) => a == b,
        (Effect::If { cond: a, then_trace: at, else_trace: ae }, Effect::If { cond: b, then_trace: bt, else_trace: be }) => {
            if a != b {
                false
            } else {
                let nested = compare_traces(at, bt, &mut history.to_vec()).or_else(|| compare_traces(ae, be, &mut history.to_vec()));
                return nested;
            }
        }
        (Effect::For { header: a, body: ab }, Effect::For { header: b, body: bb }) => {
            if a != b {
                false
            } else {
                return compare_traces(ab, bb, &mut history.to_vec());
            }
        }
        _ => false,
    };
    (!ok).then(|| format!("{:?} became {:?}", orig, opt))
}

/// True if a lock held in `before` but not in `after` may cover a row the callee touches: the
/// call then reads or writes that row without the lock (a lost update when the flow writes the
/// row after it).
fn call_lost_needed_lock(before: &[HeldLock], after: &[HeldLock], touches: &[TypedCell]) -> bool {
    let may_alias = |a: &Option<String>, b: &Option<String>| a.is_none() || b.is_none() || a == b;
    before
        .iter()
        .filter(|l| !after.contains(l))
        .any(|(_, lock_type)| touches.iter().any(|(ty, _)| may_alias(ty, lock_type)))
}

/// `None` if `effect` is an `assume` that re-checks a conjunct of an earlier assume that no
/// later write may have invalidated.
fn extra_assume_problem(effect: &Effect, history: &[Effect]) -> Option<String> {
    let Effect::Assume { text, reads } = effect else {
        return Some("only re-check assumes may be added".to_string());
    };
    let may_alias = |a: &Option<String>, b: &Option<String>| a.is_none() || b.is_none() || a == b;
    for (i, earlier) in history.iter().enumerate().rev() {
        let Effect::Assume { text: earlier_text, .. } = earlier else { continue };
        if !conjunct_texts(earlier_text).contains(text) {
            continue;
        }
        let mut writes = Vec::new();
        history[i + 1..].iter().for_each(|e| collect_writes(e, &mut writes));
        let invalidated = writes
            .iter()
            .any(|(ty, field)| field == DELETED || reads.iter().any(|(rt, rf)| rf == field && may_alias(rt, ty)));
        return invalidated.then(|| format!("`assume {}` may have been made false by this flow before the copy", text));
    }
    Some(format!("`assume {}` is not a conjunct of an earlier assume", text))
}

/// Fields an effect may write, including inside `if`/`for` bodies and inside the callees of
/// calls.
fn collect_writes<'e>(effect: &'e Effect, out: &mut Vec<&'e TypedCell>) {
    match effect {
        Effect::Write { write: Some(w), .. } => out.push(w),
        Effect::Call { writes, .. } => out.extend(writes),
        Effect::If { then_trace, else_trace, .. } => then_trace.iter().chain(else_trace).for_each(|e| collect_writes(e, out)),
        Effect::For { body, .. } => body.iter().for_each(|e| collect_writes(e, out)),
        _ => {}
    }
}

/// The rendered conjuncts of a rendered condition `((a and b) and c)`.
fn conjunct_texts(text: &str) -> Vec<String> {
    fn split(text: &str, out: &mut Vec<String>) {
        if let Some(inner) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            // Find the top-level ` and ` inside the parentheses.
            let mut depth = 0i32;
            let bytes = inner.as_bytes();
            for i in 0..bytes.len() {
                match bytes[i] {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ if depth == 0 && inner[i..].starts_with(" and ") => {
                        split(&inner[..i], out);
                        split(&inner[i + 5..], out);
                        return;
                    }
                    _ => {}
                }
            }
        }
        out.push(text.to_string());
    }
    let mut out = Vec::new();
    split(text, &mut out);
    out
}
