//! Differential check for the flow rewrites in `optimize` (run on every repository spec in
//! the tests; [`rewrite_problems`] exposes it for runtime use).
//!
//! A flow is reduced to its *effect trace*: the ordered calls, queries, writes, spawns, assumes
//! and returns it performs, followed by the branch header's `calls`/`spawns` (run when the
//! branch completes), with every variable rendered as the binding it refers to (name plus the
//! source location of the `let`/parameter that bound it). Every effect is annotated with the
//! locks held while it runs, and writes and spawns with their *commit unit* (the top-level
//! `tx` they commit in, or none). Statement locations survive the rewrites, so a rewrite that
//! keeps the meaning of the flow keeps its trace, up to the deliberate differences each pass is
//! allowed to make:
//!
//! - constant `if`s are evaluated (folding them changes nothing);
//! - every `query` is traced with its filter (even when its binding is unused, since a query
//!   terminates with `NotFound` when no row matches), so a rewrite cannot drop a query or
//!   change which rows it selects;
//! - writes, spawns, assumes and queries may run under *more* locks (coalescing, outbox
//!   absorption);
//! - commit units may merge (coalescing adjacent `tx`s), and a spawn outside any `tx` may join
//!   one (outbox absorption), but a unit is never split and a write never enters or leaves a
//!   `tx`;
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

use super::call_effects::{ActionResolver, TypedCell, DELETED};
use super::{branch_label, dispatch_check, render_expr, SpecNames};
use crate::ast::*;

/// A lock held while an effect runs: the locked binding's id and its row type (the resource
/// itself for a table lock; `None` if unknown).
pub type HeldLock = (String, Option<String>);

/// The top-level `tx` an effect commits in, numbered in trace order; `None` outside any `tx`
/// (each such write commits on its own). A nested `tx` joins the enclosing one.
pub type CommitUnit = Option<usize>;

#[derive(Debug, Clone, PartialEq)]
pub enum Effect {
    /// A call, with the locks held while it runs and the cells the callee may write and touch
    /// (read or write), transitively.
    Call { text: String, locks: Vec<HeldLock>, writes: Vec<TypedCell>, touches: Vec<TypedCell> },
    /// A `query ...` statement (whether bound via `let` or bare): terminates with `NotFound`
    /// if no row matches, so neither its presence nor its filter may change.
    Query { text: String, locks: Vec<HeldLock> },
    /// An assignment, create, upsert or delete, with the cells it may write.
    Write { text: String, writes: Vec<TypedCell>, locks: Vec<HeldLock>, commit: CommitUnit },
    Spawn { text: String, locks: Vec<HeldLock>, commit: CommitUnit },
    /// An `assume`, with the `(row type, field)` reads of the condition.
    Assume { text: String, reads: Vec<(Option<String>, String)>, locks: Vec<HeldLock> },
    Return { text: String },
    If { cond: String, then_trace: Vec<Effect>, else_trace: Vec<Effect> },
    For { header: String, body: Vec<Effect> },
    /// The `calls`/`spawns` of a branch or handler header, run when it completes.
    Header { text: String },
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

    /// `by(col == value, col)` with values rendered through the bindings.
    fn render_filters(&self, cols: &[String], values: &[Option<Expr>]) -> String {
        let filters: Vec<String> = cols
            .iter()
            .zip(values)
            .map(|(c, v)| v.as_ref().map_or_else(|| c.clone(), |v| format!("{} == {}", c, self.render(v))))
            .collect();
        format!("by({})", filters.join(", "))
    }
}

/// One flow (an action branch, a `refine action` branch, or an event handler) as the trace sees it.
struct Flow<'s> {
    name: String,
    layer_idx: usize,
    owner_sys: Option<String>,
    params: &'s [ParamDecl],
    /// Conditions that hold before the body runs (an event handler's dispatch condition).
    entry_checks: Vec<Stmt>,
    body: &'s [Stmt],
    /// The header's `calls` and `spawns`, run when the body completes.
    header: Option<String>,
}

/// The effects of a branch or handler header that its body does not make itself:
/// `calls X spawns Y` run when the body completes. (Sema adds the body's own calls and spawns
/// to the header lists; those are traced where the body makes them, as the verifier reads it.)
/// `None` if there are none.
fn header_only_effects(
    body: &[Stmt],
    layer_idx: usize,
    owner_sys: Option<&str>,
    resolver: &ActionResolver,
    header_calls: &[String],
    header_spawns: &[String],
) -> Option<String> {
    let (mut body_calls, mut body_spawns) = (Vec::new(), Vec::new());
    collect_call_and_spawn_names(body, layer_idx, owner_sys, resolver, &mut body_calls, &mut body_spawns);

    let mut calls: Vec<String> = Vec::new();
    for c in header_calls {
        let canon = resolver.resolve_action_canon(layer_idx, owner_sys, c);
        if !body_calls.contains(&canon) && !calls.contains(&canon) {
            calls.push(canon);
        }
    }
    let mut spawns: Vec<String> = Vec::new();
    for s in header_spawns {
        let canon = resolver.resolve_event_canon(layer_idx, owner_sys, s);
        if !body_spawns.contains(&canon) && !spawns.contains(&canon) {
            spawns.push(canon);
        }
    }

    let mut parts = Vec::new();
    if !calls.is_empty() {
        parts.push(format!("calls {}", calls.join(", ")));
    }
    if !spawns.is_empty() {
        parts.push(format!("spawns {}", spawns.join(", ")));
    }
    (!parts.is_empty()).then(|| parts.join(" "))
}

/// Canonicalized callees and spawned events of a block, at any depth.
fn collect_call_and_spawn_names(
    stmts: &[Stmt],
    layer_idx: usize,
    owner_sys: Option<&str>,
    resolver: &ActionResolver,
    calls: &mut Vec<String>,
    spawns: &mut Vec<String>,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                calls.push(resolver.resolve_action_canon(layer_idx, owner_sys, callee));
            }
            StmtKind::Spawn { event_name, .. } => {
                spawns.push(resolver.resolve_event_canon(layer_idx, owner_sys, event_name));
            }
            StmtKind::If { then_body, else_body, .. } => {
                collect_call_and_spawn_names(then_body, layer_idx, owner_sys, resolver, calls, spawns);
                collect_call_and_spawn_names(else_body, layer_idx, owner_sys, resolver, calls, spawns);
            }
            StmtKind::ForQuery { body, .. } | StmtKind::Tx { body, .. } => {
                collect_call_and_spawn_names(body, layer_idx, owner_sys, resolver, calls, spawns);
            }
            _ => {}
        }
    }
}

/// Action-level (or `refine action`-level) header calls that NO branch body in `branches` makes.
fn action_header_only_calls(
    branches: &[Branch],
    decl_layer: usize,
    owner_sys: Option<&str>,
    header_calls: &[String],
    resolver: &ActionResolver,
) -> Vec<String> {
    let mut made_by_some_body = Vec::new();
    let mut unused_spawns = Vec::new();
    for b in branches {
        collect_call_and_spawn_names(
            &b.body,
            b.layer_idx,
            owner_sys,
            resolver,
            &mut made_by_some_body,
            &mut unused_spawns,
        );
    }
    let mut only = Vec::new();
    for c in header_calls {
        let canon = resolver.resolve_action_canon(decl_layer, owner_sys, c);
        if !made_by_some_body.contains(&canon) && !only.contains(&canon) {
            only.push(canon);
        }
    }
    only
}

/// Every flow of `spec` (actions, `refine action`s in unresolved multi-layer specs, and events).
fn flows<'s>(spec: &'s Spec, names: &SpecNames) -> Vec<Flow<'s>> {
    let mut out = Vec::new();

    for (aidx, a) in spec.actions.iter().enumerate() {
        let owner_sys = names.resolver.action_owners[aidx].clone();
        let act_canon = &names.resolver.action_canon_names[aidx];
        let header_only_calls = action_header_only_calls(
            &a.branches,
            a.layer_idx,
            owner_sys.as_deref(),
            &a.calls,
            &names.resolver,
        );
        let has_ok = a.branches.iter().any(|b| b.category == ErrorCategory::Ok);
        for b in &a.branches {
            let branch_calls: &[String] = if !has_ok || b.category == ErrorCategory::Ok {
                &header_only_calls
            } else {
                &[]
            };
            out.push(Flow {
                name: format!("{} :: {}", act_canon, branch_label(b)),
                layer_idx: b.layer_idx,
                owner_sys: owner_sys.clone(),
                params: &a.params,
                entry_checks: Vec::new(),
                body: &b.body,
                header: header_only_effects(
                    &b.body,
                    b.layer_idx,
                    owner_sys.as_deref(),
                    &names.resolver,
                    branch_calls,
                    &b.spawns,
                ),
            });
        }
    }

    for (ra_idx, ra) in spec.refine_actions.iter().enumerate() {
        let target_idx = names.resolver.resolve_action(ra.layer_idx, None, &ra.name);
        let owner_sys = target_idx
            .and_then(|i| names.resolver.action_owners[i].clone())
            .or_else(|| ra.name.split_once('.').map(|(s, _)| s.to_string()));
        let params: &[ParamDecl] = target_idx.map_or(&[], |i| spec.actions[i].params.as_slice());
        let canon = target_idx
            .map(|i| names.resolver.action_canon_names[i].clone())
            .unwrap_or_else(|| ra.name.clone());
        let header_only_calls = action_header_only_calls(
            &ra.branches,
            ra.layer_idx,
            owner_sys.as_deref(),
            &ra.calls,
            &names.resolver,
        );
        let has_ok = ra.branches.iter().any(|b| b.category == ErrorCategory::Ok);
        for b in &ra.branches {
            let branch_calls: &[String] = if !has_ok || b.category == ErrorCategory::Ok {
                &header_only_calls
            } else {
                &[]
            };
            out.push(Flow {
                name: format!("refine {}#{} :: {}", canon, ra_idx, branch_label(b)),
                layer_idx: b.layer_idx,
                owner_sys: owner_sys.clone(),
                params,
                entry_checks: Vec::new(),
                body: &b.body,
                header: header_only_effects(
                    &b.body,
                    b.layer_idx,
                    owner_sys.as_deref(),
                    &names.resolver,
                    branch_calls,
                    &b.spawns,
                ),
            });
        }
    }

    for e in &spec.events {
        let ev_canon = super::call_effects::canonical_member_name(&e.name, e.system_idx, &spec.systems);
        let owner_sys = super::call_effects::owner_system_name(&e.name, e.system_idx, &spec.systems);
        for h in &e.handlers {
            let combined_calls: Vec<String> = e.calls.iter().chain(&h.calls).cloned().collect();
            out.push(Flow {
                name: format!("{} :: on {}", ev_canon, h.state_name),
                layer_idx: e.layer_idx,
                owner_sys: owner_sys.clone(),
                params: &e.params,
                entry_checks: dispatch_check(spec, e, h).into_iter().collect(),
                body: &h.body,
                header: header_only_effects(
                    &h.body,
                    e.layer_idx,
                    owner_sys.as_deref(),
                    &names.resolver,
                    &combined_calls,
                    &h.spawns,
                ),
            });
        }
    }

    out
}

/// Compares every flow of `original` with its counterpart in `optimized` (the result of
/// `optimize_spec` on a clone of it) and explains each flow whose rewrite is not allowed.
/// Linear in the size of the flows, so cheap enough to run after every optimization.
pub fn rewrite_problems(original: &Spec, optimized: &Spec) -> Vec<String> {
    let (names_before, names_after) = (SpecNames::of(original), SpecNames::of(optimized));
    let (before, after) = (flows(original, &names_before), flows(optimized, &names_after));
    if before.len() != after.len() {
        return vec![format!("the rewrite changed the number of flows from {} to {}", before.len(), after.len())];
    }
    let mut problems = Vec::new();
    for (flow, flow_after) in before.into_iter().zip(after) {
        if flow.name != flow_after.name {
            problems.push(format!("flow {} became {}", flow.name, flow_after.name));
            continue;
        }
        let original_trace = flow_trace(&names_before, &flow);
        let rewritten_trace = flow_trace(&names_after, &flow_after);
        if let Some(problem) = trace_mismatch(&original_trace, &rewritten_trace) {
            problems.push(format!("{}: {problem}", flow.name));
        }
    }
    problems
}

/// The effect trace of a flow. All parameters are bound, so a later rebinding of a parameter
/// name is visible as a different id; the trace starts with the flow's entry checks and ends
/// with its header effects.
fn flow_trace(names: &SpecNames, flow: &Flow) -> Vec<Effect> {
    let mut scope = Scope::default();
    for p in flow.params {
        let row_type = match &p.ty {
            ValueType::Resource { name, .. } => Some(name.clone()),
            _ => None,
        };
        scope.bind(&p.name, p.loc, row_type);
    }
    let mut tracer = Tracer {
        names,
        layer_idx: flow.layer_idx,
        owner_sys: flow.owner_sys.as_deref(),
        next_commit_unit: 0,
    };
    let outside_tx = TxContext::default();
    let mut out = Vec::new();
    tracer.block(&flow.entry_checks, &mut scope, &outside_tx, &mut out);
    tracer.block(flow.body, &mut scope, &outside_tx, &mut out);
    out.extend(flow.header.clone().map(|text| Effect::Header { text }));
    out
}

/// The transaction an effect runs in: the locks held and the commit unit.
#[derive(Clone, Default)]
struct TxContext {
    locks: Vec<HeldLock>,
    commit: CommitUnit,
}

impl TxContext {
    fn sorted_locks(&self) -> Vec<HeldLock> {
        let mut held = self.locks.clone();
        held.sort();
        held
    }
}

struct Tracer<'n> {
    names: &'n SpecNames,
    layer_idx: usize,
    owner_sys: Option<&'n str>,
    next_commit_unit: usize,
}

impl Tracer<'_> {
    fn block(&mut self, stmts: &[Stmt], scope: &mut Scope, tx: &TxContext, out: &mut Vec<Effect>) {
        for st in stmts {
            self.stmt(st, scope, tx, out);
        }
    }

    fn stmt(&mut self, st: &Stmt, scope: &mut Scope, tx: &TxContext, out: &mut Vec<Effect>) {
        let names = self.names;
        let locks = tx.sorted_locks();
        match &st.kind {
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, .. } => {
                // Arguments are evaluated before the result is bound.
                let canon_callee = names.resolver.resolve_action_canon(self.layer_idx, self.owner_sys, callee);
                let call = format!("call {}({}) retries {} best_effort {}", canon_callee, scope.render_all(args), retries, best_effort);
                scope.bind(var_name, st.loc, names.returned_resource_of(self.layer_idx, self.owner_sys, callee));
                let access = names.call_access(self.layer_idx, self.owner_sys, callee);
                out.push(Effect::Call {
                    text: format!("{} = {}", scope.id(var_name), call),
                    locks,
                    writes: access.writes,
                    touches: access.touches,
                });
            }
            StmtKind::Call { callee, args, retries, best_effort, .. } => {
                let canon_callee = names.resolver.resolve_action_canon(self.layer_idx, self.owner_sys, callee);
                let access = names.call_access(self.layer_idx, self.owner_sys, callee);
                out.push(Effect::Call {
                    text: format!("call {}({}) retries {} best_effort {}", canon_callee, scope.render_all(args), retries, best_effort),
                    locks,
                    writes: access.writes,
                    touches: access.touches,
                })
            }
            StmtKind::Spawn { event_name, args, .. } => {
                let canon_event = names.resolver.resolve_event_canon(self.layer_idx, self.owner_sys, event_name);
                out.push(Effect::Spawn {
                    text: format!("spawn {}({})", canon_event, scope.render_all(args)),
                    locks,
                    commit: tx.commit,
                });
            }
            StmtKind::Assign { target_name, field_name, value } => out.push(Effect::Write {
                text: format!("{}.{} = {}", scope.id(target_name), field_name, scope.render(value)),
                writes: vec![(scope.row_type(target_name), field_name.clone())],
                locks,
                commit: tx.commit,
            }),
            StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                let is_upsert = matches!(st.kind, StmtKind::Upsert { .. });
                let fields_text: Vec<String> = fields.iter().map(|(f, v)| format!("{}: {}", f, scope.render(v))).collect();
                if let Some(v) = var_name {
                    scope.bind(v, st.loc, Some(res_name.clone()));
                }
                let bound = var_name.as_ref().map_or_else(String::new, |v| scope.id(v));
                // A create writes only its new row. An upsert may update an existing row of the
                // type: every field it sets and its state (as `collect_effects` models it), so
                // a re-check copied after it must not read those fields.
                let writes = if is_upsert {
                    fields.iter().map(|(f, _)| f.as_str()).chain(["state"]).map(|f| (Some(res_name.clone()), f.to_string())).collect()
                } else {
                    Vec::new()
                };
                out.push(Effect::Write {
                    text: format!("{} = {} {} {{ {} }}", bound, if is_upsert { "upsert" } else { "create" }, res_name, fields_text.join(", ")),
                    writes,
                    locks,
                    commit: tx.commit,
                });
            }
            StmtKind::Delete { target_name, by_key } => out.push(Effect::Write {
                text: match by_key {
                    Some(k) => format!("delete {} by {}", target_name, scope.render(k)),
                    None => format!("delete {}", scope.id(target_name)),
                },
                writes: vec![(None, DELETED.to_string())],
                locks,
                commit: tx.commit,
            }),
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                let filter_text = scope.render_filters(filter_cols, filter_values);
                if let Some(v) = var_name {
                    scope.bind(v, st.loc, Some(res_name.clone()));
                }
                let text = match var_name {
                    Some(v) => format!("{} = query {} {}", scope.id(v), res_name, filter_text),
                    None => format!("query {} {}", res_name, filter_text),
                };
                out.push(Effect::Query { text, locks });
            }
            StmtKind::Return { value } => out.push(Effect::Return { text: scope.render(value) }),
            StmtKind::Assume { cond } => {
                let mut reads = Vec::new();
                collect_typed_reads(cond, scope, &mut reads);
                out.push(Effect::Assume { text: scope.render(cond), reads, locks });
            }
            StmtKind::If { cond, then_body, else_body } => match cond.kind {
                ExprKind::BoolLit(b) => self.block(if b { then_body } else { else_body }, &mut scope.clone(), tx, out),
                _ => {
                    let (mut then_trace, mut else_trace) = (Vec::new(), Vec::new());
                    self.block(then_body, &mut scope.clone(), tx, &mut then_trace);
                    self.block(else_body, &mut scope.clone(), tx, &mut else_trace);
                    out.push(Effect::If { cond: scope.render(cond), then_trace, else_trace });
                }
            },
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                let filters = scope.render_filters(filter_cols, filter_values);
                let mut body_scope = scope.clone();
                body_scope.bind(var_name, st.loc, Some(res_name.clone()));
                let header = format!("for {} in {} {}", body_scope.id(var_name), res_name, filters);
                let mut body_trace = Vec::new();
                self.block(body, &mut body_scope, tx, &mut body_trace);
                out.push(Effect::For { header, body: body_trace });
            }
            StmtKind::Tx { locks: tx_locks, body, .. } => {
                let mut inner = tx.clone();
                let layer_idx = self.layer_idx;
                inner.locks.extend(tx_locks.iter().map(|l| {
                    // A lock that is not a row variable names a whole table.
                    let row_type = scope.row_type(l).or_else(|| names.resource_visible(layer_idx, l).then(|| l.clone()));
                    (scope.id(l), row_type)
                }));
                if inner.commit.is_none() {
                    inner.commit = Some(self.next_commit_unit);
                    self.next_commit_unit += 1;
                }
                self.block(body, scope, &inner, out);
            }
            StmtKind::FnCall { name, args } => {
                out.push(Effect::Call {
                    text: format!("{}({})", name, scope.render_all(args)),
                    locks,
                    writes: Vec::new(),
                    touches: Vec::new(),
                });
            }
            StmtKind::ReturnQuery { res_name, filter_cols, filter_values } => {
                out.push(Effect::Call {
                    text: format!("return query {} ({:?}, {:?})", res_name, filter_cols, filter_values.len()),
                    locks,
                    writes: Vec::new(),
                    touches: Vec::new(),
                });
            }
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
    compare_traces(original, optimized, &mut Vec::new(), &mut CommitUnitMap::default())
}

/// Which commit unit of the optimized trace each commit unit of the original went to. Units
/// may merge (several original units map to one), never split (one original unit to several).
#[derive(Default)]
struct CommitUnitMap {
    original_to_optimized: HashMap<usize, usize>,
}

impl CommitUnitMap {
    /// May an effect committed in `original` be committed in `optimized`? A spawn may join a
    /// `tx` it was outside of (transactional outbox); a write may not, since that changes what
    /// commits atomically with it, and nothing may leave its `tx`.
    fn allows(&self, original: CommitUnit, optimized: CommitUnit, is_spawn: bool) -> bool {
        match (original, optimized) {
            (None, None) => true,
            (None, Some(_)) => is_spawn,
            (Some(_), None) => false,
            (Some(u), Some(v)) => self.original_to_optimized.get(&u).is_none_or(|&mapped| mapped == v),
        }
    }

    fn record(&mut self, original: CommitUnit, optimized: CommitUnit) {
        if let (Some(u), Some(v)) = (original, optimized) {
            self.original_to_optimized.insert(u, v);
        }
    }
}

/// `history` holds the assumes and writes already seen on this path (for re-check validity);
/// `units` is shared by all paths, since commit units are numbered across the whole flow.
fn compare_traces(original: &[Effect], optimized: &[Effect], history: &mut Vec<Effect>, units: &mut CommitUnitMap) -> Option<String> {
    let mut orig = original.iter().peekable();
    for opt in optimized {
        let Some(next) = orig.peek() else {
            return extra_assume_problem(opt, history).map(|p| format!("extra effect {:?}: {}", opt, p));
        };
        if let Some(problem) = compare_effect(next, opt, history, units) {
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

fn compare_effect(orig: &Effect, opt: &Effect, history: &[Effect], units: &mut CommitUnitMap) -> Option<String> {
    // Every lock of `small` is in `big`.
    let subset = |small: &[HeldLock], big: &[HeldLock]| small.iter().all(|l| big.contains(l));
    let ok = match (orig, opt) {
        (Effect::Call { text: a, locks: la, touches, .. }, Effect::Call { text: b, locks: lb, .. }) => {
            if a == b && subset(lb, la) && !call_lost_needed_lock(la, lb, touches) {
                true
            } else {
                return Some(format!("{:?} became {:?} (a call may only lose locks on rows the callee does not touch)", orig, opt));
            }
        }
        (Effect::Write { text: a, locks: la, commit: ua, .. }, Effect::Write { text: b, locks: lb, commit: ub, .. })
        | (Effect::Spawn { text: a, locks: la, commit: ua }, Effect::Spawn { text: b, locks: lb, commit: ub }) => {
            if a != b || !subset(la, lb) {
                false
            } else if !units.allows(*ua, *ub, matches!(orig, Effect::Spawn { .. })) {
                return Some(format!(
                    "{:?} became {:?} (a transaction may only merge with others, not split or lose a write)",
                    orig, opt
                ));
            } else {
                units.record(*ua, *ub);
                true
            }
        }
        // A check or a read that ran under a lock must keep it: without it the condition or the
        // selected rows can change before the writes that rely on them.
        (Effect::Assume { text: a, locks: la, .. }, Effect::Assume { text: b, locks: lb, .. })
        | (Effect::Query { text: a, locks: la }, Effect::Query { text: b, locks: lb }) => a == b && subset(la, lb),
        (Effect::Return { text: a }, Effect::Return { text: b }) | (Effect::Header { text: a }, Effect::Header { text: b }) => a == b,
        (Effect::If { cond: a, then_trace: at, else_trace: ae }, Effect::If { cond: b, then_trace: bt, else_trace: be }) => {
            if a != b {
                false
            } else {
                return compare_traces(at, bt, &mut history.to_vec(), units)
                    .or_else(|| compare_traces(ae, be, &mut history.to_vec(), units));
            }
        }
        (Effect::For { header: a, body: ab }, Effect::For { header: b, body: bb }) => {
            if a != b {
                false
            } else {
                return compare_traces(ab, bb, &mut history.to_vec(), units);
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
    let Effect::Assume { text, reads, .. } = effect else {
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
        Effect::Write { writes, .. } => out.extend(writes),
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
