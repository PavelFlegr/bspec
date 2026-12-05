//! Effect summaries of whole flows for the syntactic checks: what an action or event does,
//! including through the actions it calls (body `call`s and header `calls`) and the events it
//! spawns (body `spawn`s and header `spawns`). The checks that must see through calls and
//! spawns (idempotency by dispatch, non-idempotent dependencies, dangling references, sagas,
//! dual writes, PII egress, timeout budgets) all read these instead of walking callees
//! themselves.
//!
//! Computed once per spec as a fixpoint over the call/spawn graph: summaries are sets of
//! facts over finitely many rows, cells, types and events that only grow, so (mutually)
//! recursive calls and spawn cycles terminate. Anything that could grow without bound along a
//! cycle (a call path for a message) is computed after the fixpoint instead (`EgressRoutes`).
//! Names are resolved flat per flow (sema forbids reusing a binding name within one flow).
//!
//! Also home of the two shared views of a flow every syntactic check should use instead of
//! walking `Branch::body` itself:
//! - `BranchEffects`: what one branch or handler runs, header `calls` / `spawns` included, so a
//!   header-only effect cannot be overlooked by one check while the summaries count it;
//! - `PathPosition` (`walk_positions`): whether a statement runs whenever another one does,
//!   accounting for `if` guards, loops that may run zero times and earlier `return`s.

use std::collections::HashMap;
use std::hash::Hash;
use std::time::Instant;

use super::symexec::Cell;
use super::{block_always_returns, push_unique};
use crate::ast::*;
use crate::smt::FastSet;

/// Which row a write or argument denotes, relative to the summarized flow.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum RowRef {
    /// The row passed as the flow's `i`-th parameter.
    Param(usize),
    /// The row a `ref` field (index `.1`) of row parameter `.0` points at (`call Debit(c.acct)`).
    ParamRef(usize, usize),
    /// Some row of the type the flow selected by value (query, loop, call result, keyed
    /// delete, upsert): any row of the type, including the caller's.
    Selected(usize),
    /// A row of the type the flow created.
    Created(usize),
}

/// Rows of `referencing` whose `ref` field `field` points at a deleted row, all deleted in the
/// same commit: the cascade that keeps the delete from leaving dangling references.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Cascade {
    /// The parameter whose referencing rows are deleted; `None` when every row of
    /// `referencing` is deleted (then `field` is meaningless).
    pub param: Option<usize>,
    pub referencing: usize,
    pub field: usize,
}

#[derive(Clone, Default, PartialEq, Debug)]
pub(super) struct FlowSummary {
    /// Cells the flow writes before it returns: its own writes and those of its callees.
    pub writes: UniqueList<(RowRef, Cell)>,
    /// Rows the flow deletes before it returns (distinct from `Cell::Alive` in `writes`, which
    /// `upsert` also sets to `true`).
    pub deletes: UniqueList<RowRef>,
    /// Cells written later by the events it spawns (and their callees and spawns).
    pub later_writes: UniqueList<(RowRef, Cell)>,
    /// Types the flow creates rows of before it returns.
    pub creates: UniqueList<usize>,
    /// Types the events it spawns create rows of.
    pub later_creates: UniqueList<usize>,
    /// Every event the flow spawns, directly or through callees and spawned events.
    pub spawns: UniqueList<usize>,
    /// Events published outside a transaction that writes (see `README`, `DUAL_WRITE_HAZARD`):
    /// spawned outside any `tx` or in a `tx` without writes, named only in a branch header,
    /// or published by a callee called outside a writing `tx`.
    pub loose_spawns: UniqueList<usize>,
    /// Cascading deletes every `on Ok` branch makes unconditionally (directly or through an
    /// unconditional call). Settled in a second fixpoint, once the rest is (see
    /// `SpecSummary::settle_cascades`).
    pub cascades: Vec<Cascade>,
}

impl FlowSummary {
    /// Whether running the flow twice can do anything twice: write or create rows, now or
    /// through spawned events.
    pub fn has_effects(&self) -> bool {
        !self.writes.is_empty() || !self.later_writes.is_empty() || !self.creates.is_empty() || !self.later_creates.is_empty()
    }

    /// Whether the flow writes or creates rows before it returns (it commits them by then).
    pub fn commits_writes(&self) -> bool {
        !self.writes.is_empty() || !self.creates.is_empty()
    }

    fn absorb(&mut self, other: &FlowSummary) {
        self.writes.extend(&other.writes);
        self.deletes.extend(&other.deletes);
        self.later_writes.extend(&other.later_writes);
        self.creates.extend(&other.creates);
        self.later_creates.extend(&other.later_creates);
        self.spawns.extend(&other.spawns);
        self.loose_spawns.extend(&other.loose_spawns);
    }
}

/// The summaries of every action and event of a spec.
pub(super) struct SpecSummary {
    pub actions: Vec<FlowSummary>,
    pub events: Vec<FlowSummary>,
    /// Per action: the longest chain of downstream timeouts one execution waits for (see
    /// `critical_paths`).
    pub critical_paths: Vec<CriticalPath>,
    /// Per action: the most transactions one execution commits, its callees' included (see
    /// `sequential_txs`).
    pub committed_txs: Vec<TxSequence>,
    /// Which parameters reach external systems, and how (see `EgressRoutes`).
    egress: EgressRoutes,
    /// Per action, per branch: what the branch runs (see `BranchEffects`).
    action_branches: Vec<Vec<BranchEffects>>,
    /// Per event, per handler: what the handler runs.
    event_handlers: Vec<Vec<BranchEffects>>,
}

impl SpecSummary {
    /// Summarizes every flow of `spec`. Past `deadline` it stops early and returns partial
    /// summaries: the caller must not start checks then (`Verifier::run` does not).
    pub fn build(spec: &Spec, deadline: Option<Instant>) -> Self {
        let mut summary = SpecSummary {
            actions: spec.actions.iter().map(|_| FlowSummary::default()).collect(),
            events: spec.events.iter().map(|_| FlowSummary::default()).collect(),
            critical_paths: Vec::new(),
            committed_txs: Vec::new(),
            egress: EgressRoutes::default(),
            action_branches: spec.actions.iter().map(|a| action_branch_effects(a)).collect(),
            event_handlers: spec.events.iter().map(|e| event_handler_effects(e)).collect(),
        };
        let out_of_time = || crate::smt::cancellation::should_stop() || deadline.is_some_and(|d| Instant::now() >= d);
        let order = summary.callees_first_order(spec);
        loop {
            if out_of_time() {
                return summary;
            }
            let mut changed = false;
            for &flow in &order {
                if out_of_time() {
                    return summary;
                }
                match flow {
                    Flow::Action(aidx) => {
                        let next = summary.summarize_action(spec, aidx);
                        if next != summary.actions[aidx] {
                            summary.actions[aidx] = next;
                            changed = true;
                        }
                    }
                    Flow::Event(eidx) => {
                        let next = summary.summarize_event(spec, eidx);
                        if next != summary.events[eidx] {
                            summary.events[eidx] = next;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if !summary.settle_cascades(spec, &order, &out_of_time) || out_of_time() {
            return summary;
        }
        summary.critical_paths = critical_paths(spec, &summary);
        if out_of_time() {
            return summary;
        }
        summary.committed_txs = committed_txs(spec, &summary);
        if out_of_time() {
            return summary;
        }
        summary.egress = EgressRoutes::compute(spec, &summary);
        summary
    }

    /// The least fixpoint of the actions' `cascades`, once every other fact has settled.
    /// Cascades are not monotone in the other facts (a callee that turns out to create
    /// referencing rows voids a cascade), so iterating them together with the rest could keep
    /// a cascade a cycle only supported by itself, or never settle; with the creates fixed,
    /// more callee cascades only ever give more cascades, so starting from none terminates at
    /// the fewest cascades consistent with the call graph (fewest: a missed cascade is reported,
    /// a wrongly assumed one would hide a dangling reference). Returns `false` when cut short.
    fn settle_cascades(&mut self, spec: &Spec, order: &[Flow], out_of_time: &impl Fn() -> bool) -> bool {
        loop {
            if out_of_time() {
                return false;
            }
            let mut changed = false;
            for &flow in order {
                let Flow::Action(aidx) = flow else { continue };
                let next = self.ok_cascades(spec, aidx);
                if next != self.actions[aidx].cascades {
                    self.actions[aidx].cascades = next;
                    changed = true;
                }
            }
            if !changed {
                return true;
            }
        }
    }

    /// Every action and event, each after the flows it calls or spawns (DFS postorder; within
    /// a cycle, an arbitrary but fixed order). Summarizing in this order lets a round see the
    /// callees' summaries of the same round, so an acyclic chain of N calls settles in one round
    /// instead of N (each round costs the summed summary sizes).
    fn callees_first_order(&self, spec: &Spec) -> Vec<Flow> {
        let action_ids: HashMap<&str, usize> = spec.actions.iter().enumerate().map(|(i, a)| (a.name.as_str(), i)).collect();
        let event_ids: HashMap<&str, usize> = spec.events.iter().enumerate().map(|(i, e)| (e.name.as_str(), i)).collect();
        let flows: Vec<Flow> = (0..spec.actions.len()).map(Flow::Action).chain((0..spec.events.len()).map(Flow::Event)).collect();
        let node = |flow: Flow| match flow {
            Flow::Action(i) => i,
            Flow::Event(i) => spec.actions.len() + i,
        };
        let successors: Vec<Vec<Flow>> = flows
            .iter()
            .map(|&flow| {
                let branches = match flow {
                    Flow::Action(i) => &self.action_branches[i],
                    Flow::Event(i) => &self.event_handlers[i],
                };
                let mut next = Vec::new();
                for branch in branches {
                    walk(branch.effects_last(), &mut |st| match &st.kind {
                        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                            next.extend(action_ids.get(callee.as_str()).map(|&i| Flow::Action(i)))
                        }
                        StmtKind::Spawn { event_name, .. } => next.extend(event_ids.get(event_name.as_str()).map(|&i| Flow::Event(i))),
                        _ => {}
                    });
                }
                next
            })
            .collect();

        // Iterative DFS (call chains may be long): a flow is emitted once all its successors are.
        let mut visited = vec![false; flows.len()];
        let mut order = Vec::with_capacity(flows.len());
        for &root in &flows {
            if visited[node(root)] {
                continue;
            }
            visited[node(root)] = true;
            let mut stack = vec![(root, 0usize)];
            while let Some((flow, next_child)) = stack.pop() {
                if let Some(&child) = successors[node(flow)].get(next_child) {
                    stack.push((flow, next_child + 1));
                    if !visited[node(child)] {
                        visited[node(child)] = true;
                        stack.push((child, 0));
                    }
                } else {
                    order.push(flow);
                }
            }
        }
        order
    }

    /// What branch `bidx` of action `aidx` runs.
    pub fn branch(&self, aidx: usize, bidx: usize) -> &BranchEffects {
        &self.action_branches[aidx][bidx]
    }

    /// What handler `hidx` of event `eidx` runs.
    pub fn handler(&self, eidx: usize, hidx: usize) -> &BranchEffects {
        &self.event_handlers[eidx][hidx]
    }

    /// The statements each branch of the action runs (`BranchEffects::stmts`), in branch order.
    pub fn branch_stmts(&self, aidx: usize) -> impl Iterator<Item = &[Stmt]> {
        self.action_branches[aidx].iter().map(BranchEffects::stmts)
    }

    /// `BranchEffects::effects_last` of each branch of the action, in branch order.
    pub fn branch_stmts_effects_last(&self, aidx: usize) -> impl Iterator<Item = &[Stmt]> {
        self.action_branches[aidx].iter().map(BranchEffects::effects_last)
    }

    /// `BranchEffects::effects_last` of each handler of the event, in handler order.
    pub fn handler_stmts_effects_last(&self, eidx: usize) -> impl Iterator<Item = &[Stmt]> {
        self.event_handlers[eidx].iter().map(BranchEffects::effects_last)
    }

    /// The statements each handler of the event runs, in handler order.
    pub fn handler_stmts(&self, eidx: usize) -> impl Iterator<Item = &[Stmt]> {
        self.event_handlers[eidx].iter().map(BranchEffects::stmts)
    }

    /// Whether a transaction body writes or creates rows, itself or through its callees.
    pub fn tx_writes(&self, spec: &Spec, body: &[Stmt]) -> bool {
        let mut writes = false;
        walk(body, &mut |st| {
            writes |= match &st.kind {
                StmtKind::Assign { .. } | StmtKind::Create { .. } | StmtKind::Upsert { .. } | StmtKind::Delete { .. } => true,
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                    self.action_named(spec, callee).is_some_and(FlowSummary::commits_writes)
                }
                _ => false,
            }
        });
        writes
    }

    pub fn action_named(&self, spec: &Spec, name: &str) -> Option<&FlowSummary> {
        spec.actions.iter().position(|a| a.name == name).map(|i| &self.actions[i])
    }

    /// The summary of one branch or handler (header effects included). Scans the header
    /// effects after the body, outside every `tx` (`effects_last`): the facts are a union over
    /// all paths, and a header call or spawn placed before a `return` inside a `tx` would
    /// otherwise seem to join that `tx` (e.g. pair a spawn with a commit it runs after).
    pub fn summarize_branch(&self, spec: &Spec, params: &[ParamDecl], branch: &BranchEffects) -> FlowSummary {
        let mut scanner = BodyScanner::new(self, spec, params);
        scanner.scan(branch.effects_last(), TxContext::None);
        scanner.out
    }

    /// Everything but the cascades (see `settle_cascades`), which are carried over.
    fn summarize_action(&self, spec: &Spec, aidx: usize) -> FlowSummary {
        let act = &spec.actions[aidx];
        let mut out = FlowSummary::default();
        for effects in &self.action_branches[aidx] {
            out.absorb(&self.summarize_branch(spec, &act.params, effects));
        }
        out.cascades.clone_from(&self.actions[aidx].cascades);
        out
    }

    /// The cascades every `on Ok` branch of the action makes unconditionally.
    fn ok_cascades(&self, spec: &Spec, aidx: usize) -> Vec<Cascade> {
        let act = &spec.actions[aidx];
        let mut ok_cascades: Option<Vec<Cascade>> = None;
        for (br, effects) in act.branches.iter().zip(&self.action_branches[aidx]) {
            if br.category == ErrorCategory::Ok {
                let cascades = self.unconditional_cascades(spec, &act.params, effects);
                ok_cascades = Some(match ok_cascades {
                    None => cascades,
                    Some(both) => both.into_iter().filter(|c| cascades.contains(c)).collect(),
                });
            }
        }
        ok_cascades.unwrap_or_default()
    }

    fn summarize_event(&self, spec: &Spec, eidx: usize) -> FlowSummary {
        let ev = &spec.events[eidx];
        let mut out = FlowSummary::default();
        for effects in &self.event_handlers[eidx] {
            out.absorb(&self.summarize_branch(spec, &ev.params, effects));
        }
        out
    }

    /// The call path along which a value passed as parameter `param` of `flow` reaches an
    /// action or event of an external system (`Core.Fwd -> Vendor.Send`), if it does.
    pub fn egress_path(&self, spec: &Spec, flow: Flow, param: usize) -> Option<String> {
        let (base, param_count) = match flow {
            Flow::Action(i) => (*self.egress.action_base.get(i)?, spec.actions.get(i)?.params.len()),
            Flow::Event(i) => (*self.egress.event_base.get(i)?, spec.events.get(i)?.params.len()),
        };
        self.egress.path(base, param, param_count)
    }

    /// Cascades a branch makes on every path that completes it, in terms of the flow's
    /// parameters. Header-only calls have no position in the branch, so they guarantee nothing.
    fn unconditional_cascades(&self, spec: &Spec, params: &[ParamDecl], branch: &BranchEffects) -> Vec<Cascade> {
        let rows = flow_row_vars(spec, params, branch.effects_last());
        // Header effects run after the body: rows they insert or re-point come after every cascade in it.
        let header_reattaches = self.reattach_sites(spec, &rows, branch.header_effects());
        let mut out = Vec::new();
        for site in self.cascade_sites(spec, &rows, branch.body()).into_iter().filter(|c| c.at.always_runs() && c.detach.is_none()) {
            if header_reattaches.iter().any(|r| r.touches(site.referencing, site.field)) {
                continue;
            }
            let param = match &site.target {
                None => None,
                Some(name) => match params.iter().position(|p| p.name == *name && resource_type(&p.ty).is_some()) {
                    Some(k) => Some(k),
                    None => continue, // a row the flow found itself: callers cannot name it
                },
            };
            push_unique(&mut out, Cascade { param, referencing: site.referencing, field: site.field });
        }
        out
    }

    /// Every cascade `stmts` make, with its position: loops that delete or detach each row they
    /// visit (`loop_cascade`), and calls to actions whose every `on Ok` branch cascades
    /// unconditionally. A `try call` or a call to a `best_effort` action may fail without
    /// failing the caller, so it guarantees nothing; neither does a cascade for a callee
    /// parameter the caller passes something other than a row name for, nor one followed (in
    /// `stmts`) by an insert (`create`/`upsert`/callee `creates`) or `ref`-field write of the
    /// referencing type/field: the new or updated row may point at the deleted one again. Inside
    /// a loop, "followed" means anywhere in a loop body enclosing both: a write before the
    /// cascade runs again in the next iteration, after this iteration's cascade.
    pub fn cascade_sites(&self, spec: &Spec, rows: &[(String, usize)], stmts: &[Stmt]) -> Vec<CascadeSite> {
        let reattaches = self.reattach_sites(spec, rows, stmts);
        let mut sites = self.cascade_sites_ignoring_inserts(spec, rows, stmts);
        sites.retain(|site| {
            !reattaches.iter().any(|r| {
                r.may_reattach_to(site.referencing, site.field, site.target.as_deref(), stmts)
                    && Some(r.loc) != site.detach_assign_loc
                    && (r.at.comes_after(&site.at) || r.at.shares_loop_with(&site.at))
            })
        });
        sites
    }

    /// Where `stmts` may introduce a reference to a row: `create`, `upsert`, assignments to
    /// `ref` fields, and calls to actions that create rows or write `ref` fields.
    pub fn reattach_sites(&self, spec: &Spec, rows: &[(String, usize)], stmts: &[Stmt]) -> Vec<ReattachSite> {
        let resource_named = |name: &str| spec.resources.iter().position(|r| r.name == name);
        let row_res = |name: &str| rows.iter().rev().find(|(n, _)| n == name).map(|(_, r)| *r);
        let mut sites = Vec::new();
        walk_positions(stmts, &mut |st, at| match &st.kind {
            StmtKind::Create { res_name, .. } | StmtKind::Upsert { res_name, .. } => {
                if let Some(referencing) = resource_named(res_name) {
                    sites.push(ReattachSite { referencing, field: None, target_row: None, loc: st.loc, at: at.clone() });
                }
            }
            StmtKind::Assign { target_name, field_name, value } => {
                let Some(referencing) = row_res(target_name) else { return };
                let Some(fidx) = spec.resources[referencing].fields.iter().position(|f| f.name == *field_name) else { return };
                if ref_target(spec, referencing, fidx).is_some() {
                    let target_row = match &value.kind {
                        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } if row_res(name).is_some() => {
                            Some(name.clone())
                        }
                        _ => None,
                    };
                    sites.push(ReattachSite { referencing, field: Some(fidx), target_row, loc: st.loc, at: at.clone() });
                }
            }
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) else { return };
                let summary = &self.actions[cidx];
                let callee_params = &spec.actions[cidx].params;
                for &referencing in &summary.creates {
                    sites.push(ReattachSite { referencing, field: None, target_row: None, loc: st.loc, at: at.clone() });
                }
                for &(row, cell) in &summary.writes {
                    let Cell::Field(fidx) = cell else { continue };
                    let Some(referencing) = row_type(spec, callee_params, row) else { continue };
                    if ref_target(spec, referencing, fidx).is_some() {
                        sites.push(ReattachSite { referencing, field: Some(fidx), target_row: None, loc: st.loc, at: at.clone() });
                    }
                }
            }
            _ => {}
        });
        sites
    }

    fn cascade_sites_ignoring_inserts(&self, spec: &Spec, rows: &[(String, usize)], stmts: &[Stmt]) -> Vec<CascadeSite> {
        let mut sites = Vec::new();
        walk_positions(stmts, &mut |st, at| match &st.kind {
            StmtKind::ForQuery { .. } => {
                if let Some(c) = loop_cascade(spec, rows, stmts, st, at) {
                    let target = c.target.map(str::to_string);
                    sites.push(CascadeSite {
                        target,
                        referencing: c.referencing,
                        field: c.field,
                        detach: c.detach,
                        detach_assign_loc: c.detach_assign_loc,
                        at: at.clone(),
                    });
                }
            }
            StmtKind::Call { callee, args, best_effort: false, .. } | StmtKind::LetCall { callee, args, best_effort: false, .. } => {
                let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) else { return };
                if spec.actions[cidx].best_effort {
                    return;
                }
                for c in &self.actions[cidx].cascades {
                    let target = match c.param {
                        None => None,
                        Some(i) => match args.get(i).map(|a| &a.kind) {
                            Some(ExprKind::Ident { name, .. }) => Some(name.clone()),
                            _ => continue,
                        },
                    };
                    sites.push(CascadeSite {
                        target,
                        referencing: c.referencing,
                        field: c.field,
                        detach: None,
                        detach_assign_loc: None,
                        at: at.clone(),
                    });
                }
            }
            _ => {}
        });
        sites
    }
}

/// Where `stmts` may create a row or write a `ref` field (see `SpecSummary::reattach_sites`).
pub(super) struct ReattachSite {
    pub referencing: usize,
    /// `None` when a whole row is created/upserted (any `ref` field may point at the deleted row).
    pub field: Option<usize>,
    /// Row binding assigned on the RHS of a direct `ref`-field assignment (`c.acct = backup`).
    pub target_row: Option<String>,
    pub loc: SrcLoc,
    pub at: PathPosition,
}

impl ReattachSite {
    pub fn touches(&self, referencing: usize, field: usize) -> bool {
        self.referencing == referencing && (self.field.is_none() || self.field == Some(field))
    }

    /// Whether this site may point `referencing.field` back at `deleted_row` within `stmts`.
    /// Assigning `c.acct = backup` where `deleted != backup` dominates this site cannot reattach
    /// `c.acct` to `deleted`.
    pub fn may_reattach_to(
        &self,
        referencing: usize,
        field: usize,
        deleted_row: Option<&str>,
        stmts: &[Stmt],
    ) -> bool {
        if !self.touches(referencing, field) {
            return false;
        }
        if let (Some(deleted), Some(rhs)) = (deleted_row, self.target_row.as_deref()) {
            if deleted != rhs && dominating_row_neq(stmts, &self.at, deleted, rhs) {
                return false;
            }
        }
        true
    }
}

/// How a detaching loop re-points a `ref` field away from the deleted row.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum DetachTarget {
    /// Self-reference pointed at the loop row itself (`n.parent = n`).
    SelfRow,
    /// Pointed at another row variable proven distinct from the deleted row (`c.acct = backup`).
    OtherRow(String),
}

/// A cascade inside a block (see `SpecSummary::cascade_sites`): it deletes or detaches the
/// `referencing` rows whose `ref` field `field` points at row `target` (every `referencing` row
/// when `target` is `None`).
pub(super) struct CascadeSite {
    pub target: Option<String>,
    pub referencing: usize,
    pub field: usize,
    pub detach: Option<DetachTarget>,
    pub detach_assign_loc: Option<SrcLoc>,
    pub at: PathPosition,
}

/// What one branch or handler runs, in execution order: its body statements, with the header
/// effects no body statement makes as the bare statements they stand for (README "Header
/// calls and spawns") wherever the branch completes, i.e. at its end and before every
/// `return` (a path ending in a `return` completes the branch too):
/// - `call X` for each action-level header `calls X` that no branch body makes, in every
///   `on Ok` branch (every branch when there is none); for an event, each event-level or
///   handler-level header `calls X` its handler body does not make;
/// - then `spawn X` for each header `spawns X` the body does not make: a header spawn is
///   published when the branch completes, after its transactions commit.
///
/// A `return` inside a `tx` gets the effects there, inside the `tx`: the language has no
/// statement position after that commit, and a path must not skip them. They really run after
/// that commit, so checks that ask which `tx` a statement runs in use `effects_last` instead.
///
/// Sema lists the body's own calls and spawns in the header lists too; those are already in
/// the body at their real position.
pub(super) struct BranchEffects {
    stmts: Vec<Stmt>,
    body: Vec<Stmt>,
    /// The body, then the header effects once, at its end only (see `effects_last`).
    effects_last: Vec<Stmt>,
}

impl BranchEffects {
    /// Everything the branch runs, header effects included: what checks walk.
    pub fn stmts(&self) -> &[Stmt] {
        &self.stmts
    }

    /// Only the body's own statements. Header effects have no position in the branch, so a
    /// check that needs an effect to happen on every path (a cascade covering a delete) must
    /// not rely on them.
    pub fn body(&self) -> &[Stmt] {
        &self.body
    }

    /// The header effects alone (the statements `new` appends to the body).
    pub fn header_effects(&self) -> &[Stmt] {
        &self.effects_last[self.body.len()..]
    }

    /// The body, then the header effects once at its end, outside every `tx`: for walkers that
    /// collect what a flow may do regardless of paths and must not see the effects inside a
    /// `tx` (lock order: a header call holds none of the branch's locks; dangling references:
    /// a header call is no cascade of the delete's commit unit; `CROSS_SYSTEM_TX`: a header call
    /// runs after the commit; the summaries: a header spawn is not paired with a commit).
    pub fn effects_last(&self) -> &[Stmt] {
        &self.effects_last
    }

    fn new(body: &[Stmt], header_calls: &[&String], header_spawns: &[&String], calls_loc: SrcLoc, spawns_loc: SrcLoc) -> Self {
        let mut effects = Vec::new();
        for callee in header_calls {
            let kind = StmtKind::Call { callee: (*callee).clone(), args: Vec::new(), retries: 0, best_effort: false, has_arg_list: false, handlers: Vec::new() };
            effects.push(Stmt { loc: calls_loc, kind });
        }
        for event_name in header_spawns {
            let kind = StmtKind::Spawn { event_name: (*event_name).clone(), args: Vec::new(), has_arg_list: false };
            effects.push(Stmt { loc: spawns_loc, kind });
        }
        let mut stmts = with_effects_before_returns(body, &effects);
        stmts.extend(effects.iter().cloned());
        let mut effects_last = body.to_vec();
        effects_last.extend(effects);
        BranchEffects { stmts, body: body.to_vec(), effects_last }
    }
}

/// `stmts` with `effects` inserted before every `return`, nested ones included.
fn with_effects_before_returns(stmts: &[Stmt], effects: &[Stmt]) -> Vec<Stmt> {
    if effects.is_empty() {
        return stmts.to_vec();
    }
    let mut out = Vec::with_capacity(stmts.len());
    for st in stmts {
        let kind = match &st.kind {
            StmtKind::Return { .. } => {
                out.extend_from_slice(effects);
                st.kind.clone()
            }
            StmtKind::If { cond, then_body, else_body } => StmtKind::If {
                cond: cond.clone(),
                then_body: with_effects_before_returns(then_body, effects),
                else_body: with_effects_before_returns(else_body, effects),
            },
            StmtKind::Tx { label, locks, body } => {
                StmtKind::Tx { label: label.clone(), locks: locks.clone(), body: with_effects_before_returns(body, effects) }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => StmtKind::ForQuery {
                var_name: var_name.clone(),
                res_name: res_name.clone(),
                filter_cols: filter_cols.clone(),
                filter_values: filter_values.clone(),
                body: with_effects_before_returns(body, effects),
            },
            other => other.clone(),
        };
        out.push(Stmt { loc: st.loc, kind });
    }
    out
}

fn action_branch_effects(act: &ActionDecl) -> Vec<BranchEffects> {
    let made_by_some_body: Vec<&String> =
        act.branches.iter().flat_map(|b| body_call_and_spawn_names(&b.body).0).collect();
    let header_only_calls: Vec<&String> = act.calls.iter().filter(|c| !made_by_some_body.contains(c)).collect();
    let has_ok_branch = act.branches.iter().any(|b| b.category == ErrorCategory::Ok);
    act.branches
        .iter()
        .map(|br| {
            let makes_header_calls = !has_ok_branch || br.category == ErrorCategory::Ok;
            let calls: &[&String] = if makes_header_calls { &header_only_calls } else { &[] };
            let body_spawns = body_call_and_spawn_names(&br.body).1;
            let spawns: Vec<&String> = br.spawns.iter().filter(|e| !body_spawns.contains(e)).collect();
            BranchEffects::new(&br.body, calls, &spawns, act.loc, br.loc)
        })
        .collect()
}

/// Unlike an action's header `calls` (where sema also lists every branch body's calls, so
/// only a call no body makes is known to be header-only), an event's own `calls` list holds
/// just what its header says: sema adds a handler's body calls to that handler's list. So an
/// event-level `calls X` is run by every handler whose body does not make it, whatever the
/// other handlers do.
fn event_handler_effects(ev: &EventDecl) -> Vec<BranchEffects> {
    ev.handlers
        .iter()
        .map(|h| {
            let (body_calls, body_spawns) = body_call_and_spawn_names(&h.body);
            let mut calls: Vec<&String> = Vec::new();
            for c in ev.calls.iter().chain(&h.calls).filter(|c| !body_calls.contains(c)) {
                push_unique(&mut calls, c);
            }
            let spawns: Vec<&String> = h.spawns.iter().filter(|e| !body_spawns.contains(e)).collect();
            BranchEffects::new(&h.body, &calls, &spawns, h.loc, h.loc)
        })
        .collect()
}

/// Where a statement sits on the paths through the block it was walked from
/// (`walk_positions`): what must happen for it to run.
#[derive(Clone, Debug)]
pub(super) struct PathPosition {
    /// The enclosing `if` arms (`(if, true)` for the then-arm) and loop bodies (`(loop,
    /// true)`: a loop may run zero times, so its body is conditional like an `if` arm).
    /// `tx` blocks are not guards.
    guards: Vec<(SrcLoc, bool)>,
    /// The enclosing loops (a subset of `guards`): statements in one loop body run in each
    /// other's later iterations too.
    loops: Vec<SrcLoc>,
    /// The statement's index in program (pre-)order.
    order: usize,
    /// How many `return`s come before it in program order: any of them may end the path first.
    returns_before: usize,
}

impl PathPosition {
    /// Whether the statement here runs on every path on which the one at `other` runs: it
    /// is under no guard `other` is not under, and it either comes first or no `return` lies
    /// between them.
    pub fn runs_whenever(&self, other: &PathPosition) -> bool {
        other.guards.starts_with(&self.guards) && (self.order < other.order || self.returns_before == other.returns_before)
    }

    /// Whether the statement here comes after the one at `other` in program order (both from
    /// the same walk).
    pub fn comes_after(&self, other: &PathPosition) -> bool {
        self.order > other.order
    }

    /// Whether both statements are in the body of one loop (from the same walk), so each may
    /// run after the other.
    pub fn shares_loop_with(&self, other: &PathPosition) -> bool {
        self.loops.iter().any(|l| other.loops.contains(l))
    }

    /// Whether the statement runs on every path through the walked block.
    pub fn always_runs(&self) -> bool {
        self.guards.is_empty() && self.returns_before == 0
    }
}

/// Visits every statement (nested ones included) in program order with its position.
pub(super) fn walk_positions<'s>(stmts: &'s [Stmt], visit: &mut impl FnMut(&'s Stmt, &PathPosition)) {
    let mut at = PathPosition { guards: Vec::new(), loops: Vec::new(), order: 0, returns_before: 0 };
    walk_positions_from(stmts, &mut at, visit);
}

fn walk_positions_from<'s>(stmts: &'s [Stmt], at: &mut PathPosition, visit: &mut impl FnMut(&'s Stmt, &PathPosition)) {
    for st in stmts {
        visit(st, at);
        at.order += 1;
        match &st.kind {
            StmtKind::Return { .. } => at.returns_before += 1,
            StmtKind::Tx { body, .. } => walk_positions_from(body, at, visit),
            StmtKind::ForQuery { body, .. } => {
                at.guards.push((st.loc, true));
                at.loops.push(st.loc);
                walk_positions_from(body, at, visit);
                at.loops.pop();
                at.guards.pop();
            }
            StmtKind::If { then_body, else_body, .. } => {
                for (arm, taken) in [(then_body, true), (else_body, false)] {
                    at.guards.push((st.loc, taken));
                    walk_positions_from(arm, at, visit);
                    at.guards.pop();
                }
            }
            _ => {}
        }
    }
}

/// An action or event, by index.
#[derive(Clone, Copy)]
pub(super) enum Flow {
    Action(usize),
    Event(usize),
}

/// Where a statement runs relative to transactions, for `loose_spawns`.
#[derive(Clone, Copy, PartialEq)]
enum TxContext {
    None,
    /// Inside a top-level `tx` that writes (directly or through a callee).
    Writing,
    /// Inside a top-level `tx` without writes: commits nothing a spawn could be paired with.
    ReadOnly,
}

struct BodyScanner<'s> {
    summary: &'s SpecSummary,
    spec: &'s Spec,
    params: &'s [ParamDecl],
    scope: HashMap<&'s str, RowRef>,
    out: FlowSummary,
}

impl<'s> BodyScanner<'s> {
    fn new(summary: &'s SpecSummary, spec: &'s Spec, params: &'s [ParamDecl]) -> Self {
        let mut scope = HashMap::new();
        for (i, p) in params.iter().enumerate() {
            if resource_type(&p.ty).is_some() {
                scope.insert(p.name.as_str(), RowRef::Param(i));
            }
        }
        BodyScanner { summary, spec, params, scope, out: FlowSummary::default() }
    }

    fn resource_idx(&self, name: &str) -> Option<usize> {
        self.spec.resources.iter().position(|r| r.name == name)
    }

    fn write(&mut self, row: RowRef, cell: Cell) {
        self.out.writes.push((row, cell));
    }

    fn scan(&mut self, stmts: &'s [Stmt], tx: TxContext) {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign { target_name, field_name, .. } => {
                    if let Some(&row) = self.scope.get(target_name.as_str()) {
                        let ridx = row_type(self.spec, self.params, row);
                        if let Some(cell) = ridx.and_then(|t| field_cell(self.spec, t, field_name)) {
                            self.write(row, cell);
                        }
                    }
                }
                StmtKind::Delete { target_name, by_key: None } => {
                    if let Some(&row) = self.scope.get(target_name.as_str()) {
                        self.write(row, Cell::Alive);
                        self.out.deletes.push(row);
                    }
                }
                StmtKind::Delete { target_name, by_key: Some(_) } => {
                    if let Some(t) = self.resource_idx(target_name) {
                        self.write(RowRef::Selected(t), Cell::Alive);
                        self.out.deletes.push(RowRef::Selected(t));
                    }
                }
                StmtKind::Create { var_name, res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.out.creates.push(t);
                        if let Some(v) = var_name {
                            self.scope.insert(v, RowRef::Created(t));
                        }
                    }
                }
                StmtKind::Upsert { var_name, res_name, fields } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        // The upsert may update an existing row: any row of the type.
                        let row = RowRef::Selected(t);
                        self.out.creates.push(t);
                        self.write(row, Cell::State);
                        self.write(row, Cell::Alive);
                        for (fname, _) in fields {
                            if let Some(cell) = field_cell(self.spec, t, fname) {
                                self.write(row, cell);
                            }
                        }
                        if let Some(v) = var_name {
                            self.scope.insert(v, row);
                        }
                    }
                }
                StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.scope.insert(v, RowRef::Selected(t));
                    }
                }
                StmtKind::ForQuery { var_name, res_name, body, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.scope.insert(var_name, RowRef::Selected(t));
                    }
                    self.scan(body, tx);
                }
                StmtKind::Call { callee, args, .. } => self.call(callee, args, tx),
                StmtKind::LetCall { var_name, callee, args, .. } => {
                    self.call(callee, args, tx);
                    let returns = self.spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.as_ref());
                    if let Some(t) = returns.and_then(resource_type) {
                        self.scope.insert(var_name, RowRef::Selected(t));
                    }
                }
                StmtKind::Spawn { event_name, args, .. } => self.spawn(event_name, args, tx),
                StmtKind::If { then_body, else_body, .. } => {
                    self.scan(then_body, tx);
                    self.scan(else_body, tx);
                }
                StmtKind::Tx { body, .. } => {
                    // A nested `tx` joins the enclosing one.
                    let inner = match tx {
                        TxContext::None if self.tx_writes(body) => TxContext::Writing,
                        TxContext::None => TxContext::ReadOnly,
                        enclosing => enclosing,
                    };
                    self.scan(body, inner);
                }
                StmtKind::Query { var_name: None, .. } | StmtKind::Return { .. } | StmtKind::ReturnQuery { .. } | StmtKind::Assume { .. } | StmtKind::FnCall { .. } => {}
            }
        }
    }

    fn tx_writes(&self, body: &[Stmt]) -> bool {
        self.summary.tx_writes(self.spec, body)
    }

    /// Maps the callee's summary onto this flow (`args` empty for a header `calls`).
    fn call(&mut self, callee: &str, args: &[Expr], tx: TxContext) {
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == callee) else { return };
        let target = &self.summary.actions[cidx];
        let target_params = &self.spec.actions[cidx].params;
        for &(row, cell) in &target.writes {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                self.write(mapped, cell);
            }
        }
        for &row in &target.deletes {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                self.out.deletes.push(mapped);
            }
        }
        for &(row, cell) in &target.later_writes {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                self.out.later_writes.push((mapped, cell));
            }
        }
        for &t in &target.creates {
            self.out.creates.push(t);
        }
        for &t in &target.later_creates {
            self.out.later_creates.push(t);
        }
        for &e in &target.spawns {
            self.out.spawns.push(e);
        }
        if tx != TxContext::Writing {
            for &e in &target.loose_spawns {
                self.out.loose_spawns.push(e);
            }
        }
    }

    /// Records what the spawned event (and everything it calls and spawns) does later
    /// (`args` empty for a header `spawns`).
    fn spawn(&mut self, event_name: &str, args: &[Expr], tx: TxContext) {
        let Some(eidx) = self.spec.events.iter().position(|e| e.name == event_name) else { return };
        self.out.spawns.push(eidx);
        if tx != TxContext::Writing {
            self.out.loose_spawns.push(eidx);
        }
        let target = &self.summary.events[eidx];
        let target_params = &self.spec.events[eidx].params;
        for &(row, cell) in target.writes.iter().chain(&target.later_writes) {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                self.out.later_writes.push((mapped, cell));
            }
        }
        for &t in target.creates.iter().chain(&target.later_creates) {
            self.out.later_creates.push(t);
        }
        for &e in &target.spawns {
            self.out.spawns.push(e);
        }
    }

    /// The row of this flow that a target's `row` denotes when called with `args`.
    fn map_row(&self, row: RowRef, target_params: &[ParamDecl], args: &[Expr]) -> Option<RowRef> {
        match row {
            RowRef::Selected(_) | RowRef::Created(_) => Some(row),
            RowRef::Param(i) => {
                let fallback = resource_type(&target_params.get(i)?.ty).map(RowRef::Selected);
                args.get(i).and_then(|arg| self.arg_row(arg)).or(fallback)
            }
            RowRef::ParamRef(i, field) => {
                let param_type = resource_type(&target_params.get(i)?.ty)?;
                let referenced = ref_target(self.spec, param_type, field)?;
                match args.get(i).and_then(|arg| self.arg_row(arg)) {
                    Some(RowRef::Param(p)) => Some(RowRef::ParamRef(p, field)),
                    _ => Some(RowRef::Selected(referenced)),
                }
            }
        }
    }

    /// The row an argument expression denotes: a row name, or `x.f` for a `ref` field `f`.
    fn arg_row(&self, arg: &Expr) -> Option<RowRef> {
        match &arg.kind {
            ExprKind::Ident { name, .. } => self.scope.get(name.as_str()).copied(),
            ExprKind::Field { target, field_idx: Some(fidx), res_idx: Some(ridx), .. } => {
                let referenced = ref_target(self.spec, *ridx, *fidx)?;
                match &target.kind {
                    ExprKind::Ident { name, .. } => match self.scope.get(name.as_str()) {
                        Some(RowRef::Param(p)) => Some(RowRef::ParamRef(*p, *fidx)),
                        _ => Some(RowRef::Selected(referenced)),
                    },
                    _ => Some(RowRef::Selected(referenced)),
                }
            }
            _ => None,
        }
    }
}

/// Where values passed in flow parameters reach an action or event of an external system
/// (`PII_EGRESS`), with a shortest call path per parameter for the message.
///
/// Computed once, after the summaries settle, by a breadth-first search over (flow,
/// parameter) nodes: a node is a source when the flow passes the parameter (in an argument
/// expression mentioning it) to an external target, and forwards to the target's parameter
/// node when it passes it to an internal one. Searching backwards from every source at once
/// labels each node with its first hop on a shortest route. (Building the paths in the
/// summary fixpoint instead never settled on a call cycle: every round prefixed one more hop.)
#[derive(Default)]
struct EgressRoutes {
    /// The node of each action's first parameter (the others follow it).
    action_base: Vec<usize>,
    /// The node of each event's first parameter.
    event_base: Vec<usize>,
    /// Per node: the first hop of a shortest route to an external system, if any.
    next_hop: Vec<Option<EgressHop>>,
}

#[derive(Clone)]
struct EgressHop {
    /// The action or event the value is passed to.
    target: String,
    /// The target's parameter node the value goes on from; `None` when the target is external.
    then: Option<usize>,
}

impl EgressRoutes {
    fn compute(spec: &Spec, summary: &SpecSummary) -> Self {
        let mut routes = EgressRoutes::default();
        let mut nodes = 0;
        for act in &spec.actions {
            routes.action_base.push(nodes);
            nodes += act.params.len();
        }
        for ev in &spec.events {
            routes.event_base.push(nodes);
            nodes += ev.params.len();
        }
        let mut next_hop: Vec<Option<EgressHop>> = vec![None; nodes];
        // Per node: the (node, target) pairs that pass their value on to it.
        let mut forwarded_from: Vec<Vec<(usize, &String)>> = vec![Vec::new(); nodes];
        let mut frontier = std::collections::VecDeque::new();
        let flows = spec
            .actions
            .iter()
            .zip(&routes.action_base)
            .zip(&summary.action_branches)
            .map(|((a, &base), branches)| (&a.params, base, branches))
            .chain(spec.events.iter().zip(&routes.event_base).zip(&summary.event_handlers).map(|((e, &base), handlers)| (&e.params, base, handlers)));
        for (params, base, branches) in flows {
            for branch in branches {
                walk(branch.effects_last(), &mut |st| {
                    let (target, args) = match &st.kind {
                        StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => (callee, args),
                        StmtKind::Spawn { event_name, args, .. } => (event_name, args),
                        _ => return,
                    };
                    let Some((target_base, target_params, target_system)) = routes.target_of(spec, st, target) else { return };
                    let external = target_system.is_some_and(|s| is_external_system(spec, s));
                    for (i, arg) in args.iter().enumerate() {
                        for (p, _) in params.iter().enumerate().filter(|(_, param)| mentions_ident(arg, &param.name)) {
                            let source = base + p;
                            if external {
                                if next_hop[source].is_none() {
                                    next_hop[source] = Some(EgressHop { target: target.clone(), then: None });
                                    frontier.push_back(source);
                                }
                            } else if i < target_params {
                                forwarded_from[target_base + i].push((source, target));
                            }
                        }
                    }
                });
            }
        }
        while let Some(node) = frontier.pop_front() {
            for &(source, target) in &forwarded_from[node] {
                if next_hop[source].is_none() {
                    next_hop[source] = Some(EgressHop { target: target.clone(), then: Some(node) });
                    frontier.push_back(source);
                }
            }
        }
        routes.next_hop = next_hop;
        routes
    }

    /// The first parameter node, parameter count and system of the action or event a `call`
    /// or `spawn` statement names.
    fn target_of(&self, spec: &Spec, st: &Stmt, name: &str) -> Option<(usize, usize, Option<usize>)> {
        if let StmtKind::Spawn { .. } = st.kind {
            let i = spec.events.iter().position(|e| e.name == name)?;
            Some((self.event_base[i], spec.events[i].params.len(), spec.events[i].system_idx))
        } else {
            let i = spec.actions.iter().position(|a| a.name == name)?;
            Some((self.action_base[i], spec.actions[i].params.len(), spec.actions[i].system_idx))
        }
    }

    /// The route from parameter `param` (of `param_count`) of the flow whose first parameter
    /// node is `base`, as `A -> B -> External`.
    fn path(&self, base: usize, param: usize, param_count: usize) -> Option<String> {
        if param >= param_count {
            return None;
        }
        let mut hops = Vec::new();
        let mut node = Some(base + param);
        while let Some(n) = node {
            let hop = self.next_hop.get(n)?.as_ref()?;
            hops.push(hop.target.as_str());
            node = hop.then;
        }
        Some(hops.join(" -> "))
    }
}

/// A loop that deletes or detaches every row it visits: `for c in query Card by(acct == a)
/// { delete c }`, `for c in query Card by(acct == a) { c.acct = backup }` (with `backup != a`),
/// or an unfiltered `for c in query Card { delete c }` (all rows). The `delete` or detach
/// assignment must run on every iteration (not under an `if`, a nested loop or after a `return`),
/// and the body must not `return` at all: the loop must visit every row. The loop itself may run
/// zero times: then no row references the deleted one.
pub(super) struct LoopCascade<'s> {
    /// The row name the filter compares the `ref` field with; `None` for an unfiltered loop.
    pub target: Option<&'s str>,
    pub referencing: usize,
    /// The filtered `ref` field (meaningless, and 0, for an unfiltered loop).
    pub field: usize,
    pub detach: Option<DetachTarget>,
    pub detach_assign_loc: Option<SrcLoc>,
}

pub(super) fn loop_cascade<'s>(
    spec: &Spec,
    rows: &[(String, usize)],
    enclosing_stmts: &[Stmt],
    st: &'s Stmt,
    loop_at: &PathPosition,
) -> Option<LoopCascade<'s>> {
    let StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } = &st.kind else { return None };
    let referencing = spec.resources.iter().position(|r| r.name == *res_name)?;
    let (mut deletes_each_row, mut may_exit_early) = (false, false);
    let mut unconditional_assigns: Vec<(&str, &Expr, SrcLoc)> = Vec::new();
    walk_positions(body, &mut |inner, at| {
        deletes_each_row |= at.always_runs() && matches!(&inner.kind, StmtKind::Delete { target_name, by_key: None } if target_name == var_name);
        if at.always_runs() {
            if let StmtKind::Assign { target_name, field_name, value } = &inner.kind {
                if target_name == var_name {
                    unconditional_assigns.push((field_name.as_str(), value, inner.loc));
                }
            }
        }
        may_exit_early |= matches!(inner.kind, StmtKind::Return { .. });
    });
    // A `return` anywhere in the body (even after the delete/detach) may end the loop after its
    // first rows, leaving the rest pointing at the deleted row.
    if may_exit_early {
        return None;
    }
    if deletes_each_row {
        return match (filter_cols.as_slice(), filter_values.as_slice()) {
            ([], _) => Some(LoopCascade { target: None, referencing, field: 0, detach: None, detach_assign_loc: None }),
            ([col], [Some(value)]) => {
                let field = spec.resources[referencing].fields.iter().position(|f| f.name == *col)?;
                ref_target(spec, referencing, field)?;
                match &value.kind {
                    ExprKind::Ident { name, .. } => {
                        Some(LoopCascade { target: Some(name), referencing, field, detach: None, detach_assign_loc: None })
                    }
                    _ => None,
                }
            }
            _ => None,
        };
    }
    // Detaching cascade: `for c in query Card by(acct == a) { c.acct = replacement }` where
    // `replacement` is proven distinct from `a` (or is `c` itself on a self-reference).
    let ([col], [Some(value)]) = (filter_cols.as_slice(), filter_values.as_slice()) else { return None };
    let ExprKind::Ident { name: target_row, .. } = &value.kind else { return None };
    let field = spec.resources[referencing].fields.iter().position(|f| f.name == *col)?;
    let target_res = ref_target(spec, referencing, field)?;
    let &(_, replacement, assign_loc) = unconditional_assigns.iter().rev().find(|&&(f, _, _)| f == col)?;
    let ExprKind::Ident { name: rep_name, state_val_idx: None, system_idx: None, .. } = &replacement.kind else { return None };
    if rep_name == var_name && referencing == target_res {
        return Some(LoopCascade {
            target: Some(target_row),
            referencing,
            field,
            detach: Some(DetachTarget::SelfRow),
            detach_assign_loc: Some(assign_loc),
        });
    }
    let rep_res = rows.iter().rev().find(|(n, _)| n == rep_name).map(|(_, r)| *r)?;
    if rep_res != target_res || rep_name == target_row {
        return None;
    }
    if !dominating_row_neq(enclosing_stmts, loop_at, target_row, rep_name) {
        return None;
    }
    Some(LoopCascade {
        target: Some(target_row),
        referencing,
        field,
        detach: Some(DetachTarget::OtherRow(rep_name.clone())),
        detach_assign_loc: Some(assign_loc),
    })
}

/// Whether `a != b` is guaranteed at `target_at` within `stmts`: via a dominating `assume`, an
/// enclosing `if` guard, an earlier `if a == b { return ... }`, or a fresh `create` binding one
/// of the two rows outside any shared loop.
fn dominating_row_neq(stmts: &[Stmt], target_at: &PathPosition, a: &str, b: &str) -> bool {
    let mut proven = false;
    walk_positions(stmts, &mut |st, at| {
        if proven || at.order >= target_at.order {
            return;
        }
        match &st.kind {
            StmtKind::Assume { cond } if at.runs_whenever(target_at) => {
                proven |= expr_implies_neq(cond, a, b);
            }
            StmtKind::Create { var_name: Some(v), .. }
                if at.runs_whenever(target_at) && !at.shares_loop_with(target_at) && (v == a || v == b) =>
            {
                proven = true;
            }
            StmtKind::If { cond, then_body, else_body } => {
                if target_at.guards.contains(&(st.loc, true)) && expr_implies_neq(cond, a, b) {
                    proven = true;
                } else if target_at.guards.contains(&(st.loc, false)) && holds_when_equal(cond, a, b) {
                    proven = true;
                } else if target_at.guards.starts_with(&at.guards) {
                    if holds_when_equal(cond, a, b) && block_always_returns(then_body) {
                        proven = true;
                    } else if expr_implies_neq(cond, a, b) && block_always_returns(else_body) {
                        proven = true;
                    }
                }
            }
            _ => {}
        }
    });
    proven
}

/// Whether `e` implies `a != b`.
fn expr_implies_neq(e: &Expr, a: &str, b: &str) -> bool {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => expr_implies_neq(lhs, a, b) || expr_implies_neq(rhs, a, b),
        ExprKind::Binary { op: BinaryOp::Or, lhs, rhs } => expr_implies_neq(lhs, a, b) && expr_implies_neq(rhs, a, b),
        ExprKind::Binary { op: BinaryOp::Neq, lhs, rhs } => pair_matches_idents(lhs, rhs, a, b),
        ExprKind::Unary { op: UnaryOp::Not, operand } => holds_when_equal(operand, a, b),
        _ => false,
    }
}

/// Whether `a == b` implies `e` (contrapositively, `!e` implies `a != b`).
fn holds_when_equal(e: &Expr, a: &str, b: &str) -> bool {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Or, lhs, rhs } => holds_when_equal(lhs, a, b) || holds_when_equal(rhs, a, b),
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => holds_when_equal(lhs, a, b) && holds_when_equal(rhs, a, b),
        ExprKind::Binary { op: BinaryOp::Eq, lhs, rhs } => pair_matches_idents(lhs, rhs, a, b),
        ExprKind::Unary { op: UnaryOp::Not, operand } => expr_implies_neq(operand, a, b),
        _ => false,
    }
}

fn pair_matches_idents(lhs: &Expr, rhs: &Expr, a: &str, b: &str) -> bool {
    let (ExprKind::Ident { name: l, .. }, ExprKind::Ident { name: r, .. }) = (&lhs.kind, &rhs.kind) else { return false };
    (l == a && r == b) || (l == b && r == a)
}

/// Flat `(var_name, res_idx)` map for every resource binding in a flow (sema forbids shadowing
/// or reusing a binding name within one flow).
pub(super) fn flow_row_vars(spec: &Spec, params: &[ParamDecl], stmts: &[Stmt]) -> Vec<(String, usize)> {
    let mut rows = Vec::new();
    for p in params {
        if let Some(ridx) = resource_type(&p.ty) {
            rows.push((p.name.clone(), ridx));
        }
    }
    let res_idx = |name: &str| spec.resources.iter().position(|r| r.name == name);
    walk(stmts, &mut |st| match &st.kind {
        StmtKind::Create { var_name: Some(v), res_name, .. }
        | StmtKind::Upsert { var_name: Some(v), res_name, .. }
        | StmtKind::Query { var_name: Some(v), res_name, .. } => {
            if let Some(ridx) = res_idx(res_name) {
                rows.push((v.clone(), ridx));
            }
        }
        StmtKind::ForQuery { var_name, res_name, .. } => {
            if let Some(ridx) = res_idx(res_name) {
                rows.push((var_name.clone(), ridx));
            }
        }
        StmtKind::LetCall { var_name, callee, .. } => {
            let ret = spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.as_ref());
            if let Some(ridx) = ret.and_then(resource_type) {
                rows.push((var_name.clone(), ridx));
            }
        }
        _ => {}
    });
    rows
}

/// The longest chain of timeouts an action waits for, with its description.
#[derive(Clone, Default, Debug)]
pub(super) struct CriticalPath {
    pub ms: u64,
    /// The first `MAX_LISTED` calls on the path.
    pub chain: Vec<String>,
}

impl CriticalPath {
    const MAX_LISTED: usize = 16;

    fn push(&mut self, call: String) {
        if self.chain.len() < Self::MAX_LISTED {
            self.chain.push(call);
        }
    }
}

/// Per action, the worst-case time its branches wait on downstream calls: a call to an
/// action with a timeout costs that timeout per attempt; a call to one without a timeout
/// costs that action's own critical path per attempt (it waits for its callees). Branches
/// of an `if` take the longer arm; loop bodies count once. Call cycles count zero. Header
/// `calls` count like the calls they stand for (see `BranchEffects`).
fn critical_paths(spec: &Spec, summary: &SpecSummary) -> Vec<CriticalPath> {
    let mut walk = CallGraphWalk::new(spec, summary);
    let mut results = Vec::with_capacity(spec.actions.len());
    for aidx in 0..spec.actions.len() {
        walk.steps = 0;
        walk.cut_by_cycle = false;
        results.push(action_critical_path(&mut walk, aidx));
    }
    results
}

/// Memoized depth-first walk over the call graph for the per-action results computed after
/// the summaries (`critical_paths`, `committed_txs`). An action on the call stack counts as
/// doing nothing (a call cycle), and results truncated by an active call-stack cycle are not
/// cached in the shared memo so other entry points into the cycle still explore the full path.
struct CallGraphWalk<'s> {
    spec: &'s Spec,
    summary: &'s SpecSummary,
    critical: Vec<Option<CriticalPath>>,
    txs: Vec<Option<TxSequence>>,
    on_stack: Vec<bool>,
    cut_by_cycle: bool,
    steps: usize,
}

const MAX_CALL_WALK_STEPS: usize = 10_000;

impl<'s> CallGraphWalk<'s> {
    fn new(spec: &'s Spec, summary: &'s SpecSummary) -> Self {
        let n = spec.actions.len();
        CallGraphWalk {
            spec,
            summary,
            critical: vec![None; n],
            txs: (0..n).map(|_| None).collect(),
            on_stack: vec![false; n],
            cut_by_cycle: false,
            steps: 0,
        }
    }
}

fn action_critical_path(walk: &mut CallGraphWalk, aidx: usize) -> CriticalPath {
    if let Some(done) = &walk.critical[aidx] {
        return done.clone();
    }
    if walk.on_stack[aidx] || walk.steps >= MAX_CALL_WALK_STEPS {
        walk.cut_by_cycle = true;
        return CriticalPath::default();
    }
    walk.steps += 1;
    let outer_cut = std::mem::replace(&mut walk.cut_by_cycle, false);
    walk.on_stack[aidx] = true;
    let mut worst = CriticalPath::default();
    let summary = walk.summary;
    for stmts in summary.branch_stmts(aidx) {
        let path = body_critical_path(walk, stmts);
        if path.ms > worst.ms {
            worst = path;
        }
    }
    walk.on_stack[aidx] = false;
    if !walk.cut_by_cycle {
        walk.critical[aidx] = Some(worst.clone());
    }
    walk.cut_by_cycle |= outer_cut;
    worst
}

/// The critical path of one branch's statements (see `critical_paths`).
pub(super) fn body_critical_path_of(spec: &Spec, summary: &SpecSummary, stmts: &[Stmt]) -> CriticalPath {
    let mut walk = CallGraphWalk::new(spec, summary);
    walk.critical = summary.critical_paths.iter().cloned().map(Some).collect();
    body_critical_path(&mut walk, stmts)
}

fn body_critical_path(walk: &mut CallGraphWalk, stmts: &[Stmt]) -> CriticalPath {
    block_critical_path(walk, stmts).worst()
}

/// The critical paths of a block (see `PathCosts`).
fn block_critical_path(walk: &mut CallGraphWalk, stmts: &[Stmt]) -> PathCosts<CriticalPath> {
    let spec = walk.spec;
    let mut costs: PathCosts<CriticalPath> = PathCosts::start();
    for st in stmts {
        if costs.through.is_none() {
            break; // every path returned: the rest is unreachable
        }
        match &st.kind {
            StmtKind::Call { callee, retries, .. } | StmtKind::LetCall { callee, retries, .. } => {
                let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) else { continue };
                let attempts = 1 + u64::from(*retries);
                let times = if *retries > 0 { format!(" x{}", attempts) } else { String::new() };
                let mut call = CriticalPath::default();
                match spec.actions[cidx].timeout_ms {
                    Some(tms) => {
                        call.ms = tms.saturating_mul(attempts);
                        call.push(format!("{}({}ms{})", callee, tms, times));
                    }
                    None => {
                        let inner = action_critical_path(walk, cidx);
                        if inner.ms > 0 {
                            call.ms = inner.ms.saturating_mul(attempts);
                            // Named by its total only: nesting the callee's own chain would grow
                            // exponentially along call DAGs.
                            call.push(format!("{}({}ms via its callees{})", callee, inner.ms, times));
                        }
                    }
                }
                costs.then(&PathCosts::single(call));
            }
            StmtKind::Return { .. } => costs.end_path(),
            StmtKind::Tx { body, .. } => {
                let inner = block_critical_path(walk, body);
                costs.then(&inner);
            }
            // A loop body counts once; the loop may also run zero times.
            StmtKind::ForQuery { body, .. } => {
                let mut inner = block_critical_path(walk, body);
                inner.join_through(&CriticalPath::default());
                costs.then(&inner);
            }
            StmtKind::If { then_body, else_body, .. } => {
                let mut arms = block_critical_path(walk, then_body);
                arms.join(block_critical_path(walk, else_body));
                costs.then(&arms);
            }
            _ => {}
        }
    }
    costs
}

/// A cost that adds up along a path and of which the worst path is kept (`CriticalPath`,
/// `TxSequence`).
trait PathCost: Clone + Default {
    fn weight(&self) -> u64;
    /// This cost followed by `next`.
    fn append_cost(&mut self, next: &Self);
}

impl PathCost for CriticalPath {
    fn weight(&self) -> u64 {
        self.ms
    }

    fn append_cost(&mut self, next: &Self) {
        self.ms = self.ms.saturating_add(next.ms);
        self.chain.extend(next.chain.iter().cloned());
        self.chain.truncate(CriticalPath::MAX_LISTED);
    }
}

impl PathCost for TxSequence {
    fn weight(&self) -> u64 {
        self.count
    }

    fn append_cost(&mut self, next: &Self) {
        self.append(next, "");
    }
}

/// The worst cost of a block's paths, split by how they leave it: those that fall through to
/// the statement after it (`None`: none does) and those that end at a `return` inside it. A
/// returned path does not go on to later statements, so e.g. a header call placed before a
/// `return` and again at the end of the branch (see `BranchEffects`) counts once per path.
struct PathCosts<C> {
    through: Option<C>,
    returned: Option<C>,
}

impl<C: PathCost> PathCosts<C> {
    /// The empty block: one path, costing nothing yet.
    fn start() -> Self {
        PathCosts { through: Some(C::default()), returned: None }
    }

    /// A block with one path that falls through at cost `cost`.
    fn single(cost: C) -> Self {
        PathCosts { through: Some(cost), returned: None }
    }

    /// The falling-through path ends at a `return` here.
    fn end_path(&mut self) {
        if let Some(path) = self.through.take() {
            self.returned = worse(self.returned.take(), Some(path));
        }
    }

    /// Continues the falling-through path with a nested block.
    fn then(&mut self, inner: &PathCosts<C>) {
        let Some(before) = self.through.take() else { return };
        let extended = |inner_cost: &Option<C>| {
            inner_cost.as_ref().map(|c| {
                let mut path = before.clone();
                path.append_cost(c);
                path
            })
        };
        self.returned = worse(self.returned.take(), extended(&inner.returned));
        self.through = extended(&inner.through);
    }

    /// Either this block or `other` runs (the arms of an `if`).
    fn join(&mut self, other: PathCosts<C>) {
        self.through = worse(self.through.take(), other.through);
        self.returned = worse(self.returned.take(), other.returned);
    }

    /// Adds a way of falling through at cost `cost` (a loop running zero times).
    fn join_through(&mut self, cost: &C) {
        self.through = worse(self.through.take(), Some(cost.clone()));
    }

    /// The worst path, however it ends.
    fn worst(self) -> C {
        worse(self.through, self.returned).unwrap_or_default()
    }
}

/// The costlier of two optional costs (the first on a tie).
fn worse<C: PathCost>(a: Option<C>, b: Option<C>) -> Option<C> {
    match (a, b) {
        (Some(a), Some(b)) => Some(if b.weight() > a.weight() { b } else { a }),
        (a, b) => a.or(b),
    }
}

/// The transactions one execution path commits, in order (see `sequential_txs`).
#[derive(Clone, Default, Debug)]
pub(super) struct TxSequence {
    /// How many transactions commit (saturating).
    pub count: u64,
    /// The first `MAX_LISTED` of their labels.
    pub labels: Vec<String>,
}

impl TxSequence {
    const MAX_LISTED: usize = 8;

    fn push(&mut self, label: &str) {
        self.count = self.count.saturating_add(1);
        if self.labels.len() < Self::MAX_LISTED {
            self.labels.push(label.to_string());
        }
    }

    /// Appends another sequence, with `suffix` added to its labels.
    fn append(&mut self, other: &TxSequence, suffix: &str) {
        self.count = self.count.saturating_add(other.count);
        for label in &other.labels {
            if self.labels.len() == Self::MAX_LISTED {
                break;
            }
            self.labels.push(format!("{}{}", label, suffix));
        }
    }

    /// `a -> b -> c`, ending in `-> ...` when not every transaction is listed.
    pub fn describe(&self) -> String {
        let mut text = self.labels.join(" -> ");
        if self.count > self.labels.len() as u64 {
            text.push_str(" -> ...");
        }
        text
    }
}

/// Per action, the most transactions one execution commits (see `sequential_txs`).
fn committed_txs(spec: &Spec, summary: &SpecSummary) -> Vec<TxSequence> {
    let mut walk = CallGraphWalk::new(spec, summary);
    let mut results = Vec::with_capacity(spec.actions.len());
    for aidx in 0..spec.actions.len() {
        walk.steps = 0;
        walk.cut_by_cycle = false;
        results.push(action_committed_txs(&mut walk, aidx));
    }
    results
}

fn action_committed_txs(walk: &mut CallGraphWalk, aidx: usize) -> TxSequence {
    if let Some(done) = &walk.txs[aidx] {
        return done.clone();
    }
    if walk.on_stack[aidx] || walk.steps >= MAX_CALL_WALK_STEPS {
        walk.cut_by_cycle = true;
        return TxSequence::default();
    }
    walk.steps += 1;
    let outer_cut = std::mem::replace(&mut walk.cut_by_cycle, false);
    walk.on_stack[aidx] = true;
    let mut most = TxSequence::default();
    let summary = walk.summary;
    for stmts in summary.branch_stmts(aidx) {
        let txs = txs_in(walk, stmts);
        if txs.count > most.count {
            most = txs;
        }
    }
    walk.on_stack[aidx] = false;
    if !walk.cut_by_cycle {
        walk.txs[aidx] = Some(most.clone());
    }
    walk.cut_by_cycle |= outer_cut;
    most
}

/// The longest sequence of transactions one execution of `stmts` can commit: its own
/// top-level `tx`s and those of the actions it calls outside a `tx` (a callee called inside a
/// `tx` joins it). A loop body counts twice (it runs once per row); `if` takes the arm with
/// more. Counted rather than listed, since nested loops double it per level; only the first
/// few labels are kept for the message.
pub(super) fn sequential_txs(spec: &Spec, summary: &SpecSummary, stmts: &[Stmt]) -> TxSequence {
    let mut walk = CallGraphWalk::new(spec, summary);
    walk.txs = summary.committed_txs.iter().cloned().map(Some).collect();
    txs_in(&mut walk, stmts)
}

fn txs_in(walk: &mut CallGraphWalk, stmts: &[Stmt]) -> TxSequence {
    block_txs(walk, stmts).worst()
}

/// The transaction sequences of a block (see `PathCosts`).
fn block_txs(walk: &mut CallGraphWalk, stmts: &[Stmt]) -> PathCosts<TxSequence> {
    let mut costs: PathCosts<TxSequence> = PathCosts::start();
    for st in stmts {
        if costs.through.is_none() {
            break;
        }
        match &st.kind {
            StmtKind::Tx { label, .. } => {
                let mut one = TxSequence::default();
                one.push(label.as_deref().unwrap_or("tx"));
                costs.then(&PathCosts::single(one));
            }
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                let Some(cidx) = walk.spec.actions.iter().position(|a| a.name == *callee) else { continue };
                let mut inner = TxSequence::default();
                inner.append(&action_committed_txs(walk, cidx), &format!(" (in {})", callee));
                costs.then(&PathCosts::single(inner));
            }
            StmtKind::Return { .. } => costs.end_path(),
            StmtKind::If { then_body, else_body, .. } => {
                let mut arms = block_txs(walk, then_body);
                arms.join(block_txs(walk, else_body));
                costs.then(&arms);
            }
            // Two iterations (the second may return); the loop may also run zero times.
            StmtKind::ForQuery { body, .. } => {
                let once = block_txs(walk, body);
                let mut loop_costs = PathCosts::start();
                loop_costs.then(&labeled(&once, " (row 1)"));
                loop_costs.then(&labeled(&once, " (row 2)"));
                let mut first_only = PathCosts::start();
                first_only.then(&labeled(&once, " (row 1)"));
                loop_costs.join(first_only);
                loop_costs.join_through(&TxSequence::default());
                costs.then(&loop_costs);
            }
            _ => {}
        }
    }
    costs
}

/// `costs` with `suffix` added to its transaction labels.
fn labeled(costs: &PathCosts<TxSequence>, suffix: &str) -> PathCosts<TxSequence> {
    let relabel = |seq: &Option<TxSequence>| {
        seq.as_ref().map(|seq| {
            let mut out = TxSequence::default();
            out.append(seq, suffix);
            out
        })
    };
    PathCosts { through: relabel(&costs.through), returned: relabel(&costs.returned) }
}

/// Whether a system is outside the `InternalSystem` group (every system is, when the spec
/// declares no such group).
pub(super) fn is_external_system(spec: &Spec, sidx: usize) -> bool {
    let Some(internal) = spec.groups.iter().position(|g| g.name == "InternalSystem") else { return true };
    !spec.systems[sidx].group_idxs.iter().any(|&g| spec.group_closure[g][internal])
}

/// The type of the row `row` denotes in a flow with parameters `params`.
pub(super) fn row_type(spec: &Spec, params: &[ParamDecl], row: RowRef) -> Option<usize> {
    match row {
        RowRef::Param(i) => resource_type(&params.get(i)?.ty),
        RowRef::ParamRef(i, field) => ref_target(spec, resource_type(&params.get(i)?.ty)?, field),
        RowRef::Selected(t) | RowRef::Created(t) => Some(t),
    }
}

/// The type a `ref` field points at.
fn ref_target(spec: &Spec, ridx: usize, field: usize) -> Option<usize> {
    resource_type(&spec.resources.get(ridx)?.fields.get(field)?.ty)
}

fn resource_type(ty: &ValueType) -> Option<usize> {
    match ty {
        ValueType::Resource { res_idx: Some(t), .. } => Some(*t),
        _ => None,
    }
}

fn field_cell(spec: &Spec, ridx: usize, field_name: &str) -> Option<Cell> {
    if field_name == "state" {
        return Some(Cell::State);
    }
    spec.resources[ridx].fields.iter().position(|f| f.name == field_name).map(Cell::Field)
}

/// The names the body's own `call`/`spawn` statements use (sema adds them to the header lists).
fn body_call_and_spawn_names(body: &[Stmt]) -> (Vec<&String>, Vec<&String>) {
    let (mut calls, mut spawns) = (Vec::new(), Vec::new());
    walk(body, &mut |st| match &st.kind {
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => calls.push(callee),
        StmtKind::Spawn { event_name, .. } => spawns.push(event_name),
        _ => {}
    });
    (calls, spawns)
}

fn mentions_ident(e: &Expr, target: &str) -> bool {
    super::Verifier::expr_mentions_ident(e, target)
}

fn walk<'s>(stmts: &'s [Stmt], visit: &mut impl FnMut(&'s Stmt)) {
    super::walk_stmts(stmts, visit)
}

/// A list without duplicates, in first-insertion order (so output stays deterministic), with
/// O(1) membership tests: summaries of long call and spawn chains hold hundreds of entries and
/// are merged into each other on every fixpoint round, which made `Vec::contains` quadratic.
#[derive(Clone, Debug)]
pub(super) struct UniqueList<T> {
    items: Vec<T>,
    members: FastSet<T>,
}

impl<T> Default for UniqueList<T> {
    fn default() -> Self {
        Self { items: Vec::new(), members: FastSet::default() }
    }
}

impl<T: Copy + Eq + Hash> UniqueList<T> {
    /// Appends `item` unless already present.
    pub fn push(&mut self, item: T) {
        if self.members.insert(item) {
            self.items.push(item);
        }
    }

    pub fn extend<'a>(&mut self, items: impl IntoIterator<Item = &'a T>)
    where
        T: 'a,
    {
        for &item in items {
            self.push(item);
        }
    }
}

/// Set equality, ignoring order. `SpecSummary::build` stops once no summary changes; with call
/// or spawn cycles each round can list the same entries in a rotated order, so comparing orders
/// never reached the fixpoint. The sets only grow, so comparing them always terminates, and the
/// kept order (that of the round that last added an entry) is still deterministic.
impl<T: Eq + Hash> PartialEq for UniqueList<T> {
    fn eq(&self, other: &Self) -> bool {
        self.items.len() == other.items.len() && self.items.iter().all(|item| other.members.contains(item))
    }
}

impl<T> std::ops::Deref for UniqueList<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<'a, T> IntoIterator for &'a UniqueList<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.items.iter()
    }
}
