//! Effect summaries of whole flows for the syntactic checks: what an action or event does,
//! including through the actions it calls (body `call`s and header `calls`) and the events it
//! spawns (body `spawn`s and header `spawns`). The checks that must see through calls and
//! spawns (idempotency by dispatch, non-idempotent dependencies, dangling references, sagas,
//! dual writes, PII egress, timeout budgets) all read these instead of walking callees
//! themselves.
//!
//! Computed once per spec as a fixpoint over the call/spawn graph: summaries only grow, so
//! (mutually) recursive calls and spawn cycles terminate. Names are resolved flat per flow
//! (sema forbids reusing a binding name within one flow).

use std::collections::HashMap;

use super::symexec::Cell;
use crate::ast::*;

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

impl Cascade {
    /// Whether the cascade deletes every `referencing` row whose `field` points at the row
    /// passed as parameter `param`.
    pub fn covers(&self, referencing: usize, field: usize, param: usize) -> bool {
        self.referencing == referencing && self.param.is_none_or(|p| p == param && self.field == field)
    }
}

#[derive(Clone, Default, PartialEq, Debug)]
pub(super) struct FlowSummary {
    /// Cells the flow writes before it returns: its own writes and those of its callees.
    pub writes: Vec<(RowRef, Cell)>,
    /// Cells written later by the events it spawns (and their callees and spawns).
    pub later_writes: Vec<(RowRef, Cell)>,
    /// Types the flow creates rows of before it returns.
    pub creates: Vec<usize>,
    /// Types the events it spawns create rows of.
    pub later_creates: Vec<usize>,
    /// Every event the flow spawns, directly or through callees and spawned events.
    pub spawns: Vec<usize>,
    /// Events published outside a transaction that writes (see `README`, `DUAL_WRITE_HAZARD`):
    /// spawned outside any `tx` or in a `tx` without writes, named only in a branch header,
    /// or published by a callee called outside a writing `tx`.
    pub loose_spawns: Vec<usize>,
    /// Cascading deletes every `on Ok` branch makes unconditionally (directly or through an
    /// unconditional call).
    pub cascades: Vec<Cascade>,
    /// Per parameter: the call path along which a value passed in it reaches an action or
    /// event of an external system (see `is_external_system`).
    pub egress: Vec<Option<String>>,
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

    /// Whether the flow may, now or later, write a cell `cell` of some row of type `ridx`
    /// (any row: rows of the same type may alias). `params` are the flow's parameters.
    pub fn may_write_type_cell(&self, spec: &Spec, params: &[ParamDecl], ridx: usize, cell: Cell) -> bool {
        self.writes
            .iter()
            .chain(&self.later_writes)
            .any(|&(row, c)| c == cell && row_type(spec, params, row) == Some(ridx))
    }

    fn absorb(&mut self, other: &FlowSummary) {
        for w in &other.writes {
            push_unique(&mut self.writes, *w);
        }
        for w in &other.later_writes {
            push_unique(&mut self.later_writes, *w);
        }
        for &t in &other.creates {
            push_unique(&mut self.creates, t);
        }
        for &t in &other.later_creates {
            push_unique(&mut self.later_creates, t);
        }
        for &e in &other.spawns {
            push_unique(&mut self.spawns, e);
        }
        for &e in &other.loose_spawns {
            push_unique(&mut self.loose_spawns, e);
        }
        for (mine, theirs) in self.egress.iter_mut().zip(&other.egress) {
            if mine.is_none() {
                mine.clone_from(theirs);
            }
        }
    }
}

/// The summaries of every action and event of a spec.
pub(super) struct SpecSummary {
    pub actions: Vec<FlowSummary>,
    pub events: Vec<FlowSummary>,
    /// Per action: the longest chain of downstream timeouts one execution waits for (see
    /// `critical_paths`).
    pub critical_paths: Vec<CriticalPath>,
}

impl SpecSummary {
    pub fn build(spec: &Spec) -> Self {
        let mut summary = SpecSummary {
            actions: spec.actions.iter().map(|a| empty_summary(a.params.len())).collect(),
            events: spec.events.iter().map(|e| empty_summary(e.params.len())).collect(),
            critical_paths: Vec::new(),
        };
        loop {
            let mut changed = false;
            for (aidx, act) in spec.actions.iter().enumerate() {
                let next = summary.summarize_action(spec, act);
                if next != summary.actions[aidx] {
                    summary.actions[aidx] = next;
                    changed = true;
                }
            }
            for (eidx, ev) in spec.events.iter().enumerate() {
                let next = summary.summarize_event(spec, ev);
                if next != summary.events[eidx] {
                    summary.events[eidx] = next;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        summary.critical_paths = critical_paths(spec);
        summary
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

    pub fn event_named(&self, spec: &Spec, name: &str) -> Option<&FlowSummary> {
        spec.events.iter().position(|e| e.name == name).map(|i| &self.events[i])
    }

    /// The summary of one branch or handler body with the given header lists (which also
    /// name the body's own calls and spawns; only the others count as header-only).
    pub fn summarize_body(
        &self,
        spec: &Spec,
        params: &[ParamDecl],
        body: &[Stmt],
        header_calls: &[String],
        header_spawns: &[String],
    ) -> FlowSummary {
        let mut scanner = BodyScanner::new(self, spec, params);
        scanner.scan(body, TxContext::None);
        let (body_calls, body_spawns) = body_call_and_spawn_names(body);
        for callee in header_calls.iter().filter(|c| !body_calls.contains(c)) {
            scanner.call(callee, &[], TxContext::None);
        }
        for event in header_spawns.iter().filter(|e| !body_spawns.contains(e)) {
            // A header spawn is published when the branch completes, after its commits.
            scanner.spawn(event, &[], TxContext::None);
        }
        scanner.out
    }

    /// The flow-level header `calls` (on the action or event, not a branch) that no body makes.
    fn summarize_flow_header(&self, spec: &Spec, params: &[ParamDecl], bodies: &[&[Stmt]], calls: &[String]) -> FlowSummary {
        let mut scanner = BodyScanner::new(self, spec, params);
        let body_calls: Vec<&String> = bodies.iter().flat_map(|b| body_call_and_spawn_names(b).0).collect();
        for callee in calls.iter().filter(|c| !body_calls.contains(c)) {
            scanner.call(callee, &[], TxContext::None);
        }
        scanner.out
    }

    fn summarize_action(&self, spec: &Spec, act: &ActionDecl) -> FlowSummary {
        let bodies: Vec<&[Stmt]> = act.branches.iter().map(|b| b.body.as_slice()).collect();
        let mut out = self.summarize_flow_header(spec, &act.params, &bodies, &act.calls);
        let mut ok_cascades: Option<Vec<Cascade>> = None;
        for br in &act.branches {
            let branch = self.summarize_body(spec, &act.params, &br.body, &[], &br.spawns);
            if br.category == ErrorCategory::Ok {
                let cascades = BodyScanner::new(self, spec, &act.params).unconditional_cascades(&br.body);
                ok_cascades = Some(match ok_cascades {
                    None => cascades,
                    Some(both) => both.into_iter().filter(|c| cascades.contains(c)).collect(),
                });
            }
            out.absorb(&branch);
        }
        out.cascades = ok_cascades.unwrap_or_default();
        out
    }

    fn summarize_event(&self, spec: &Spec, ev: &EventDecl) -> FlowSummary {
        let bodies: Vec<&[Stmt]> = ev.handlers.iter().map(|h| h.body.as_slice()).collect();
        let mut out = self.summarize_flow_header(spec, &ev.params, &bodies, &ev.calls);
        for h in &ev.handlers {
            out.absorb(&self.summarize_body(spec, &ev.params, &h.body, &h.calls, &h.spawns));
        }
        out
    }
}

fn empty_summary(param_count: usize) -> FlowSummary {
    FlowSummary { egress: vec![None; param_count], ..FlowSummary::default() }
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
                scope.insert(p._name.as_str(), RowRef::Param(i));
            }
        }
        BodyScanner { summary, spec, params, scope, out: empty_summary(params.len()) }
    }

    fn resource_idx(&self, name: &str) -> Option<usize> {
        self.spec.resources.iter().position(|r| r.name == name)
    }

    fn write(&mut self, row: RowRef, cell: Cell) {
        push_unique(&mut self.out.writes, (row, cell));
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
                    }
                }
                StmtKind::Delete { target_name, by_key: Some(_) } => {
                    if let Some(t) = self.resource_idx(target_name) {
                        self.write(RowRef::Selected(t), Cell::Alive);
                    }
                }
                StmtKind::Create { var_name, res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        push_unique(&mut self.out.creates, t);
                        if let Some(v) = var_name {
                            self.scope.insert(v, RowRef::Created(t));
                        }
                    }
                }
                StmtKind::Upsert { var_name, res_name, fields } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        // The upsert may update an existing row: any row of the type.
                        let row = RowRef::Selected(t);
                        push_unique(&mut self.out.creates, t);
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
                StmtKind::Query { var_name: None, .. } | StmtKind::Return { .. } | StmtKind::Assume { .. } => {}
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
        for &(row, cell) in &target.later_writes {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                push_unique(&mut self.out.later_writes, (mapped, cell));
            }
        }
        for &t in &target.creates {
            push_unique(&mut self.out.creates, t);
        }
        for &t in &target.later_creates {
            push_unique(&mut self.out.later_creates, t);
        }
        for &e in &target.spawns {
            push_unique(&mut self.out.spawns, e);
        }
        if tx != TxContext::Writing {
            for &e in &target.loose_spawns {
                push_unique(&mut self.out.loose_spawns, e);
            }
        }
        let external = self.spec.actions[cidx].system_idx.is_some_and(|s| is_external_system(self.spec, s));
        self.note_egress(callee, args, external, &target.egress);
    }

    /// Records what the spawned event (and everything it calls and spawns) does later
    /// (`args` empty for a header `spawns`).
    fn spawn(&mut self, event_name: &str, args: &[Expr], tx: TxContext) {
        let Some(eidx) = self.spec.events.iter().position(|e| e.name == event_name) else { return };
        push_unique(&mut self.out.spawns, eidx);
        if tx != TxContext::Writing {
            push_unique(&mut self.out.loose_spawns, eidx);
        }
        let target = &self.summary.events[eidx];
        let target_params = &self.spec.events[eidx].params;
        for &(row, cell) in target.writes.iter().chain(&target.later_writes) {
            if let Some(mapped) = self.map_row(row, target_params, args) {
                push_unique(&mut self.out.later_writes, (mapped, cell));
            }
        }
        for &t in target.creates.iter().chain(&target.later_creates) {
            push_unique(&mut self.out.later_creates, t);
        }
        for &e in &target.spawns {
            push_unique(&mut self.out.spawns, e);
        }
        let external = self.spec.events[eidx].system_idx.is_some_and(|s| is_external_system(self.spec, s));
        self.note_egress(event_name, args, external, &target.egress);
    }

    /// Parameters of this flow whose values reach an external system through this call or
    /// spawn: passed to an external target, or to an internal one that forwards them.
    fn note_egress(&mut self, target: &str, args: &[Expr], external: bool, target_egress: &[Option<String>]) {
        for (i, arg) in args.iter().enumerate() {
            let path = if external {
                target.to_string()
            } else {
                match target_egress.get(i) {
                    Some(Some(path)) => format!("{} -> {}", target, path),
                    _ => continue,
                }
            };
            for (p, param) in self.params.iter().enumerate() {
                if self.out.egress[p].is_none() && mentions_ident(arg, &param._name) {
                    self.out.egress[p] = Some(path.clone());
                }
            }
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

    /// Cascades the body makes whatever path it takes: loops at the top level (or in a
    /// top-level `tx`) that delete each row they visit, unconditionally within the loop,
    /// and unconditional calls to actions that cascade.
    fn unconditional_cascades(&mut self, stmts: &'s [Stmt]) -> Vec<Cascade> {
        let mut out = Vec::new();
        for st in stmts {
            // Bind names in order so later calls can resolve their arguments.
            if let StmtKind::Query { .. } | StmtKind::Create { .. } | StmtKind::Upsert { .. } | StmtKind::LetCall { .. } = st.kind {
                self.scan(std::slice::from_ref(st), TxContext::None);
            }
            match &st.kind {
                StmtKind::Tx { body, .. } => {
                    for c in self.unconditional_cascades(body) {
                        push_unique(&mut out, c);
                    }
                }
                StmtKind::ForQuery { .. } => {
                    if let Some(c) = loop_cascade(self.spec, st) {
                        let param = match c.target {
                            None => Some(None),
                            Some(name) => match self.scope.get(name) {
                                Some(RowRef::Param(p)) => Some(Some(*p)),
                                _ => None,
                            },
                        };
                        if let Some(param) = param {
                            push_unique(&mut out, Cascade { param, referencing: c.referencing, field: c.field });
                        }
                    }
                }
                StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                    for c in self.callee_cascades(callee, args) {
                        push_unique(&mut out, c);
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// A callee's cascades in terms of this flow's parameters (cascades of rows the caller
    /// did not pass as one of its parameters are dropped).
    fn callee_cascades(&self, callee: &str, args: &[Expr]) -> Vec<Cascade> {
        let Some(target) = self.summary.action_named(self.spec, callee) else { return Vec::new() };
        target
            .cascades
            .iter()
            .filter_map(|c| {
                let param = match c.param {
                    None => None,
                    Some(i) => match args.get(i).and_then(|arg| self.arg_row(arg)) {
                        Some(RowRef::Param(p)) => Some(p),
                        _ => return None,
                    },
                };
                Some(Cascade { param, ..*c })
            })
            .collect()
    }
}

/// A loop that deletes every row it visits: `for c in query Card by(acct == a) { delete c }`
/// (the rows referencing `a`) or an unfiltered `for c in query Card { delete c }` (all rows).
/// The `delete` must not be under an `if` inside the loop.
pub(super) struct LoopCascade<'s> {
    /// The row name the filter compares the `ref` field with; `None` for an unfiltered loop.
    pub target: Option<&'s str>,
    pub referencing: usize,
    /// The filtered `ref` field (meaningless, and 0, for an unfiltered loop: see `covers`).
    pub field: usize,
}

impl LoopCascade<'_> {
    /// Whether the cascade deletes every `referencing` row whose `field` points at `row`.
    pub fn covers(&self, referencing: usize, field: usize, row: Option<&str>) -> bool {
        self.referencing == referencing
            && match self.target {
                None => true,
                Some(target) => self.field == field && row == Some(target),
            }
    }
}

pub(super) fn loop_cascade<'s>(spec: &Spec, st: &'s Stmt) -> Option<LoopCascade<'s>> {
    let StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } = &st.kind else { return None };
    let referencing = spec.resources.iter().position(|r| r.name == *res_name)?;
    let deletes_each_row = has_unguarded(body, &mut |inner| {
        matches!(&inner.kind, StmtKind::Delete { target_name, by_key: None } if target_name == var_name)
    });
    if !deletes_each_row {
        return None;
    }
    match (filter_cols.as_slice(), filter_values.as_slice()) {
        ([], _) => Some(LoopCascade { target: None, referencing, field: 0 }),
        ([col], [Some(value)]) => {
            let field = spec.resources[referencing].fields.iter().position(|f| f.name == *col)?;
            ref_target(spec, referencing, field)?;
            match &value.kind {
                ExprKind::Ident { name, .. } => Some(LoopCascade { target: Some(name), referencing, field }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether some statement matching `pred` runs whenever `stmts` run: at the top level or in
/// a `tx`, not under an `if` or in a nested loop.
fn has_unguarded(stmts: &[Stmt], pred: &mut impl FnMut(&Stmt) -> bool) -> bool {
    stmts.iter().any(|st| {
        pred(st)
            || match &st.kind {
                StmtKind::Tx { body, .. } => has_unguarded(body, pred),
                _ => false,
            }
    })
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
/// of an `if` take the longer arm; loop bodies count once. Call cycles count zero.
fn critical_paths(spec: &Spec) -> Vec<CriticalPath> {
    let mut memo: Vec<Option<CriticalPath>> = vec![None; spec.actions.len()];
    let mut on_stack = vec![false; spec.actions.len()];
    for aidx in 0..spec.actions.len() {
        action_critical_path(spec, aidx, &mut memo, &mut on_stack);
    }
    memo.into_iter().map(Option::unwrap_or_default).collect()
}

fn action_critical_path(spec: &Spec, aidx: usize, memo: &mut [Option<CriticalPath>], on_stack: &mut [bool]) -> CriticalPath {
    if let Some(done) = &memo[aidx] {
        return done.clone();
    }
    if on_stack[aidx] {
        return CriticalPath::default();
    }
    on_stack[aidx] = true;
    let mut worst = CriticalPath::default();
    for br in &spec.actions[aidx].branches {
        let path = body_critical_path(spec, &br.body, memo, on_stack);
        if path.ms > worst.ms {
            worst = path;
        }
    }
    on_stack[aidx] = false;
    memo[aidx] = Some(worst.clone());
    worst
}

/// The critical path of one body (see `critical_paths`).
pub(super) fn body_critical_path_of(spec: &Spec, summary: &SpecSummary, body: &[Stmt]) -> CriticalPath {
    let mut memo: Vec<Option<CriticalPath>> = summary.critical_paths.iter().cloned().map(Some).collect();
    let mut on_stack = vec![false; spec.actions.len()];
    body_critical_path(spec, body, &mut memo, &mut on_stack)
}

fn body_critical_path(spec: &Spec, stmts: &[Stmt], memo: &mut [Option<CriticalPath>], on_stack: &mut [bool]) -> CriticalPath {
    let mut total = CriticalPath::default();
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, retries, .. } | StmtKind::LetCall { callee, retries, .. } => {
                let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) else { continue };
                let attempts = 1 + u64::from(*retries);
                let times = if *retries > 0 { format!(" x{}", attempts) } else { String::new() };
                match spec.actions[cidx].timeout_ms {
                    Some(tms) => {
                        total.ms = total.ms.saturating_add(tms.saturating_mul(attempts));
                        total.push(format!("{}({}ms{})", callee, tms, times));
                    }
                    None => {
                        let inner = action_critical_path(spec, cidx, memo, on_stack);
                        if inner.ms > 0 {
                            total.ms = total.ms.saturating_add(inner.ms.saturating_mul(attempts));
                            // Named by its total only: nesting the callee's own chain would grow
                            // exponentially along call DAGs.
                            total.push(format!("{}({}ms via its callees{})", callee, inner.ms, times));
                        }
                    }
                }
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => {
                let inner = body_critical_path(spec, body, memo, on_stack);
                total.ms = total.ms.saturating_add(inner.ms);
                total.chain.extend(inner.chain);
                total.chain.truncate(CriticalPath::MAX_LISTED);
            }
            StmtKind::If { then_body, else_body, .. } => {
                let t = body_critical_path(spec, then_body, memo, on_stack);
                let e = body_critical_path(spec, else_body, memo, on_stack);
                let longer = if t.ms >= e.ms { t } else { e };
                total.ms = total.ms.saturating_add(longer.ms);
                total.chain.extend(longer.chain);
                total.chain.truncate(CriticalPath::MAX_LISTED);
            }
            _ => {}
        }
    }
    total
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

fn push_unique<T: PartialEq>(list: &mut Vec<T>, item: T) {
    if !list.contains(&item) {
        list.push(item);
    }
}
