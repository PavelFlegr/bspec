//! Duplicate-execution replay (`run_again`, `run_spawned`), call/loop replay snapshots, and
//! relevant-resource-type dependency collection for natural idempotency checking.

use super::constraints::same_val;
use super::effects::{resource_type, BodyEffects, Cell};
use super::eval::row_values_equal;
use super::{end_loc, Binding, DuplicateRun, EventDispatch, Flow, RowValues, SpawnedEvent, SymExec};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr};
use crate::verify::{push_unique, Val};

/// Identifies an environment read across a duplicate run: statement location, kind, occurrence.
pub(super) type EnvKey = (usize, usize, usize, &'static str, usize);

/// First-run snapshot of a `call` to an `idempotent` action, so a duplicate run with identical
/// inputs and unchanged relevant rows preserves the first run's post-call values (and return
/// value when pre-call state also matches) instead of inventing fresh havoc values.
#[derive(Clone)]
pub(super) struct CallReplay {
    pub ran: BoolExpr,
    pub args: Vec<Val>,
    pub relevant_types: Vec<usize>,
    pub slots_before: Vec<(usize, RowValues)>,
    pub slots_after: Vec<(usize, RowValues)>,
    pub result: Option<Binding>,
}

/// First-run snapshot of a `for` loop, so a duplicate run whose loop inputs, pre-loop non-iterated
/// state, and post-loop relevant rows have not changed preserves the earlier-iterations havoc.
#[derive(Clone)]
pub(super) struct LoopReplay {
    pub entry_guard: BoolExpr,
    pub loop_runs: BoolExpr,
    pub ran: BoolExpr,
    pub filters: Vec<Val>,
    pub pre_loop_types: Vec<usize>,
    pub relevant_types: Vec<usize>,
    pub slots_before: Vec<(usize, RowValues)>,
    pub slots_after: Vec<(usize, RowValues)>,
    pub row: Option<usize>,
}

impl SymExec<'_, '_> {
    /// Executes the flow a second time on the resulting state (a duplicate delivery): queries,
    /// loops, and calls whose inputs or relevant state changed select/evaluate fresh results,
    /// while unchanged idempotent operations preserve first-run results. An event redelivery
    /// runs the handler for the state the first run left (`dispatch`). The second run may stop
    /// at any `assume` that fails: what it committed by then stays (see `committed_values`).
    pub fn run_again(&mut self, flow: &Flow, dispatch: Option<&EventDispatch>) {
        self.start_run(true);
        self.duplicate_run = Some(DuplicateRun {
            stopped: BoolExpr::False,
            committed: self.slots.iter().map(|s| s.cur.clone()).collect(),
        });
        let primary = dispatch.and_then(|d| self.lookup_row(&d.primary).map(|h| (d, h)));
        match primary {
            Some((dispatch, handle)) => {
                let Some(Val::Int(state)) = self.read_cell(handle, Cell::State) else { return };
                let arms = dispatch
                    .handlers
                    .iter()
                    .map(|(s, _)| BoolExpr::eq_lin(&state, &LinExpr::constant(*s as i64)))
                    .collect();
                self.exec_flow_body(|ex| {
                    ex.exec_arms(&BoolExpr::True, arms, false, &mut |ex, arm, guard| {
                        ex.exec_block(&dispatch.handlers[arm].1, guard)
                    })
                });
            }
            None => self.exec_flow_body(|ex| ex.exec_block(&flow.body, &BoolExpr::True)),
        }
        self.commit(&BoolExpr::True, end_loc(&flow.body));
    }

    /// The row's values as the duplicate run left them: from its last commit point before an
    /// `assume` failed (or the end of the flow).
    pub fn committed_values(&self, slot: usize) -> RowValues {
        match self.duplicate_run.as_ref().and_then(|run| run.committed.get(slot)) {
            Some(values) => values.clone(),
            None => self.slot_values_before_run(slot),
        }
    }

    /// The row's values when the run that first bound it started: after the first run for
    /// rows the duplicate run binds first.
    pub fn slot_values_before_run(&self, slot: usize) -> RowValues {
        self.slots[slot].initial.0.clone()
    }

    /// Delivers an event the first run (or an earlier spawned event) spawned (see `spawned`):
    /// the handler for the state its primary row is in, where the spawn happened.
    ///
    /// Like the duplicate run, the delivery stops where an `assume` fails or a query finds no
    /// row: what it committed before stays, its later writes do not happen on that path.
    pub fn run_spawned(&mut self, spawn: &SpawnedEvent, params: &[ParamDecl], dispatch: &EventDispatch) {
        self.start_run(false);
        let outer_run = self.duplicate_run.replace(DuplicateRun {
            stopped: BoolExpr::False,
            committed: self.slots.iter().map(|s| s.cur.clone()).collect(),
        });
        let outer_bindings = self.bindings.len();
        for (idx, p) in params.iter().enumerate() {
            let passed = spawn.args.get(idx).and_then(Clone::clone);
            let binding = match (resource_type(&p.ty), passed) {
                // A reference passed as the row argument.
                (Some(ridx), Some(Binding::Scalar(Val::Int(id)))) => Binding::Row(self.bind_reference(ridx, id)),
                (_, Some(binding)) => binding,
                // A header `spawns X` or callee-internal spawn passes no caller binding: may be any row.
                (Some(ridx), None) => Binding::Row(self.bind_existing_row(ridx, &p.name, true, &spawn.guard)),
                (None, None) => Binding::Scalar(self.fresh_value(&p.ty)),
            };
            self.bindings.push((p.name.clone(), binding));
        }
        if let Some(Val::Int(state)) = self.lookup_row(&dispatch.primary).and_then(|h| self.read_cell(h, Cell::State)) {
            let arms =
                dispatch.handlers.iter().map(|(s, _)| BoolExpr::eq_lin(&state, &LinExpr::constant(*s as i64))).collect();
            self.tracking_reads = true;
            self.exec_arms(&spawn.guard, arms, false, &mut |ex, arm, guard| ex.exec_block(&dispatch.handlers[arm].1, guard));
            self.tracking_reads = false;
            let end = dispatch.handlers.iter().find_map(|(_, body)| body.last()).map(|st| st.loc);
            self.commit(&spawn.guard, end.unwrap_or(SrcLoc { line: 0, col: 0, file: 0 }));
        }
        self.bindings.truncate(outer_bindings);
        // The delivery's result is what it committed before it stopped.
        let committed: Vec<RowValues> = (0..self.slots.len()).map(|slot| self.committed_values(slot)).collect();
        for (slot, values) in committed.into_iter().enumerate() {
            self.slots[slot].cur = values;
        }
        self.duplicate_run = outer_run;
    }

    /// In a duplicate run, the current values become the committed ones where the commit is
    /// reached (`guard`) and no `assume` stopped the run before it.
    pub(super) fn record_duplicate_commit(&mut self, guard: &BoolExpr) {
        let Some(run) = &self.duplicate_run else { return };
        let reached = BoolExpr::and(vec![guard.clone(), BoolExpr::not(run.stopped.clone())]);
        let reached = self.store.named(reached);
        for idx in 0..self.slots.len() {
            let before = self.committed_values(idx);
            let now = self.slots[idx].cur.clone();
            let mut merged = before.clone();
            for cell in now.cells() {
                let (Some(a), Some(b)) = (now.get(cell), before.get(cell)) else { continue };
                if !same_val(&a, &b) {
                    merged.set(cell, self.store.ite(&reached, a, b));
                }
            }
            let Some(run) = &mut self.duplicate_run else { return };
            if idx < run.committed.len() {
                run.committed[idx] = merged;
            } else {
                run.committed.push(merged);
            }
        }
    }

    pub(super) fn next_env_key(&mut self, loc: SrcLoc, kind: &'static str) -> EnvKey {
        let site = (loc.file, loc.line, loc.col, kind);
        let occurrence = self.environment_occurrences.entry(site).or_insert(0);
        let key = (site.0, site.1, site.2, site.3, *occurrence);
        *occurrence += 1;
        key
    }

    /// Allocates an environment value on the first run and returns the same one when a
    /// duplicate run reaches the same statement again.
    pub(super) fn environment(&mut self, loc: SrcLoc, kind: &'static str, alloc: impl FnOnce(&mut Self) -> Binding) -> Binding {
        let key = self.next_env_key(loc, kind);
        if self.replaying {
            if let Some(binding) = self.environment.get(&key) {
                return binding.clone();
            }
        }
        let binding = alloc(self);
        if !self.replaying {
            self.environment.insert(key, binding.clone());
        }
        binding
    }

    pub(super) fn snapshot_relevant_slots(&self, relevant_types: &[usize]) -> Vec<(usize, RowValues)> {
        (0..self.slots.len())
            .filter(|&s| relevant_types.contains(&self.slots[s].ridx))
            .map(|s| (s, self.slots[s].cur.clone()))
            .collect()
    }

    pub(super) fn slots_unchanged_since(&self, relevant_types: &[usize], snapshot: &[(usize, RowValues)]) -> BoolExpr {
        let mut conds = Vec::new();
        for (slot, saved) in snapshot {
            if relevant_types.contains(&self.slots[*slot].ridx) {
                conds.push(row_values_equal(&self.slots[*slot].cur, saved));
            }
        }
        for slot in 0..self.slots.len() {
            if !relevant_types.contains(&self.slots[slot].ridx) || snapshot.iter().any(|(s, _)| *s == slot) {
                continue;
            }
            let s = &self.slots[slot];
            if s.created {
                conds.push(BoolExpr::not(s.cur.alive.clone()));
            } else {
                conds.push(row_values_equal(&s.cur, &s.initial.0));
            }
        }
        BoolExpr::and(conds)
    }

    pub(super) fn callee_relevant_types(&self, root_cidx: usize, summary: &BodyEffects) -> Vec<usize> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut types = Vec::new();
        for (t, _) in &summary.type_cells {
            push_unique(&mut types, *t);
        }
        for &t in &summary.created_types {
            push_unique(&mut types, t);
        }
        let mut stack = vec![root_cidx];
        let mut visited = vec![false; spec.actions.len()];
        visited[root_cidx] = true;
        while let Some(aidx) = stack.pop() {
            let act = &spec.actions[aidx];
            for p in &act.params {
                if let Some(t) = resource_type(&p.ty) {
                    push_unique(&mut types, t);
                }
            }
            if let Some(t) = act.return_type.as_ref().and_then(resource_type) {
                push_unique(&mut types, t);
            }
            for stmts in flows.branch_stmts(aidx) {
                collect_stmt_types(spec, stmts, &mut types, &mut stack, &mut visited);
            }
        }
        types
    }

    pub(super) fn loop_relevant_types(
        &self,
        ridx: usize,
        filter_values: &[Option<Expr>],
        body: &[Stmt],
        effects: &BodyEffects,
    ) -> Vec<usize> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut types = vec![ridx];
        for (t, _) in &effects.type_cells {
            push_unique(&mut types, *t);
        }
        for &t in &effects.created_types {
            push_unique(&mut types, t);
        }
        for expr in filter_values.iter().flatten() {
            collect_read_types(expr, &mut types);
        }
        let mut stack = Vec::new();
        let mut visited = vec![false; spec.actions.len()];
        collect_stmt_types(spec, body, &mut types, &mut stack, &mut visited);
        while let Some(aidx) = stack.pop() {
            let act = &spec.actions[aidx];
            for p in &act.params {
                if let Some(t) = resource_type(&p.ty) {
                    push_unique(&mut types, t);
                }
            }
            if let Some(t) = act.return_type.as_ref().and_then(resource_type) {
                push_unique(&mut types, t);
            }
            for stmts in flows.branch_stmts(aidx) {
                collect_stmt_types(spec, stmts, &mut types, &mut stack, &mut visited);
            }
        }
        types
    }

    /// Resource types read in `filter_values` or read/queried in `body` other than direct accesses
    /// to the loop variable `var_name`'s own fields (`var_name.<field>`). If any such state
    /// changed during the first run's loop (`b.cursor = e.pos`), re-running the loop on Run 2
    /// enters iterations `1..k-1` with a different state than Run 1 saw at loop entry.
    pub(super) fn loop_pre_state_types(
        &self,
        var_name: &str,
        ridx: usize,
        filter_values: &[Option<Expr>],
        body: &[Stmt],
        other_effects: &BodyEffects,
    ) -> Vec<usize> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut types = Vec::new();
        for expr in filter_values.iter().flatten() {
            collect_read_types(expr, &mut types);
        }
        if other_effects.created_types.contains(&ridx) || other_effects.type_cells.iter().any(|&(t, _)| t == ridx) {
            push_unique(&mut types, ridx);
        }
        let mut stack: Vec<(usize, Option<usize>)> = Vec::new();
        let mut visited = vec![false; spec.actions.len()];
        collect_non_var_stmt_types(spec, body, Some(var_name), &mut types, &mut stack, &mut visited);
        while let Some((aidx, loop_param_idx)) = stack.pop() {
            let act = &spec.actions[aidx];
            for (pidx, p) in act.params.iter().enumerate() {
                if Some(pidx) != loop_param_idx {
                    if let Some(t) = resource_type(&p.ty) {
                        push_unique(&mut types, t);
                    }
                }
            }
            if let Some(t) = act.return_type.as_ref().and_then(resource_type) {
                push_unique(&mut types, t);
            }
            let ignored = loop_param_idx.and_then(|i| act.params.get(i)).map(|p| p.name.as_str());
            for stmts in flows.branch_stmts(aidx) {
                collect_non_var_stmt_types(spec, stmts, ignored, &mut types, &mut stack, &mut visited);
            }
        }
        types
    }
}

/// Resource types whose rows `e` reads (field targets, quantified types, and resource identifiers).
pub(in crate::verify) fn collect_read_types(e: &Expr, out: &mut Vec<usize>) {
    let mut cells = Vec::new();
    collect_read_cells(e, &mut cells);
    for (t, _) in cells {
        push_unique(out, t);
    }
    collect_ident_resource_types(e, None, out);
}

fn collect_ident_resource_types(e: &Expr, ignore_var: Option<&str>, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => {
            if ignore_var != Some(name.as_str()) {
                if let Some(t) = resource_type(&e.ty) {
                    push_unique(out, t);
                }
            }
        }
        ExprKind::Field { target, .. } => collect_ident_resource_types(target, ignore_var, out),
        ExprKind::Quant { var_name, body, .. } => {
            let inner_ignore = if ignore_var == Some(var_name.as_str()) { None } else { ignore_var };
            collect_ident_resource_types(body, inner_ignore, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_ident_resource_types(arg0, ignore_var, out);
            collect_ident_resource_types(arg1, ignore_var, out);
        }
        ExprKind::InGroup { actor, .. } => collect_ident_resource_types(actor, ignore_var, out),
        ExprKind::Unary { operand, .. } => collect_ident_resource_types(operand, ignore_var, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_ident_resource_types(lhs, ignore_var, out);
            collect_ident_resource_types(rhs, ignore_var, out);
        }
        _ => {}
    }
}

/// `(type, cell)` for every field `e` reads and `(type, Alive)` for every type it ranges over.
pub(super) fn collect_read_cells(e: &Expr, out: &mut Vec<(usize, Cell)>) {
    match &e.kind {
        ExprKind::Field { target, res_idx, field_idx, .. } => {
            if let Some(t) = res_idx {
                push_unique(out, (*t, Cell::of_field(*field_idx)));
            }
            collect_read_cells(target, out);
        }
        ExprKind::Quant { res_idx, body, .. } => {
            if let Some(t) = res_idx {
                push_unique(out, (*t, Cell::Alive));
            }
            collect_read_cells(body, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_read_cells(arg0, out);
            collect_read_cells(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_read_cells(actor, out),
        ExprKind::Unary { operand, .. } => collect_read_cells(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_read_cells(lhs, out);
            collect_read_cells(rhs, out);
        }
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

/// Types of the fields `e` reads through something other than the variable `var` itself
/// (`var.r.f` reads type `R` through the reference `var.r`).
pub(super) fn collect_reference_read_types(e: &Expr, var: &str, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Field { target, res_idx, .. } => {
            let through_var = matches!(&target.kind, ExprKind::Ident { name, .. } if name == var);
            if let (false, Some(t)) = (through_var, res_idx) {
                push_unique(out, *t);
            }
            collect_reference_read_types(target, var, out);
        }
        ExprKind::Quant { body, .. } => collect_reference_read_types(body, var, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_reference_read_types(arg0, var, out);
            collect_reference_read_types(arg1, var, out);
        }
        ExprKind::InGroup { actor, .. } => collect_reference_read_types(actor, var, out),
        ExprKind::Unary { operand, .. } => collect_reference_read_types(operand, var, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_reference_read_types(lhs, var, out);
            collect_reference_read_types(rhs, var, out);
        }
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

fn collect_non_var_read_types(e: &Expr, ignore_var: Option<&str>, out: &mut Vec<usize>) {
    match ignore_var {
        Some(var) => {
            collect_reference_read_types(e, var, out);
            collect_quant_types(e, out);
            collect_ident_resource_types(e, Some(var), out);
        }
        None => collect_read_types(e, out),
    }
}

fn collect_quant_types(e: &Expr, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Quant { res_idx, body, .. } => {
            if let Some(t) = res_idx {
                push_unique(out, *t);
            }
            collect_quant_types(body, out);
        }
        ExprKind::Field { target, .. } => collect_quant_types(target, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_quant_types(arg0, out);
            collect_quant_types(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_quant_types(actor, out),
        ExprKind::Unary { operand, .. } => collect_quant_types(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_quant_types(lhs, out);
            collect_quant_types(rhs, out);
        }
        _ => {}
    }
}

fn collect_stmt_types(
    spec: &Spec,
    stmts: &[Stmt],
    types: &mut Vec<usize>,
    call_stack: &mut Vec<usize>,
    visited_actions: &mut [bool],
) {
    let res_idx = |name: &str| spec.resources.iter().position(|r| r.name == name);
    for st in stmts {
        match &st.kind {
            StmtKind::Assume { cond } => collect_read_types(cond, types),
            StmtKind::Assign { value, .. } => collect_read_types(value, types),
            StmtKind::Create { res_name, fields, .. } | StmtKind::Upsert { res_name, fields, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for (_, expr) in fields {
                    collect_read_types(expr, types);
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(key) = by_key {
                    if let Some(t) = res_idx(target_name) {
                        push_unique(types, t);
                    }
                    collect_read_types(key, types);
                }
            }
            StmtKind::Query { res_name, filter_values, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_read_types(expr, types);
                }
            }
            StmtKind::ForQuery { res_name, filter_values, body, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_read_types(expr, types);
                }
                collect_stmt_types(spec, body, types, call_stack, visited_actions);
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                for arg in args {
                    collect_read_types(arg, types);
                }
                if let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) {
                    if let Some(t) = spec.actions[cidx].return_type.as_ref().and_then(resource_type) {
                        push_unique(types, t);
                    }
                    if !visited_actions[cidx] {
                        visited_actions[cidx] = true;
                        call_stack.push(cidx);
                    }
                }
            }
            StmtKind::Spawn { args, .. } => {
                for arg in args {
                    collect_read_types(arg, types);
                }
            }
            StmtKind::Return { value } => collect_read_types(value, types),
            StmtKind::If { cond, then_body, else_body } => {
                collect_read_types(cond, types);
                collect_stmt_types(spec, then_body, types, call_stack, visited_actions);
                collect_stmt_types(spec, else_body, types, call_stack, visited_actions);
            }
            StmtKind::Tx { body, .. } => collect_stmt_types(spec, body, types, call_stack, visited_actions),
            StmtKind::FnCall { .. } | StmtKind::ReturnQuery { .. } => {}
        }
    }
}

fn collect_non_var_stmt_types(
    spec: &Spec,
    stmts: &[Stmt],
    mut ignore_var: Option<&str>,
    types: &mut Vec<usize>,
    call_stack: &mut Vec<(usize, Option<usize>)>,
    visited_actions: &mut [bool],
) {
    let res_idx = |name: &str| spec.resources.iter().position(|r| r.name == name);
    for st in stmts {
        match &st.kind {
            StmtKind::Assume { cond } => collect_non_var_read_types(cond, ignore_var, types),
            StmtKind::Assign { value, .. } => collect_non_var_read_types(value, ignore_var, types),
            StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for (_, expr) in fields {
                    collect_non_var_read_types(expr, ignore_var, types);
                }
                if var_name.as_deref() == ignore_var {
                    ignore_var = None;
                }
            }
            StmtKind::Delete { target_name, by_key } => {
                if let Some(key) = by_key {
                    if let Some(t) = res_idx(target_name) {
                        push_unique(types, t);
                    }
                    collect_non_var_read_types(key, ignore_var, types);
                }
            }
            StmtKind::Query { var_name, res_name, filter_values, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_non_var_read_types(expr, ignore_var, types);
                }
                if var_name.as_deref() == ignore_var {
                    ignore_var = None;
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_values, body, .. } => {
                if let Some(t) = res_idx(res_name) {
                    push_unique(types, t);
                }
                for expr in filter_values.iter().flatten() {
                    collect_non_var_read_types(expr, ignore_var, types);
                }
                let inner_ignore = if Some(var_name.as_str()) == ignore_var { None } else { ignore_var };
                collect_non_var_stmt_types(spec, body, inner_ignore, types, call_stack, visited_actions);
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                let mut loop_param_idx = None;
                for (i, arg) in args.iter().enumerate() {
                    let is_ignored = matches!(
                        (&arg.kind, ignore_var),
                        (ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. }, Some(v)) if name == v
                    );
                    if is_ignored {
                        loop_param_idx = Some(i);
                    } else {
                        collect_non_var_read_types(arg, ignore_var, types);
                    }
                }
                if let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) {
                    if let Some(t) = spec.actions[cidx].return_type.as_ref().and_then(resource_type) {
                        push_unique(types, t);
                    }
                    if !visited_actions[cidx] {
                        visited_actions[cidx] = true;
                        call_stack.push((cidx, loop_param_idx));
                    }
                }
                if let StmtKind::LetCall { var_name, .. } = &st.kind {
                    if Some(var_name.as_str()) == ignore_var {
                        ignore_var = None;
                    }
                }
            }
            StmtKind::Spawn { args, .. } => {
                for arg in args {
                    collect_non_var_read_types(arg, ignore_var, types);
                }
            }
            StmtKind::Return { value } => collect_non_var_read_types(value, ignore_var, types),
            StmtKind::If { cond, then_body, else_body } => {
                collect_non_var_read_types(cond, ignore_var, types);
                collect_non_var_stmt_types(spec, then_body, ignore_var, types, call_stack, visited_actions);
                collect_non_var_stmt_types(spec, else_body, ignore_var, types, call_stack, visited_actions);
            }
            StmtKind::Tx { body, .. } => {
                collect_non_var_stmt_types(spec, body, ignore_var, types, call_stack, visited_actions);
            }
            StmtKind::FnCall { .. } | StmtKind::ReturnQuery { .. } => {}
        }
    }
}
