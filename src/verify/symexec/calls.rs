//! Inductively encoded `for` loops, `call` / `let x = call` effect summaries, havoc rule
//! preservation (`begin_havoc` / `end_havoc`), and key-based bulk deletes.

use std::rc::Rc;

use super::effects::{self, resource_type, BodyEffects, Cell};
use super::eval::{row_values_equal, val_equal};
use super::replay::{collect_read_cells, CallReplay, LoopReplay};
use super::{Binding, Checkpoint, RowValues, SlotKind, SpawnedEvent, StaticFn, SymExec, TypeWideChange};
use crate::ast::*;
use crate::smt::{BoolExpr, SatResult};
use crate::verify::{push_unique, Val};

/// What `begin_havoc` saw before a callee's or loop's changes, for `end_havoc`.
pub(super) struct HavocStart {
    cells: Vec<(usize, Cell)>,
    trust: Option<Vec<bool>>,
    /// Per affected row: `None` if every rule held (`untouched_by_flow`), else whether its
    /// row-local rules held.
    held: Vec<(usize, Option<BoolExpr>)>,
}

impl SymExec<'_, '_> {
    /// `for v in query R { body }` runs the body once per matching row, any number of times.
    /// Encoded inductively: the cells the body writes are havocked to "the values after some
    /// earlier iterations", then one iteration runs on some row. A havocked row is assumed to
    /// satisfy the row-local rules only if it did at loop entry, and the invariant check proves
    /// that one iteration from such a state preserves every rule (the inductive step), so the
    /// post-loop state over-approximates every iteration count.
    pub(super) fn exec_loop(
        &mut self,
        loc: SrcLoc,
        var_name: &str,
        ridx: usize,
        (filter_cols, filter_values): (&[String], &[Option<Expr>]),
        body: &[Stmt],
        guard: &BoolExpr,
    ) {
        let filters_concrete = filter_cols.len() == filter_values.len() && filter_values.iter().all(Option::is_some);
        let loop_runs = if self.replaying {
            self.store.fresh_bool()
        } else {
            match self.environment(loc, "loop runs", |ex| Binding::Scalar(Val::Bool(ex.store.fresh_bool()))) {
                Binding::Scalar(Val::Bool(b)) => b,
                _ => return,
            }
        };
        let (effects, other_effects) = self.loop_effects_pair(var_name, ridx, body);
        let (relevant_types, pre_loop_types) = if !self.model_concurrency {
            (
                self.loop_relevant_types(ridx, filter_values, body, &effects),
                self.loop_pre_state_types(var_name, ridx, filter_values, body, &other_effects),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        let has_return = loop_body_has_return(body);
        let loop_key = (!self.model_concurrency).then(|| self.next_env_key(loc, "loop_replay"));
        let entry_filter_vals: Vec<Val> = if loop_key.is_some() {
            filter_values.iter().flatten().map(|e| self.eval(e)).collect()
        } else {
            Vec::new()
        };
        if !self.model_concurrency && filters_concrete {
            let entry_filters = self.query_filters(ridx, filter_cols, filter_values);
            let skipped = BoolExpr::and(vec![guard.clone(), BoolExpr::not(loop_runs.clone())]);
            self.constrain_no_matching_bound_row(ridx, &entry_filters, &skipped);
            if self.replaying {
                if let Some(replay) = loop_key.and_then(|k| self.loop_replays.get(&k).cloned()) {
                    let mut still_empty = vec![replay.entry_guard, BoolExpr::not(replay.loop_runs)];
                    still_empty.extend(replay.filters.iter().zip(&entry_filter_vals).map(|(a, b)| val_equal(a, b)));
                    still_empty.push(self.slots_unchanged_since(&replay.relevant_types, &replay.slots_before));
                    self.store.constrain(BoolExpr::implies(BoolExpr::and(still_empty), BoolExpr::not(loop_runs.clone())));
                }
            }
        }
        let slots_before_entry = if !self.model_concurrency && !self.replaying && self.duplicate_run.is_none() {
            self.snapshot_relevant_slots(&relevant_types)
        } else {
            Vec::new()
        };
        let mut drains_matching_rows = false;
        self.exec_arms(guard, vec![loop_runs.clone()], false, &mut |ex, _, body_guard| {
            if ex.replaying && !ex.model_concurrency && filters_concrete {
                let entry_filters = ex.query_filters(ridx, filter_cols, filter_values);
                ex.require_matching_row_at_entry(ridx, &entry_filters, body_guard);
            }
            let replay_info = if ex.replaying && !has_return {
                loop_key.and_then(|k| ex.loop_replays.get(&k).cloned())
            } else {
                None
            };
            let replay_unchanged = replay_info.as_ref().map(|replay| {
                let mut conds = vec![replay.ran.clone()];
                conds.extend(replay.filters.iter().zip(&entry_filter_vals).map(|(a, b)| val_equal(a, b)));
                conds.push(ex.slots_unchanged_since(&replay.pre_loop_types, &replay.slots_before));
                conds.push(ex.slots_unchanged_since(&replay.relevant_types, &replay.slots_after));
                ex.store.named(BoolExpr::and(conds))
            });
            let before_havoc: Vec<RowValues> = if replay_unchanged.is_some() {
                ex.slots.iter().map(|s| s.cur.clone()).collect()
            } else {
                Vec::new()
            };
            let mut changed = effects.type_cells.clone();
            changed.extend(effects.created_types.iter().map(|&t| (t, Cell::Alive)));
            let trust = ex.havoc_trust(None, Some(loc));
            let held = ex.begin_havoc(changed, trust.clone());
            ex.havoc_type_cells(&effects.type_cells, body_guard, Some(loc));
            for &t in &effects.created_types {
                ex.note_type_changed(t, Cell::Alive);
            }
            ex.end_havoc(held);
            if let Some(unchanged) = &replay_unchanged {
                for (slot, before_row) in before_havoc.iter().enumerate() {
                    let same = row_values_equal(&ex.slots[slot].cur, before_row);
                    ex.store.constrain(BoolExpr::implies(unchanged.clone(), same));
                }
            }
            let outer_pending = std::mem::take(&mut ex.pending);
            let filters = ex.query_filters(ridx, filter_cols, filter_values);
            let row_handle = if ex.model_concurrency {
                match ex.environment(loc, "loop row", |ex| {
                    Binding::Row(ex.select_row(ridx, var_name, true, &filters, body_guard))
                }) {
                    Binding::Row(h) => h,
                    _ => return,
                }
            } else if ex.replaying {
                let h2 = ex.select_loop_row(ridx, var_name, &filters, body_guard);
                if let (Some(unchanged), Some(h1)) = (&replay_unchanged, replay_info.as_ref().and_then(|r| r.row)) {
                    let h1_alive = ex.read_cell(h1, Cell::Alive).map(Val::into_bool).unwrap_or(BoolExpr::False);
                    let h1_matches = ex.handle_filters_hold(h1, &filters);
                    let same = ex.same_row(h1, h2);
                    ex.store.constrain(BoolExpr::implies(
                        BoolExpr::and(vec![body_guard.clone(), unchanged.clone(), h1_alive, h1_matches]),
                        same,
                    ));
                }
                h2
            } else {
                ex.select_loop_row(ridx, var_name, &filters, body_guard)
            };
            ex.bindings.push((var_name.to_string(), Binding::Row(row_handle)));
            ex.exec_block(body, body_guard);
            if !ex.model_concurrency && !ex.replaying && ex.duplicate_run.is_none() {
                drains_matching_rows = ex.loop_drains_matching_rows(
                    ridx,
                    filters_concrete,
                    filter_values,
                    &filters,
                    body,
                    &effects,
                    &other_effects,
                    row_handle,
                    body_guard,
                );
                if let Some(key) = loop_key {
                    let slots_after = ex.snapshot_relevant_slots(&relevant_types);
                    ex.loop_replays.insert(
                        key,
                        LoopReplay {
                            entry_guard: guard.clone(),
                            loop_runs: loop_runs.clone(),
                            ran: if has_return { BoolExpr::False } else { body_guard.clone() },
                            filters: entry_filter_vals.clone(),
                            pre_loop_types: pre_loop_types.clone(),
                            relevant_types: relevant_types.clone(),
                            slots_before: slots_before_entry.clone(),
                            slots_after,
                            row: (!has_return).then_some(row_handle),
                        },
                    );
                }
            }
            if ex.check_rules {
                // Checked now, with the assumptions so far: a later `assume` cannot undo an
                // iteration that already left a row invalid for the next one.
                let checks_before = ex.rule_checks.len();
                ex.check_pending_rules(Checkpoint::LoopIteration, body_guard, loc);
                if let Some(trust) = &trust {
                    for check in &ex.rule_checks[checks_before..] {
                        let key = (loc, check.rule);
                        let proven = matches!(check.result, SatResult::Unsat);
                        if !proven && trust[check.rule] && !ex.rules[check.rule].row_local && !ex.loop_breaks_found.contains(&key)
                        {
                            ex.loop_breaks_found.push(key);
                        }
                    }
                }
            }
            ex.pending.union(&outer_pending);
        });
        if drains_matching_rows {
            let post_filters = self.query_filters(ridx, filter_cols, filter_values);
            self.constrain_no_matching_bound_row(ridx, &post_filters, guard);
            self.type_wide_changes.push(TypeWideChange::Drain { ridx, filters: post_filters, guard: guard.clone() });
        }
    }

    /// True when executing the loop body on an arbitrary matching row always leaves that row
    /// dead or outside `filters`, without exiting early via `return`, creating rows of `ridx`,
    /// mutating filter expressions, or writing `Alive`/filter columns on other rows of `ridx`.
    #[allow(clippy::too_many_arguments)]
    fn loop_drains_matching_rows(
        &mut self,
        ridx: usize,
        filters_concrete: bool,
        filter_values: &[Option<Expr>],
        filters: &[super::QueryFilter],
        body: &[Stmt],
        effects: &BodyEffects,
        other_effects: &BodyEffects,
        row_handle: usize,
        body_guard: &BoolExpr,
    ) -> bool {
        if !filters_concrete || !matches!(self.live, BoolExpr::True) || loop_body_has_return(body) {
            return false;
        }
        if effects.created_types.contains(&ridx) || other_effects.created_types.contains(&ridx) {
            return false;
        }
        let mut filter_expr_cells = Vec::new();
        for expr in filter_values.iter().flatten() {
            collect_read_cells(expr, &mut filter_expr_cells);
        }
        if filter_expr_cells
            .iter()
            .any(|&(t, c)| effects.type_cells.contains(&(t, c)) || effects.created_types.contains(&t))
        {
            return false;
        }
        let touches_other_row = other_effects
            .type_cells
            .iter()
            .any(|&(t, c)| t == ridx && (c == Cell::Alive || filters.iter().any(|f| f.cell == c)));
        if touches_other_row {
            return false;
        }
        // Every alias candidate of `row_handle` (previously bound parameters, queried rows,
        // dereferenced `ref` targets, and the loop's fresh row) must leave the filter set:
        // checking only `own_slot` would miss `if j != keep` branches that leave `keep` matching.
        let options = self.handles[row_handle].options.clone();
        if options.is_empty() {
            return false;
        }
        for (slot, chosen) in options {
            let still_matches = BoolExpr::and(vec![
                self.slots[slot].cur.alive.clone(),
                self.filters_hold(slot, filters),
            ]);
            if !matches!(still_matches, BoolExpr::False)
                && !matches!(
                    self.store.query(&self.assumptions, &[body_guard.clone(), chosen, still_matches]),
                    SatResult::Unsat
                )
            {
                return false;
            }
        }
        true
    }

    fn loop_effects_pair(&mut self, var_name: &str, ridx: usize, body: &[Stmt]) -> (BodyEffects, BodyEffects) {
        let outer: Vec<(String, usize)> = self
            .bindings
            .iter()
            .filter_map(|(name, b)| match b {
                Binding::Row(h) => Some((name.clone(), self.handles[*h].ridx)),
                Binding::Scalar(_) => None,
            })
            .collect();
        let mut with_var = outer.clone();
        with_var.push((var_name.to_string(), ridx));
        let summaries = self.summaries();
        let all = effects::loop_body_effects(self.verifier.spec, &summaries, with_var, body);
        let other = effects::loop_body_effects_separating_var(self.verifier.spec, &summaries, outer, (var_name, ridx), body);
        (all, other)
    }

    /// The call summaries, computed once per verification (every flow of every check uses them).
    pub(super) fn summaries(&mut self) -> Rc<Vec<BodyEffects>> {
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        Rc::clone(self.verifier.call_effects.get_or_init(|| Rc::new(effects::action_summaries(spec, flows))))
    }

    /// Executes `call Callee(args)` or `let var = call Callee(args)`.
    ///
    /// The callee is verified on its own (it preserves the rules from any valid state), so here
    /// only its effect matters: the cells it may write become unknown, on the argument rows for
    /// cells written through its parameters and on every row of a type for rows it finds itself.
    /// A row satisfying every rule before the call still does after it (`begin_havoc`).
    pub(super) fn exec_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        result_var: Option<&str>,
        guard: &BoolExpr,
        loc: SrcLoc,
    ) {
        let spec = self.verifier.spec;
        let Some(cidx) = spec.actions.iter().position(|a| a.name == callee) else {
            if let Some(var_name) = result_var {
                let return_type = self.call_return_type(callee);
                let binding = match resource_type(&return_type) {
                    Some(ridx) => Binding::Row(self.bind_existing_row(ridx, var_name, true, guard)),
                    None => Binding::Scalar(self.fresh_value(&return_type)),
                };
                self.bindings.push((var_name.to_string(), binding));
            }
            return;
        };
        if self.record_spawns {
            self.record_callee_spawns(cidx, args, guard);
        }
        let summary = self.summaries()[cidx].clone();
        let params = &spec.actions[cidx].params;
        let track_idempotent_call = !self.model_concurrency && spec.actions[cidx].idempotent;
        let call_key = track_idempotent_call.then(|| self.next_env_key(loc, "call_replay"));
        let arg_vals: Vec<Val> = if track_idempotent_call {
            args.iter().map(|a| self.eval(a)).collect()
        } else {
            Vec::new()
        };
        let relevant_types = if track_idempotent_call && !self.replaying && self.duplicate_run.is_none() {
            self.callee_relevant_types(cidx, &summary)
        } else {
            Vec::new()
        };
        let slots_before = if track_idempotent_call && !self.replaying && self.duplicate_run.is_none() {
            self.snapshot_relevant_slots(&relevant_types)
        } else {
            Vec::new()
        };
        let replay_info = if self.replaying {
            call_key.and_then(|k| self.call_replays.get(&k).cloned())
        } else {
            None
        };
        let (replay_no_op, return_unchanged) = if let Some(replay) = &replay_info {
            if let Some(key_name) = &spec.actions[cidx].idempotency_key {
                let same_key = params
                    .iter()
                    .position(|p| p.name == *key_name)
                    .and_then(|idx| Some((replay.args.get(idx)?, arg_vals.get(idx)?)))
                    .map(|(v1, v2)| self.store.named(BoolExpr::and(vec![replay.ran.clone(), val_equal(v1, v2)])));
                (same_key.clone(), same_key)
            } else if arg_vals.len() == params.len() && replay.args.len() == arg_vals.len() {
                let mut base = vec![replay.ran.clone()];
                base.extend(replay.args.iter().zip(&arg_vals).map(|(a, b)| val_equal(a, b)));
                let base = self.store.named(BoolExpr::and(base));
                let post_same = self.slots_unchanged_since(&replay.relevant_types, &replay.slots_after);
                let pre_same = self.slots_unchanged_since(&replay.relevant_types, &replay.slots_before);
                (
                    Some(self.store.named(BoolExpr::and(vec![base.clone(), post_same]))),
                    Some(self.store.named(BoolExpr::and(vec![base, pre_same]))),
                )
            } else {
                (None, None)
            }
        } else {
            (None, None)
        };
        let mut type_cells = summary.type_cells.clone();
        let mut handle_cells = Vec::new();
        for p in dedup(summary.param_cells.iter().map(|(p, _)| *p)) {
            let cells: Vec<Cell> = summary.param_cells.iter().filter(|(q, _)| *q == p).map(|(_, c)| *c).collect();
            let Some(ptype) = resource_type(&params[p].ty) else { continue };
            let handle = match args.get(p) {
                Some(arg) => match &arg.kind {
                    ExprKind::Ident { name, .. } if self.lookup_row(name).is_some() => self.lookup_row(name),
                    _ => {
                        let id = self.eval(arg).into_int();
                        Some(self.bind_reference(ptype, id))
                    }
                },
                None => None,
            };
            match handle {
                Some(h) => handle_cells.push((h, cells)),
                None => type_cells.extend(cells.into_iter().map(|c| (ptype, c))),
            }
        }
        let before_havoc: Vec<RowValues> = if replay_no_op.is_some() {
            self.slots.iter().map(|s| s.cur.clone()).collect()
        } else {
            Vec::new()
        };
        let mut changed = type_cells.clone();
        for (h, cells) in &handle_cells {
            let ridx = self.handles[*h].ridx;
            changed.extend(cells.iter().map(|&c| (ridx, c)));
        }
        changed.extend(summary.created_types.iter().map(|&t| (t, Cell::Alive)));
        let trust = self.havoc_trust(Some(callee), None);
        let held = self.begin_havoc(changed, trust);
        for (h, cells) in handle_cells {
            self.havoc_handle_cells(h, &cells, guard, loc);
        }
        self.havoc_type_cells(&type_cells, guard, Some(loc));
        self.end_havoc(held);
        if let Some(no_op) = &replay_no_op {
            for (slot, before_row) in before_havoc.iter().enumerate() {
                let same = row_values_equal(&self.slots[slot].cur, before_row);
                self.store.constrain(BoolExpr::implies(no_op.clone(), same));
            }
        }
        self.havocking = true;
        for &t in &summary.created_types {
            let created_slot = self.bind_call_created_row(t, callee, loc);
            if let Some(no_op) = &replay_no_op {
                let not_created = BoolExpr::not(self.slots[created_slot].cur.alive.clone());
                self.store.constrain(BoolExpr::implies(no_op.clone(), not_created));
            }
        }
        self.havocking = false;

        let result_binding = result_var.map(|var_name| {
            let return_type = self.call_return_type(callee);
            if !self.model_concurrency {
                if self.replaying {
                    let prev_result = replay_info.as_ref().and_then(|r| r.result.clone());
                    match resource_type(&return_type) {
                        Some(ridx) => {
                            let h2 = self.bind_existing_row(ridx, var_name, true, guard);
                            if let (Some(unchanged), Some(Binding::Row(h1))) = (&return_unchanged, prev_result) {
                                let ran_h2 = BoolExpr::or(self.handles[h2].options.iter().map(|(_, c)| c.clone()).collect());
                                let h1_alive = self.read_cell(h1, Cell::Alive).map(Val::into_bool).unwrap_or(BoolExpr::True);
                                let same = self.same_row(h1, h2);
                                self.store.constrain(BoolExpr::implies(
                                    BoolExpr::and(vec![ran_h2, unchanged.clone(), h1_alive]),
                                    same,
                                ));
                            }
                            Binding::Row(h2)
                        }
                        None => {
                            let fresh = self.fresh_value(&return_type);
                            match (&return_unchanged, prev_result) {
                                (Some(unchanged), Some(Binding::Scalar(v1))) => Binding::Scalar(self.store.ite(unchanged, v1, fresh)),
                                _ => Binding::Scalar(fresh),
                            }
                        }
                    }
                } else {
                    match resource_type(&return_type) {
                        Some(ridx) => Binding::Row(self.bind_existing_row(ridx, var_name, true, guard)),
                        None => Binding::Scalar(self.fresh_value(&return_type)),
                    }
                }
            } else {
                self.environment(loc, "call result", |ex| match resource_type(&return_type) {
                    Some(ridx) => Binding::Row(ex.bind_existing_row(ridx, var_name, true, guard)),
                    None => Binding::Scalar(ex.fresh_value(&return_type)),
                })
            }
        });

        if !self.replaying && self.duplicate_run.is_none() {
            if let Some(key) = call_key {
                let slots_after = self.snapshot_relevant_slots(&relevant_types);
                self.call_replays.insert(
                    key,
                    CallReplay {
                        ran: guard.clone(),
                        args: arg_vals,
                        relevant_types,
                        slots_before,
                        slots_after,
                        result: result_binding.clone(),
                    },
                );
            }
        }
        if let (Some(var_name), Some(binding)) = (result_var, result_binding) {
            self.bindings.push((var_name.to_string(), binding));
        }
    }

    /// Records events spawned inside `root_cidx` and its transitive action callees when
    /// `self.record_spawns` is enabled, mapping caller arguments through parameter positions.
    fn record_callee_spawns(&mut self, root_cidx: usize, args: &[Expr], guard: &BoolExpr) {
        let passed: Vec<Option<Binding>> = args
            .iter()
            .map(|arg| match &arg.kind {
                ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } if self.lookup_row(name).is_some() => {
                    self.lookup(name).cloned()
                }
                _ => Some(Binding::Scalar(self.eval(arg))),
            })
            .collect();
        let spec = self.verifier.spec;
        let flows = &self.verifier.summary;
        let mut stack = vec![(root_cidx, passed)];
        let mut visited = vec![false; spec.actions.len()];
        visited[root_cidx] = true;
        let mut spawned_sites: Vec<(String, Vec<Option<Binding>>, bool)> = Vec::new();
        while let Some((aidx, cur_args)) = stack.pop() {
            let params = &spec.actions[aidx].params;
            let branches: Vec<&[Stmt]> = flows.branch_stmts(aidx).collect();
            let multi_branch = branches.len() > 1;
            for stmts in branches {
                collect_action_spawns(
                    spec,
                    params,
                    &cur_args,
                    stmts,
                    multi_branch,
                    &mut stack,
                    &mut visited,
                    &mut spawned_sites,
                );
            }
        }
        for (event, mapped_args, conditional) in spawned_sites {
            let spawn_guard = if conditional {
                BoolExpr::and(vec![guard.clone(), self.store.fresh_bool()])
            } else {
                guard.clone()
            };
            self.spawned.push(SpawnedEvent { event, args: mapped_args, guard: spawn_guard });
        }
    }

    /// Per rule: may a callee's (or a loop's earlier iterations') changes be assumed to keep
    /// it on a row that satisfied every rule before? Only in the invariant check
    /// (`hypotheses`), and only for a callee proven to preserve it (`preserved_by_action`) or
    /// a loop whose iteration check did not find it broken (that check is the inductive step,
    /// so within its own flow the loop is trusted until it fails). `None`: only the row-local
    /// rules, of a row that satisfied them before.
    fn havoc_trust(&self, callee: Option<&str>, loop_loc: Option<SrcLoc>) -> Option<Vec<bool>> {
        let hypotheses = self.hypotheses.as_ref()?;
        let rules = self.rules.len();
        Some(match (callee, loop_loc) {
            (Some(name), _) => hypotheses.preserved_by_action.get(name).cloned().unwrap_or_else(|| vec![false; rules]),
            (None, Some(loc)) => (0..rules).map(|r| !hypotheses.loop_breaks.contains(&(loc, r))).collect(),
            (None, None) => vec![false; rules],
        })
    }

    /// Before a callee's or earlier loop iterations' writes to `cells` (`(type, cell)`), for
    /// each bound row whose rules read one of them.
    fn begin_havoc(&mut self, cells: Vec<(usize, Cell)>, trust: Option<Vec<bool>>) -> HavocStart {
        self.havocking = true;
        let rules = self.rules;
        let mut held = Vec::new();
        for slot in 0..self.slots.len() {
            let s = &self.slots[slot];
            let ridx = s.ridx;
            let full =
                trust.is_some() && s.pre_fully_assumed && !s.created && !s.bound_by_rules && self.untouched_by_flow(slot);
            let affected = rules
                .iter()
                .any(|r| r.ridx == ridx && (r.row_local || full) && cells.iter().any(|&(t, c)| r.reads(t, c)));
            if !affected {
                continue;
            }
            if full {
                held.push((slot, None));
            } else {
                let holds = self.row_local_rules_hold(slot);
                held.push((slot, Some(holds)));
            }
        }
        HavocStart { cells, trust, held }
    }

    /// See `begin_havoc`.
    fn end_havoc(&mut self, start: HavocStart) {
        let live = self.live.clone();
        let rules = self.rules;
        let trusted = |r: usize| rules[r].row_local || start.trust.as_ref().is_some_and(|t| t[r]);
        for (slot, before) in start.held {
            let after = match before {
                Some(before) => {
                    let after = self.row_local_rules_hold(slot);
                    BoolExpr::implies(BoolExpr::and(vec![live.clone(), before]), after)
                }
                None => {
                    let ridx = self.slots[slot].ridx;
                    let kept: Vec<usize> = (0..rules.len()).filter(|&r| rules[r].ridx == ridx && trusted(r)).collect();
                    let holds = self.rules_hold_now(slot, &kept);
                    BoolExpr::implies(live.clone(), holds)
                }
            };
            self.store.constrain(after);
        }
        for (r, rule) in rules.iter().enumerate() {
            if !trusted(r) && start.cells.iter().any(|&(t, c)| rule.reads(t, c)) && !self.window_distrusted.contains(&r) {
                self.window_distrusted.push(r);
            }
        }
        self.havocking = false;
    }

    /// Can no statement of the flow have broken a rule on the row since the window start?
    fn untouched_by_flow(&self, slot: usize) -> bool {
        let s = &self.slots[slot];
        !s.may_break_rules
            && !self.flow_may_have_broken(s.ridx)
            && !self.window_distrusted.iter().any(|&r| self.rules[r].ridx == s.ridx)
            && !self
                .rules
                .iter()
                .any(|r| r.ridx == s.ridx && s.flow_written.iter().any(|&c| c != Cell::Alive && r.reads(s.ridx, c)))
    }

    /// Did a statement of the flow change, since the window start, a cell some rule of type
    /// `ridx` may read on a row other than the one it is about (through a reference)?
    pub(super) fn flow_may_have_broken(&self, ridx: usize) -> bool {
        self.rules.iter().filter(|r| r.ridx == ridx).any(|r| {
            self.window_writes.iter().any(|&(t, c)| r.reads(t, c) && (t != ridx || r.foreign_types.contains(&ridx)))
        })
    }

    /// A row the callee may have created: valid right after the call, checked like a created
    /// row at the caller's next commit point, and available to `let r = call X()`.
    fn bind_call_created_row(&mut self, ridx: usize, callee: &str, loc: SrcLoc) -> usize {
        let name = format!("{} created by {}", self.verifier.spec.resources[ridx].name, callee);
        let slot = self.new_slot(ridx, &name, SlotKind::CreatedByCall);
        let created = BoolExpr::and(vec![self.live.clone(), self.store.fresh_bool()]);
        let created = self.store.named(created);
        self.set_cell(slot, Cell::Alive, Val::Bool(created.clone()), true);
        self.slots[slot].note_write(Cell::Alive, loc);
        self.note_type_changed(ridx, Cell::Alive);
        let rules = self.rules;
        for rule in rules.iter().filter(|r| r.ridx == ridx) {
            let holds = self.rule_holds_on(rule, slot, false);
            self.store.constrain(BoolExpr::implies(created.clone(), holds));
        }
        slot
    }

    /// The handle's row gets unknown values in `cells` (staying valid if it was: see
    /// `begin_havoc`).
    fn havoc_handle_cells(&mut self, handle: usize, cells: &[Cell], guard: &BoolExpr, loc: SrcLoc) {
        let ridx = self.handles[handle].ridx;
        let keeps_row_local = !cells.contains(&Cell::Alive);
        let targets = self.write_targets(handle);
        let step = self.begin_step(ridx, &targets, cells, keeps_row_local);
        let mut unknowns: Vec<Vec<Option<Val>>> = vec![vec![None; cells.len()]; self.handles[handle].options.len()];
        for target in &targets {
            let slot = target.slot;
            self.pending.note_change_without_step(slot, keeps_row_local);
            let when = BoolExpr::and(vec![target.chosen.clone(), self.live.clone()]);
            for (i, &cell) in cells.iter().enumerate() {
                let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                let unknown = match &unknowns[target.option][i] {
                    Some(v) => v.clone(),
                    None => self.unknown_value(ridx, cell, &old),
                };
                unknowns[target.option][i] = Some(unknown.clone());
                let merged = self.store.ite(&when, unknown, old);
                self.set_cell(slot, cell, merged, true);
                self.slots[slot].note_write(cell, loc);
                self.slots[slot].note_handle_write(cell);
                self.record_cell_write(slot, cell, loc);
            }
        }
        self.finish_step(step, guard, None);
        for &cell in cells {
            self.note_type_changed(ridx, cell);
        }
    }

    /// Every row of each listed type gets unknown values in the listed cells (rows valid before
    /// stay valid: see `begin_havoc`), including rows bound later (`TypeWideChange`).
    pub(super) fn havoc_type_cells(&mut self, type_cells: &[(usize, Cell)], guard: &BoolExpr, loc: Option<SrcLoc>) {
        for ridx in dedup(type_cells.iter().map(|(t, _)| *t)) {
            let cells: Vec<Cell> = type_cells.iter().filter(|(t, _)| *t == ridx).map(|(_, c)| *c).collect();
            self.ensure_type_witness_slot(ridx);
            for slot in self.slots_of_type(ridx) {
                let live = self.live.clone();
                for &cell in &cells {
                    let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                    let unknown = self.unknown_value(ridx, cell, &old);
                    let merged = self.store.ite(&live, unknown, old);
                    self.set_cell(slot, cell, merged, true);
                    if let Some(loc) = loc {
                        self.slots[slot].note_write(cell, loc);
                        self.record_cell_write(slot, cell, loc);
                    }
                }
                self.pending.note_change_without_step(slot, !cells.contains(&Cell::Alive));
            }
            for &cell in &cells {
                self.note_type_changed(ridx, cell);
            }
            push_unique(&mut self.pending.type_havocs, ridx);
            for slot in self.slots_of_type(ridx) {
                self.link_to_earlier_copies(slot, &cells, false);
            }
            self.type_wide_changes.push(TypeWideChange::Havoc { ridx, cells, guard: guard.clone() });
        }
    }

    /// `delete R by(key)`: rows of R matching `key` are deleted afterwards, bound or not.
    pub(super) fn delete_some_rows(&mut self, ridx: usize, key_expr: &Expr, guard: &BoolExpr, loc: SrcLoc) {
        let key = self.eval(key_expr).into_int();
        self.ensure_type_witness_slot(ridx);
        for slot in self.slots_of_type(ridx) {
            let matches_key = self.static_application(StaticFn::KeyDelete(ridx), vec![self.slots[slot].id.clone(), key.clone()]);
            let deleted = BoolExpr::and(vec![self.live.clone(), matches_key]);
            let alive = BoolExpr::and(vec![self.slots[slot].cur.alive.clone(), BoolExpr::not(deleted)]);
            let alive = self.store.named(alive);
            self.set_cell(slot, Cell::Alive, Val::Bool(alive), false);
            self.slots[slot].note_write(Cell::Alive, loc);
            self.record_cell_write(slot, Cell::Alive, loc);
        }
        for slot in self.slots_of_type(ridx) {
            self.link_to_earlier_copies(slot, &[Cell::Alive], false);
        }
        self.note_type_changed(ridx, Cell::Alive);
        self.type_wide_changes.push(TypeWideChange::Kill { ridx, key, guard: guard.clone() });
    }
}

fn dedup(items: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut out = Vec::new();
    for item in items {
        push_unique(&mut out, item);
    }
    out
}

fn loop_body_has_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|st| match &st.kind {
        StmtKind::Return { .. } => true,
        StmtKind::If { then_body, else_body, .. } => loop_body_has_return(then_body) || loop_body_has_return(else_body),
        StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => loop_body_has_return(body),
        _ => false,
    })
}

fn map_callee_arg(params: &[ParamDecl], cur_args: &[Option<Binding>], expr: &Expr) -> Option<Binding> {
    match &expr.kind {
        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => {
            let pidx = params.iter().position(|p| p.name == *name)?;
            cur_args.get(pidx)?.clone()
        }
        ExprKind::Ident { state_val_idx: Some(s), .. } => Some(Binding::Scalar(Val::Int(crate::smt::LinExpr::constant(*s as i64)))),
        ExprKind::Ident { system_idx: Some(sys), .. } => {
            Some(Binding::Scalar(Val::Int(crate::smt::LinExpr::constant(super::eval::system_actor_value(*sys)))))
        }
        ExprKind::IntLit(n) => Some(Binding::Scalar(Val::Int(crate::smt::LinExpr::constant(*n)))),
        ExprKind::BoolLit(b) => Some(Binding::Scalar(Val::Bool(if *b { BoolExpr::True } else { BoolExpr::False }))),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_action_spawns(
    spec: &Spec,
    params: &[ParamDecl],
    cur_args: &[Option<Binding>],
    stmts: &[Stmt],
    conditional: bool,
    stack: &mut Vec<(usize, Vec<Option<Binding>>)>,
    visited: &mut [bool],
    out: &mut Vec<(String, Vec<Option<Binding>>, bool)>,
) {
    let mut shadowed: Vec<String> = Vec::new();
    for st in stmts {
        match &st.kind {
            StmtKind::Spawn { event_name, args, .. } => {
                let mapped: Vec<Option<Binding>> = args
                    .iter()
                    .map(|a| {
                        if matches!(&a.kind, ExprKind::Ident { name, .. } if shadowed.contains(name)) {
                            None
                        } else {
                            map_callee_arg(params, cur_args, a)
                        }
                    })
                    .collect();
                out.push((event_name.clone(), mapped, conditional));
            }
            StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                if let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) {
                    if !visited[cidx] {
                        visited[cidx] = true;
                        let mapped: Vec<Option<Binding>> = args
                            .iter()
                            .map(|a| {
                                if matches!(&a.kind, ExprKind::Ident { name, .. } if shadowed.contains(name)) {
                                    None
                                } else {
                                    map_callee_arg(params, cur_args, a)
                                }
                            })
                            .collect();
                        stack.push((cidx, mapped));
                    }
                }
                if let StmtKind::LetCall { var_name, .. } = &st.kind {
                    shadowed.push(var_name.clone());
                }
            }
            StmtKind::Create { var_name: Some(v), .. }
            | StmtKind::Upsert { var_name: Some(v), .. }
            | StmtKind::Query { var_name: Some(v), .. } => shadowed.push(v.clone()),
            StmtKind::If { then_body, else_body, .. } => {
                collect_action_spawns(spec, params, cur_args, then_body, true, stack, visited, out);
                collect_action_spawns(spec, params, cur_args, else_body, true, stack, visited, out);
            }
            StmtKind::Tx { body, .. } => {
                collect_action_spawns(spec, params, cur_args, body, conditional, stack, visited, out);
            }
            StmtKind::ForQuery { var_name, body, .. } => {
                let mut inner_params = params.to_vec();
                let mut inner_args = cur_args.to_vec();
                if let Some(pos) = inner_params.iter().position(|p| p.name == *var_name) {
                    if pos < inner_args.len() {
                        inner_args[pos] = None;
                    }
                    inner_params[pos].name.clear();
                }
                collect_action_spawns(spec, &inner_params, &inner_args, body, true, stack, visited, out);
            }
            StmtKind::Return { .. } => {
                // Statements after an unconditional return never execute.
                break;
            }
            _ => {}
        }
    }
}
