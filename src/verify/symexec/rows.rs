//! Row slots, aliasing handles, query/loop row selection, reference resolution, copy linking,
//! and cell reads/writes (`assign`, `upsert`, `write_each`).

use super::constraints::{same_bool, same_val};
use super::effects::{field_cell_of, Cell};
use super::eval::val_equal;
use super::{
    Binding, CachedDefinition, CellWrite, Handle, QueryFilter, RowSlot, RowValues, SlotKind, StateWrite, StaticFn,
    SymExec, TypeWideChange, WriteTarget,
};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, SatResult};
use crate::verify::{push_unique, Val};

impl SymExec<'_, '_> {
    /// Ensures duplicate-run checks have at least one existing witness row for `ridx` when a
    /// type-wide mutation (`call`, `for` loop, or `delete R by(key)`) touches `ridx` without any
    /// bound handle of that type.
    pub(super) fn ensure_type_witness_slot(&mut self, ridx: usize) {
        if !self.model_concurrency && self.slots_of_type(ridx).is_empty() {
            let name = format!("some {}", self.verifier.spec.resources[ridx].name);
            self.new_slot(ridx, &name, SlotKind::Existing);
        }
    }

    pub(super) fn record_cell_write(&mut self, slot: usize, cell: Cell, loc: SrcLoc) {
        self.cell_writes.push(CellWrite { slot, cell, loc });
    }

    /// `upsert R {...}`: an existing row is updated, or (if none matches, or the matching row
    /// was deleted) a new row starts in the initial state. A duplicate run finds the row that
    /// the first run inserted or updated, unless the first run deleted it (in which case
    /// `!cur.alive` resets `.state` to `initial`) or never executed this `upsert` at all.
    pub(super) fn upsert(&mut self, handle: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        let ridx = self.handles[handle].ridx;
        let writes_state = fields.iter().any(|(fname, _)| fname == "state");
        let before_alive = writes_state
            .then(|| self.read_cell(handle, Cell::Alive).map(Val::into_bool).unwrap_or(BoolExpr::True));
        let before_state = writes_state.then(|| self.read_cell(handle, Cell::State).map(Val::into_int)).flatten();
        let mut upsert_no_match = None;

        if let Some(initial) = self.verifier.spec.resources[ridx].initial_state_idx {
            let first_ran = match self.environment(loc, "upsert_ran", |_| Binding::Scalar(Val::Bool(guard.clone()))) {
                Binding::Scalar(Val::Bool(b)) => b,
                _ => BoolExpr::False,
            };
            let base_no_match =
                match self.environment(loc, "upsert_no_match", |ex| Binding::Scalar(Val::Bool(ex.store.fresh_bool()))) {
                    Binding::Scalar(Val::Bool(b)) => b,
                    _ => BoolExpr::False,
                };
            // On replay after the first run executed this upsert (`first_ran` holds), the row
            // slot was already chosen (`no_match` is false); if the first run never reached this
            // upsert (`!first_ran`), `base_no_match` still applies.
            let no_match = if self.replaying {
                BoolExpr::and(vec![BoolExpr::not(first_ran), base_no_match])
            } else {
                base_no_match
            };
            upsert_no_match = Some((initial, no_match.clone()));
            self.write_each(
                handle,
                Cell::State,
                |ex, slot| {
                    let cur = ex.slots[slot].cur.clone();
                    let inserted = BoolExpr::or(vec![no_match.clone(), BoolExpr::not(cur.alive.clone())]);
                    let old_state = cur.state.clone().map_or(Val::Int(LinExpr::constant(0)), Val::Int);
                    ex.store.ite(&inserted, Val::Int(LinExpr::constant(initial as i64)), old_state)
                },
                guard,
                loc,
            );
        }
        self.write_each(handle, Cell::Alive, |_, _| Val::Bool(BoolExpr::True), guard, loc);
        self.apply_initializers(handle, fields, guard, loc);

        if writes_state {
            if let Some(Val::Int(after)) = self.read_cell(handle, Cell::State) {
                match (upsert_no_match, before_alive) {
                    (Some((initial, no_match)), Some(was_alive)) => {
                        if let Some(before) = before_state {
                            let existing_guard =
                                BoolExpr::and(vec![guard.clone(), BoolExpr::not(no_match.clone()), was_alive.clone()]);
                            self.state_writes.push(StateWrite {
                                ridx,
                                guard: existing_guard,
                                before,
                                after: after.clone(),
                                assumptions_len: None,
                            });
                        }
                        let inserted_guard =
                            BoolExpr::and(vec![guard.clone(), BoolExpr::or(vec![no_match, BoolExpr::not(was_alive)])]);
                        self.state_writes.push(StateWrite {
                            ridx,
                            guard: inserted_guard,
                            before: LinExpr::constant(initial as i64),
                            after,
                            assumptions_len: None,
                        });
                    }
                    _ => {
                        if let Some(before) = before_state {
                            self.state_writes.push(StateWrite {
                                ridx,
                                guard: guard.clone(),
                                before,
                                after,
                                assumptions_len: None,
                            });
                        }
                    }
                }
            }
        }
    }

    /// `create R {...}`: allocates a fresh row starting in `initial` (if declared) and applies
    /// field initializers. When an explicit `state` initializer overrides `initial`, records the
    /// `initial -> state` transition so liveness checks detect newly created trap states.
    pub(super) fn exec_create(
        &mut self,
        ridx: usize,
        name: &str,
        fields: &[(String, Expr)],
        guard: &BoolExpr,
        loc: SrcLoc,
    ) -> usize {
        let slot = self.new_slot(ridx, name, SlotKind::Created);
        let handle = self.certain_handle(slot);
        self.write_each(handle, Cell::Alive, |_, _| Val::Bool(BoolExpr::True), guard, loc);
        if self.verifier.spec.resources[ridx].initial_state_idx.is_some() {
            if let Some((_, state_expr)) = fields.iter().rev().find(|(fname, _)| fname == "state") {
                self.record_state_write(handle, state_expr, guard);
            }
        }
        self.apply_initializers(handle, fields, guard, loc);
        handle
    }

    pub(super) fn apply_initializers(&mut self, handle: usize, fields: &[(String, Expr)], guard: &BoolExpr, loc: SrcLoc) {
        for (fname, value) in fields {
            if let Some(cell) = field_cell_of(self.verifier.spec, self.handles[handle].ridx, fname) {
                self.assign(handle, cell, value, guard, loc);
            }
        }
    }

    pub(super) fn bind_optional(&mut self, var_name: &Option<String>, binding: Binding) {
        if let Some(v) = var_name {
            self.bindings.push((v.clone(), binding));
        }
    }

    /// `handle.cell = value`. The value is evaluated once per row the handle may be, with the
    /// handle's own reads taken from that row: `x.n = x.n + 1` then updates row `r` to
    /// `r.n + 1` rather than to "whatever x reads, plus one", which keeps chains of writes
    /// through possibly-aliased handles easy for the solver.
    pub(super) fn assign(&mut self, handle: usize, cell: Cell, value: &Expr, guard: &BoolExpr, loc: SrcLoc) {
        if self.handles[handle].options.len() == 1 {
            let v = self.eval(value);
            return self.write_each(handle, cell, |_, _| v.clone(), guard, loc);
        }
        self.write_each(
            handle,
            cell,
            |ex, slot| {
                let saved = ex.focus.replace((handle, slot));
                let v = ex.eval(value);
                ex.focus = saved;
                v
            },
            guard,
            loc,
        );
    }

    /// Stores `value_on(slot)` into the cell of every row the handle may be, where it is that
    /// row, and the same value into the copies of that row (see `write_targets`).
    pub(super) fn write_each(
        &mut self,
        handle: usize,
        cell: Cell,
        mut value_on: impl FnMut(&mut Self, usize) -> Val,
        guard: &BoolExpr,
        loc: SrcLoc,
    ) {
        let ridx = self.handles[handle].ridx;
        let targets = self.write_targets(handle);
        let options: Vec<usize> = self.handles[handle].options.iter().map(|(slot, _)| *slot).collect();
        let option_values: Vec<Val> = options.into_iter().map(|slot| value_on(self, slot)).collect();
        let values: Vec<Val> = targets.iter().map(|t| option_values[t.option].clone()).collect();
        // Deleting a row cannot make a rule fail (rules only constrain existing rows).
        let deletes = cell == Cell::Alive && values.iter().all(|v| matches!(v, Val::Bool(BoolExpr::False)));
        let step = if deletes { None } else { self.begin_step(ridx, &targets, &[cell], false) };
        for (target, value) in targets.iter().zip(values.iter().cloned()) {
            let slot = target.slot;
            let Some(old) = self.slots[slot].cur.get(cell) else { continue };
            let when = BoolExpr::and(vec![target.chosen.clone(), self.live.clone()]);
            let merged = self.store.ite(&when, value, old);
            self.set_cell(slot, cell, merged, true);
            self.slots[slot].note_write(cell, loc);
            self.slots[slot].note_handle_write(cell);
            if !self.slots[slot].flow_written.contains(&cell) {
                self.slots[slot].flow_written.push(cell);
            }
            self.cell_writes.push(CellWrite { slot, cell, loc });
        }
        self.finish_step(step, guard, Some((cell, &values)));
        self.pending.last_write = Some(loc);
        self.note_type_changed(ridx, cell);
    }

    /// The rows a write through the handle may change: its options, and for an option bound
    /// by reference every other reference row of its type with an equal id.
    pub(super) fn write_targets(&mut self, handle: usize) -> Vec<WriteTarget> {
        let options = self.handles[handle].options.clone();
        let mut targets: Vec<WriteTarget> = options
            .iter()
            .enumerate()
            .map(|(option, (slot, chosen))| WriteTarget { slot: *slot, chosen: chosen.clone(), option })
            .collect();
        for (option, (slot, chosen)) in options.iter().enumerate() {
            for copy in self.possible_copies(*slot) {
                let same = self.same_reference_id(*slot, copy);
                targets.push(WriteTarget { slot: copy, chosen: BoolExpr::and(vec![chosen.clone(), same]), option });
            }
        }
        targets
    }

    /// The other reference rows of the slot's type that may be the same row.
    pub(super) fn possible_copies(&self, slot: usize) -> Vec<usize> {
        let s = &self.slots[slot];
        if !s.by_reference {
            return Vec::new();
        }
        self.slots_of_type(s.ridx)
            .into_iter()
            .filter(|&other| other != slot && self.slots[other].by_reference)
            .filter(|&other| !matches!(BoolExpr::eq_lin(&s.id, &self.slots[other].id), BoolExpr::False))
            .collect()
    }

    /// Is the slot's current value of `cell` another expression than its window-start value?
    fn changed_since_pre(&self, slot: usize, cell: Cell) -> bool {
        let s = &self.slots[slot];
        match (s.pre.get(cell), s.cur.get(cell)) {
            (Some(pre), Some(cur)) => !same_val(&pre, &cur),
            _ => true,
        }
    }

    /// "Two reference rows are copies of one row": their ids are equal.
    pub(super) fn same_reference_id(&mut self, a: usize, b: usize) -> BoolExpr {
        let key = (a.min(b), a.max(b));
        if let Some(same) = self.same_reference_ids.get(&key) {
            return same.clone();
        }
        let same = BoolExpr::eq_lin(&self.slots[a].id, &self.slots[b].id);
        let same = self.store.named(same);
        self.same_reference_ids.insert(key, same.clone());
        self.cache_log.push(CachedDefinition::SameReferenceId(key));
        same
    }

    /// Links `slot` to earlier reference copies on `cells` (`pre` or `cur`).
    pub(super) fn link_to_earlier_copies(&mut self, slot: usize, cells: &[Cell], pre: bool) {
        for other in self.possible_copies(slot).into_iter().filter(|&other| other < slot) {
            self.link_to_earlier_copy(slot, other, cells, pre);
        }
    }

    fn link_to_earlier_copy(&mut self, slot: usize, other: usize, cells: &[Cell], pre: bool) {
        let (mine, theirs) = if pre {
            (&self.slots[slot].pre, &self.slots[other].pre)
        } else {
            (&self.slots[slot].cur, &self.slots[other].cur)
        };
        let pairs: Vec<(Val, Val)> = cells.iter().filter_map(|&cell| Some((mine.get(cell)?, theirs.get(cell)?))).collect();
        let ids = [self.slots[slot].id.clone(), self.slots[other].id.clone()];
        for (a, b) in pairs {
            self.store.link(&ids, &a, &b);
        }
    }

    /// Matches a new reference row's current values with earlier copies where their ids agree.
    fn match_earlier_copies_now(&mut self, slot: usize) {
        let earlier: Vec<usize> = self.possible_copies(slot).into_iter().filter(|&other| other < slot).collect();
        let (unwritten, written): (Vec<usize>, Vec<usize>) =
            earlier.into_iter().partition(|&other| self.slots[other].handle_written.is_empty());
        if !written.is_empty() {
            let own = self.slots[slot].cur.clone();
            let copies: Vec<(usize, RowValues)> = written.into_iter().map(|other| (other, self.slots[other].cur.clone())).collect();
            self.slots[slot].cur = self.take_over_copies(slot, own.clone(), &copies);
            self.slots[slot].took_over = Some((own, copies));
        }
        for other in unwritten {
            let cells = self.slots[slot].cur.cells();
            let changed: Vec<Cell> =
                cells.into_iter().filter(|&c| self.changed_since_pre(slot, c) || self.changed_since_pre(other, c)).collect();
            self.link_to_earlier_copy(slot, other, &changed, false);
        }
    }

    fn take_over_copies(&mut self, slot: usize, mut own: RowValues, copies: &[(usize, RowValues)]) -> RowValues {
        let own_pre = self.slots[slot].pre.clone();
        let unchanged = |value: &Val, pre: &RowValues, cell: Cell| pre.get(cell).is_some_and(|p| same_val(value, &p));
        for cell in own.cells() {
            let Some(my_value) = own.get(cell) else { continue };
            let changed: Vec<(usize, Val)> = copies
                .iter()
                .filter_map(|(other, theirs)| Some((*other, theirs.get(cell)?)))
                .filter(|(other, their_value)| {
                    !unchanged(&my_value, &own_pre, cell) || !unchanged(their_value, &self.slots[*other].pre, cell)
                })
                .collect();
            if changed.is_empty() {
                continue;
            }
            let taken = self.store.fresh_like(&my_value);
            let mut same_as_some = Vec::new();
            for (other, their_value) in changed {
                let ids = [self.slots[slot].id.clone(), self.slots[other].id.clone()];
                self.store.link(&ids, &taken, &their_value);
                same_as_some.push(self.same_reference_id(other, slot));
            }
            let same_as_some = self.store.named(BoolExpr::or(same_as_some));
            let value = self.store.ite(&same_as_some, taken, my_value);
            own.set(cell, value);
        }
        own
    }

    /// The values of `slot` on a path that never bound it, given the values `earlier` has
    /// there for every lower slot.
    fn values_where_unbound(&mut self, slot: usize, earlier: &[(RowValues, u64)]) -> (RowValues, u64) {
        let initial = self.slots[slot].initial.clone();
        let Some((own, copies_then)) = self.slots[slot].took_over.clone() else { return initial };
        let copies_here: Vec<(usize, RowValues)> =
            copies_then.iter().map(|(other, _)| (*other, earlier[*other].0.clone())).collect();
        let same_as_when_bound = copies_then.iter().zip(&copies_here).all(|((_, then), (_, here))| {
            then.cells().into_iter().all(|c| match (then.get(c), here.get(c)) {
                (Some(a), Some(b)) => same_val(&a, &b),
                (a, b) => a.is_none() && b.is_none(),
            })
        });
        if same_as_when_bound {
            return initial;
        }
        let values = self.take_over_copies(slot, own, &copies_here);
        (values, self.new_stamp())
    }

    /// The values of every slot in a saved branch state, including slots allocated after it
    /// was saved (`values_where_unbound`).
    pub(super) fn complete_branch_cells(&mut self, cells: &[(RowValues, u64)]) -> Vec<(RowValues, u64)> {
        let mut complete = cells.to_vec();
        for slot in cells.len()..self.slots.len() {
            let values = self.values_where_unbound(slot, &complete);
            complete.push(values);
        }
        complete
    }

    pub(super) fn set_cell(&mut self, slot: usize, cell: Cell, value: Val, dirty: bool) {
        let stamp = self.new_stamp();
        let s = &mut self.slots[slot];
        s.cur.set(cell, value);
        s.stamp = stamp;
        let ridx = s.ridx;
        self.pending.mark(dirty.then_some(slot), ridx, cell);
        self.observed_since_rebase = true;
    }

    pub(super) fn note_type_changed(&mut self, ridx: usize, cell: Cell) {
        push_unique(&mut self.mutated_types, ridx);
        if self.havocking {
            push_unique(&mut self.window_havocs, (ridx, cell));
        } else {
            push_unique(&mut self.window_writes, (ridx, cell));
        }
        self.pending.mark(None, ridx, cell);
        self.change_counter += 1;
        self.cell_epochs.insert((ridx, cell), self.change_counter);
    }

    pub(super) fn new_stamp(&mut self) -> u64 {
        self.next_stamp += 1;
        self.next_stamp
    }

    /* ---- Rows ---- */

    pub(super) fn slots_of_type(&self, ridx: usize) -> Vec<usize> {
        (0..self.slots.len()).filter(|&s| self.slots[s].ridx == ridx).collect()
    }

    /// A row that exists before the flow runs (or, for `upsert`, may not): any row of R, so
    /// either one of the rows bound so far or a new one. `guard`: where the statement runs.
    pub(super) fn bind_existing_row(&mut self, ridx: usize, name: &str, require_alive: bool, guard: &BoolExpr) -> usize {
        self.select_row(ridx, name, require_alive, &[], guard)
    }

    /// Selects a row matching `filters` for `query R by(...)` or `bind_existing_row`.
    pub(super) fn select_row(
        &mut self,
        ridx: usize,
        name: &str,
        require_alive: bool,
        filters: &[QueryFilter],
        guard: &BoolExpr,
    ) -> usize {
        let earlier = self.candidate_earlier_slots(ridx, filters, guard);
        let own = self.new_slot(ridx, name, SlotKind::Existing);
        let own_matches = self.filters_hold(own, filters);
        self.record_slot_filter_facts(own, filters, &own_matches, guard);
        let may_find_nothing = !filters.is_empty() || (require_alive && !matches!(self.slots[own].cur.alive, BoolExpr::True));
        let ran = if may_find_nothing {
            let found = self.store.fresh_bool();
            if let Some(loc) = self.query_stmt_loc.take().filter(|_| self.tx_depth == 0) {
                let none = self.store.named(BoolExpr::and(vec![guard.clone(), BoolExpr::not(found.clone())]));
                if self.check_rules {
                    self.check_pending_rules(super::Checkpoint::Commit, &none, loc);
                }
                self.record_duplicate_commit(&none);
            }
            self.continue_only_where(guard, found.clone());
            BoolExpr::and(vec![guard.clone(), found])
        } else {
            guard.clone()
        };
        let ran = self.store.named(ran);
        self.finish_row_selection(ridx, earlier, own, own_matches, require_alive, &ran)
    }

    /// Selects the peeled iteration row of `for v in query R by(...)` under `body_guard`
    /// (`guard && loop_runs`). Unlike `select_row` for `query`, a running loop arm already
    /// asserts at least one matching row exists, so it never aborts/stops the enclosing flow.
    pub(super) fn select_loop_row(&mut self, ridx: usize, name: &str, filters: &[QueryFilter], body_guard: &BoolExpr) -> usize {
        let earlier = self.candidate_earlier_slots(ridx, filters, body_guard);
        let own = self.new_slot(ridx, name, SlotKind::Existing);
        let own_matches = self.filters_hold(own, filters);
        self.record_slot_filter_facts(own, filters, &own_matches, body_guard);
        let ran = self.store.named(body_guard.clone());
        self.finish_row_selection(ridx, earlier, own, own_matches, true, &ran)
    }

    fn candidate_earlier_slots(&self, ridx: usize, filters: &[QueryFilter], guard: &BoolExpr) -> Vec<(usize, BoolExpr)> {
        let mut earlier = Vec::new();
        for slot in self.slots_of_type(ridx) {
            if self.contradicts_known_constants(slot, filters, guard) {
                continue;
            }
            let matches = self.filters_hold(slot, filters);
            if !self.contradicts_known_facts(slot, &matches, guard) {
                earlier.push((slot, matches));
            }
        }
        earlier
    }

    fn record_slot_filter_facts(&mut self, slot: usize, filters: &[QueryFilter], matches: &BoolExpr, guard: &BoolExpr) {
        self.slots[slot].facts.push((guard.clone(), matches.clone()));
        for (value, constant) in self.constant_field_filters(slot, filters) {
            self.slots[slot].known_constants.push((guard.clone(), value, constant));
        }
    }

    fn finish_row_selection(
        &mut self,
        ridx: usize,
        earlier: Vec<(usize, BoolExpr)>,
        own: usize,
        own_matches: BoolExpr,
        require_alive: bool,
        ran: &BoolExpr,
    ) -> usize {
        if earlier.is_empty() {
            self.store.constrain(BoolExpr::implies(ran.clone(), own_matches));
            if require_alive {
                let alive = self.slots[own].cur.alive.clone();
                self.store.constrain(BoolExpr::implies(ran.clone(), alive));
            }
            return self.certain_handle(own);
        }
        let mut options = Vec::new();
        for (slot, matches) in earlier {
            let chosen = self.store.fresh_bool();
            self.store.constrain(BoolExpr::implies(chosen.clone(), matches));
            if let Some(introduced) = self.slots[slot].introduced_by.clone() {
                self.store.constrain(BoolExpr::implies(chosen.clone(), introduced));
            }
            options.push((slot, chosen));
        }
        let own_chosen = self.store.fresh_bool();
        self.store.constrain(BoolExpr::implies(own_chosen.clone(), own_matches));
        self.slots[own].introduced_by = Some(own_chosen.clone());
        options.push((own, own_chosen.clone()));
        let chosen: Vec<BoolExpr> = options.iter().map(|(_, c)| c.clone()).collect();
        self.constrain_exactly_one_where(&chosen, ran);
        self.distinct_rows.push(BoolExpr::implies(ran.clone(), own_chosen));
        if require_alive {
            for (slot, chosen) in &options {
                let alive = self.slots[*slot].cur.alive.clone();
                self.store.constrain(BoolExpr::implies(chosen.clone(), alive));
            }
        }
        self.add_handle(ridx, options)
    }

    /// Constrains every currently bound slot of `ridx` not to be a live row matching `filters`
    /// where `when` holds (e.g. a concrete loop that ran zero iterations or drained all matches).
    pub(super) fn constrain_no_matching_bound_row(&mut self, ridx: usize, filters: &[QueryFilter], when: &BoolExpr) {
        for slot in self.slots_of_type(ridx) {
            let exists = self.slots[slot].introduced_by.clone().unwrap_or(BoolExpr::True);
            let alive = self.slots[slot].cur.alive.clone();
            let matches = self.filters_hold(slot, filters);
            self.store.constrain(BoolExpr::implies(
                BoolExpr::and(vec![when.clone(), exists, alive]),
                BoolExpr::not(matches),
            ));
        }
    }

    /// On duplicate-run loop entry (`body_guard`), requires at least one live row of `ridx`
    /// (either an already-bound slot or a witness row subject to `type_wide_changes`) to satisfy
    /// `filters` before `havoc_type_cells` executes.
    pub(super) fn require_matching_row_at_entry(&mut self, ridx: usize, filters: &[QueryFilter], body_guard: &BoolExpr) {
        let mut candidates = Vec::new();
        for slot in self.slots_of_type(ridx) {
            let exists = self.slots[slot].introduced_by.clone().unwrap_or(BoolExpr::True);
            let alive = self.slots[slot].cur.alive.clone();
            let matches = self.filters_hold(slot, filters);
            candidates.push(BoolExpr::and(vec![exists, alive, matches]));
        }
        let any_bound_matches = BoolExpr::or(candidates);
        if matches!(any_bound_matches, BoolExpr::True) {
            return;
        }
        let need_witness = self
            .store
            .named(BoolExpr::and(vec![body_guard.clone(), BoolExpr::not(any_bound_matches)]));
        let name = format!("some {}", self.verifier.spec.resources[ridx].name);
        let witness = self.new_slot_with_intro(ridx, &name, SlotKind::Existing, Some(need_witness.clone()));
        let witness_matches = BoolExpr::and(vec![
            self.slots[witness].cur.alive.clone(),
            self.filters_hold(witness, filters),
        ]);
        self.store.constrain(BoolExpr::implies(need_witness, witness_matches));
    }

    /// The `by(...)` filters of a query: `col == value` columns, values evaluated now.
    pub(super) fn query_filters(&mut self, ridx: usize, cols: &[String], values: &[Option<Expr>]) -> Vec<QueryFilter> {
        let mut filters = Vec::new();
        for (col, value) in cols.iter().zip(values) {
            let (Some(value), Some(cell)) = (value, field_cell_of(self.verifier.spec, ridx, col)) else { continue };
            filters.push(QueryFilter { ridx, cell, value: self.eval(value), expr: value.clone() });
        }
        filters
    }

    fn filter_val_matches(&self, f: &QueryFilter, cell_value: &Val) -> BoolExpr {
        match (cell_value, &f.value) {
            (Val::Int(cell_value), Val::Int(wanted)) if f.cell == Cell::State => {
                let column = Expr {
                    loc: f.expr.loc,
                    kind: ExprKind::IntLit(0),
                    ty: ValueType::State { res_idx: f.ridx },
                    origin_layer: f.expr.origin_layer,
                };
                self.verifier
                    .eval_projected_state_eq(f.expr.origin_layer, &column, &f.expr, cell_value, wanted)
                    .unwrap_or_else(|| BoolExpr::eq_lin(cell_value, wanted))
            }
            (a, b) => val_equal(a, b),
        }
    }

    /// Does the row's current values satisfy every filter?
    pub(super) fn filters_hold(&self, slot: usize, filters: &[QueryFilter]) -> BoolExpr {
        let mut holds = Vec::new();
        for f in filters {
            let Some(cell_value) = self.slots[slot].cur.get(f.cell) else { continue };
            holds.push(self.filter_val_matches(f, &cell_value));
        }
        BoolExpr::and(holds)
    }

    /// Does the handle's current values satisfy every filter?
    pub(super) fn handle_filters_hold(&mut self, handle: usize, filters: &[QueryFilter]) -> BoolExpr {
        let mut holds = Vec::new();
        for f in filters {
            let Some(cell_value) = self.read_cell(handle, f.cell) else { continue };
            holds.push(self.filter_val_matches(f, &cell_value));
        }
        BoolExpr::and(holds)
    }

    /// `(the row's current field value, constant)` for every `field == constant` filter.
    fn constant_field_filters(&self, slot: usize, filters: &[QueryFilter]) -> Vec<(LinExpr, i64)> {
        let mut out = Vec::new();
        for f in filters {
            let (Cell::Field(_), Val::Int(wanted)) = (f.cell, &f.value) else { continue };
            if let (Some(Val::Int(value)), true) = (self.slots[slot].cur.get(f.cell), wanted.terms.is_empty()) {
                out.push((value, wanted.constant));
            }
        }
        out
    }

    fn contradicts_known_constants(&self, slot: usize, filters: &[QueryFilter], guard: &BoolExpr) -> bool {
        let known = &self.slots[slot].known_constants;
        if known.is_empty() {
            return false;
        }
        self.constant_field_filters(slot, filters).into_iter().any(|(value, wanted)| {
            known.iter().any(|(fact_guard, known_value, constant)| {
                *constant != wanted && *known_value == value && self.fact_applies(fact_guard, guard)
            })
        })
    }

    fn fact_applies(&self, fact_guard: &BoolExpr, guard: &BoolExpr) -> bool {
        matches!(fact_guard, BoolExpr::True)
            || same_bool(fact_guard, guard)
            || self.enclosing_guards.iter().any(|g| same_bool(fact_guard, g))
    }

    fn contradicts_known_facts(&self, slot: usize, condition: &BoolExpr, guard: &BoolExpr) -> bool {
        if matches!(condition, BoolExpr::True | BoolExpr::False) {
            return matches!(condition, BoolExpr::False);
        }
        let mut formulas: Vec<BoolExpr> = self.slots[slot]
            .facts
            .iter()
            .filter(|(g, _)| self.fact_applies(g, guard))
            .map(|(_, fact)| fact.clone())
            .collect();
        if formulas.is_empty() {
            return false;
        }
        formulas.push(condition.clone());
        matches!(self.store.solve_alone(formulas), SatResult::Unsat)
    }

    fn constrain_exactly_one_where(&mut self, choices: &[BoolExpr], ran: &BoolExpr) {
        let mut seen_before = BoolExpr::False;
        for choice in choices {
            let allowed = BoolExpr::and(vec![ran.clone(), BoolExpr::not(seen_before.clone())]);
            self.store.constrain(BoolExpr::implies(choice.clone(), allowed));
            let seen = BoolExpr::or(vec![seen_before, choice.clone()]);
            seen_before = self.store.named(seen);
        }
        self.store.constrain(BoolExpr::implies(ran.clone(), seen_before));
    }

    /// Resolves a `ref` value `id` to a handle (one of the earlier non-reference slots or a
    /// dedicated reference slot linked to earlier reference copies).
    pub(super) fn bind_reference(&mut self, ridx: usize, id: LinExpr) -> usize {
        if let Some(&(_, _, h)) = self.reference_handles.iter().rev().find(|(t, i, _)| *t == ridx && *i == id) {
            return h;
        }
        let mut options = Vec::new();
        for slot in self.slots_of_type(ridx) {
            if self.slots[slot].by_reference {
                continue;
            }
            let same = BoolExpr::eq_lin(&id, &self.slots[slot].id);
            let same = match &self.slots[slot].introduced_by {
                Some(introduced) => BoolExpr::and(vec![same, introduced.clone()]),
                None => same,
            };
            match same {
                BoolExpr::True => {
                    let h = self.certain_handle(slot);
                    self.reference_handles.push((ridx, id, h));
                    return h;
                }
                BoolExpr::False => {}
                same => options.push((slot, self.store.named(same))),
            }
        }
        let none_of_them = BoolExpr::and(options.iter().map(|(_, c)| BoolExpr::not(c.clone())).collect());
        let none_of_them = self.store.named(none_of_them);
        let intro = (!matches!(none_of_them, BoolExpr::True)).then_some(none_of_them.clone());
        let name = format!("referenced {}", self.verifier.spec.resources[ridx].name);
        let own = self.new_slot_with_intro(ridx, &name, SlotKind::Reference(id.clone()), intro);
        options.push((own, none_of_them));
        let h = self.add_handle(ridx, options);
        self.reference_handles.push((ridx, id, h));
        h
    }

    pub(super) fn certain_handle(&mut self, slot: usize) -> usize {
        let ridx = self.slots[slot].ridx;
        self.add_handle(ridx, vec![(slot, BoolExpr::True)])
    }

    fn add_handle(&mut self, ridx: usize, options: Vec<(usize, BoolExpr)>) -> usize {
        self.handles.push(Handle { ridx, options, id: None });
        self.handles.len() - 1
    }

    /// A handle that is certainly `slot` (cached), for evaluating rules on the row.
    pub(super) fn slot_view(&mut self, slot: usize) -> usize {
        if let Some(&h) = self.slot_views.get(&slot) {
            return h;
        }
        let h = self.certain_handle(slot);
        self.slot_views.insert(slot, h);
        h
    }

    pub(super) fn new_slot(&mut self, ridx: usize, name: &str, kind: SlotKind) -> usize {
        self.new_slot_with_intro(ridx, name, kind, None)
    }

    /// Allocates a new row slot, optionally pre-populating `introduced_by` so type-wide drain
    /// constraints only apply where the slot denotes an independent row.
    fn new_slot_with_intro(&mut self, ridx: usize, name: &str, kind: SlotKind, introduced_by: Option<BoolExpr>) -> usize {
        let (id, by_reference) = match &kind {
            SlotKind::Reference(id) => (id.clone(), true),
            _ => {
                self.next_label[ridx] += 1;
                (LinExpr::constant(self.next_label[ridx] - 1), false)
            }
        };
        let pre = self.fresh_values(ridx);
        let stamp = self.new_stamp();
        let idx = self.slots.len();
        if !by_reference {
            for other in self.slots_of_type(ridx).into_iter().filter(|&s| self.slots[s].by_reference) {
                self.store.constrain(BoolExpr::neq_lin(&self.slots[other].id, &id));
            }
        }
        self.slots.push(RowSlot {
            ridx,
            name: name.to_string(),
            id,
            pre: pre.clone(),
            cur: pre.clone(),
            stamp,
            created: matches!(kind, SlotKind::Created | SlotKind::CreatedByCall),
            by_reference,
            pre_fully_assumed: false,
            skipped_rules: None,
            bound_by_rules: !self.assumption_chain.is_empty(),
            initial: (pre, stamp),
            last_writes: Vec::new(),
            handle_written: Vec::new(),
            flow_written: Vec::new(),
            may_break_rules: false,
            facts: Vec::new(),
            known_constants: Vec::new(),
            took_over: None,
            introduced_by,
        });
        match kind {
            // Created rows do not exist before the `create` runs: omitted fields are unconstrained
            // arbitrary values and must NOT inherit pre-state invariant assumptions.
            SlotKind::Created => {
                let initial_state = self.verifier.spec.resources[ridx].initial_state_idx;
                let slot = &mut self.slots[idx];
                if let Some(initial) = initial_state {
                    slot.cur.state = Some(LinExpr::constant(initial as i64));
                }
                slot.cur.alive = BoolExpr::False;
            }
            SlotKind::CreatedByCall => self.slots[idx].cur.alive = BoolExpr::False,
            SlotKind::Existing => {
                self.assume_rules_on_pre(idx);
                self.apply_type_wide_changes(idx);
            }
            SlotKind::Reference(_) => {
                let cells = self.slots[idx].pre.cells();
                self.link_to_earlier_copies(idx, &cells, true);
                self.assume_rules_on_pre(idx);
                self.apply_type_wide_changes(idx);
                self.match_earlier_copies_now(idx);
            }
        }
        let slot = &mut self.slots[idx];
        slot.initial = (slot.cur.clone(), slot.stamp);
        idx
    }

    /// Replays the type-wide changes made so far on a newly bound row no handle denoted.
    fn apply_type_wide_changes(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        let mut havocked = false;
        let mut own_cells = Vec::new();
        for change_idx in 0..self.type_wide_changes.len() {
            match &self.type_wide_changes[change_idx] {
                TypeWideChange::Havoc { ridx: t, cells, guard } if *t == ridx => {
                    let (cells, guard) = (cells.clone(), guard.clone());
                    self.pending.note_change_without_step(slot, !cells.contains(&Cell::Alive));
                    for cell in cells {
                        let Some(old) = self.slots[slot].cur.get(cell) else { continue };
                        let unknown = self.unknown_value(ridx, cell, &old);
                        let merged = self.store.ite(&guard, unknown, old);
                        self.slots[slot].cur.set(cell, merged);
                        own_cells.push(cell);
                    }
                    havocked = true;
                }
                TypeWideChange::Kill { ridx: t, key, guard } if *t == ridx => {
                    let (key, guard) = (key.clone(), guard.clone());
                    let matches_key = self.static_application(StaticFn::KeyDelete(ridx), vec![self.slots[slot].id.clone(), key]);
                    let deleted = BoolExpr::and(vec![guard, matches_key]);
                    let alive = BoolExpr::and(vec![self.slots[slot].cur.alive.clone(), BoolExpr::not(deleted)]);
                    self.slots[slot].cur.alive = self.store.named(alive);
                }
                TypeWideChange::Drain { ridx: t, filters, guard } if *t == ridx => {
                    let (filters, guard) = (filters.clone(), guard.clone());
                    let exists = self.slots[slot].introduced_by.clone().unwrap_or(BoolExpr::True);
                    let mut not_written_copy = Vec::new();
                    if self.slots[slot].by_reference {
                        let written_copies: Vec<usize> = self
                            .possible_copies(slot)
                            .into_iter()
                            .filter(|&other| other < slot && !self.slots[other].handle_written.is_empty())
                            .collect();
                        for other in written_copies {
                            not_written_copy.push(BoolExpr::not(self.same_reference_id(other, slot)));
                        }
                    }
                    let alive = self.slots[slot].cur.alive.clone();
                    let matches = self.filters_hold(slot, &filters);
                    let mut premise = vec![guard, exists, alive];
                    premise.extend(not_written_copy);
                    self.store.constrain(BoolExpr::implies(BoolExpr::and(premise), BoolExpr::not(matches)));
                }
                _ => {}
            }
        }
        if havocked {
            self.assume_row_local_rules(slot, &BoolExpr::True);
        }
        let s = &self.slots[slot];
        if self.hypotheses.is_none()
            || !s.pre_fully_assumed
            || s.created
            || s.bound_by_rules
            || self.flow_may_have_broken(ridx)
            || self.window_distrusted.iter().any(|&r| self.rules[r].ridx == ridx)
        {
            return;
        }
        let rules = self.rules;
        let changed: Vec<usize> = (0..rules.len())
            .filter(|&r| rules[r].ridx == ridx && !rules[r].row_local)
            .filter(|&r| {
                let rule = &rules[r];
                self.window_havocs.iter().any(|&(t, c)| {
                    rule.reads(t, c) && (t != ridx || rule.foreign_types.contains(&ridx) || own_cells.contains(&c))
                })
            })
            .collect();
        if changed.is_empty() {
            return;
        }
        let holds = self.rules_hold_now(slot, &changed);
        let alive = self.slots[slot].cur.alive.clone();
        self.store.constrain(BoolExpr::implies(alive, holds));
    }

    /// An unknown value for a cell (a state stays one of the type's states).
    pub(super) fn unknown_value(&mut self, ridx: usize, cell: Cell, like: &Val) -> Val {
        let states = self.verifier.spec.resources[ridx].states.len();
        match cell {
            Cell::State if states > 0 => Val::Int(self.store.fresh_in_range(states)),
            _ => self.store.fresh_like(like),
        }
    }

    pub(super) fn fresh_values(&mut self, ridx: usize) -> RowValues {
        let res = &self.verifier.spec.resources[ridx];
        let n_states = res.states.len();
        let field_types: Vec<ValueType> = res.fields.iter().map(|f| f.ty.clone()).collect();
        let state = (n_states > 0).then(|| self.store.fresh_in_range(n_states));
        let fields = field_types.iter().map(|ty| self.fresh_value(ty)).collect();
        RowValues { state, fields, alive: BoolExpr::True }
    }

    /* ---- Reads ---- */

    /// The value of `cell` on the handle's row (current or pre-state values).
    pub(super) fn read_cell(&mut self, handle: usize, cell: Cell) -> Option<Val> {
        if self.tracking_reads {
            self.observed_since_rebase = true;
            self.assume_rules_on_rows_read(handle);
        }
        if let Some(handles) = &mut self.handles_read {
            push_unique(handles, handle);
        }
        let pre = self.reading_pre_state;
        let values_of = |slot: &RowSlot| if pre { slot.pre.get(cell) } else { slot.cur.get(cell) };
        if let Some((focused, slot)) = self.focus {
            if focused == handle {
                return values_of(&self.slots[slot]);
            }
        }
        let options = &self.handles[handle].options;
        if options.len() == 1 {
            return values_of(&self.slots[options[0].0]);
        }
        let candidates: Vec<(BoolExpr, Val)> =
            options.iter().filter_map(|(s, chosen)| Some((chosen.clone(), values_of(&self.slots[*s])?))).collect();
        let key = (handle, cell);
        if let Some((cached_values, value)) = self.read_cache.get(&key) {
            let unchanged = cached_values.len() == candidates.len()
                && cached_values.iter().zip(&candidates).all(|(a, (_, b))| same_val(a, b));
            if unchanged {
                return Some(value.clone());
            }
        }
        let value = self.store.fresh_like(&candidates.first()?.1);
        let formula =
            BoolExpr::and(candidates.iter().map(|(chosen, v)| BoolExpr::implies(chosen.clone(), val_equal(&value, v))).collect());
        self.store.define(&[&value], formula);
        let values = candidates.into_iter().map(|(_, v)| v).collect();
        self.read_cache.insert(key, (values, value.clone()));
        self.cache_log.push(CachedDefinition::Read(key));
        Some(value)
    }

    /// The id of the handle's row.
    pub(super) fn handle_id(&mut self, handle: usize) -> LinExpr {
        if let Some(id) = &self.handles[handle].id {
            return id.clone();
        }
        let options = self.handles[handle].options.clone();
        let id = if options.len() == 1 {
            self.slots[options[0].0].id.clone()
        } else {
            let id = self.store.fresh_int();
            let formula = BoolExpr::and(
                options
                    .iter()
                    .map(|(s, chosen)| BoolExpr::implies(chosen.clone(), BoolExpr::eq_lin(&id, &self.slots[*s].id)))
                    .collect(),
            );
            self.store.define(&[&Val::Int(id.clone())], formula);
            id
        };
        self.handles[handle].id = Some(id.clone());
        self.cache_log.push(CachedDefinition::HandleId(handle));
        id
    }

    /// "Both handles denote the same row".
    pub(super) fn same_row(&mut self, a: usize, b: usize) -> BoolExpr {
        if a == b {
            return BoolExpr::True;
        }
        let mut cases = Vec::new();
        for (sa, ca) in self.handles[a].options.clone() {
            for (sb, cb) in self.handles[b].options.clone() {
                if sa == sb {
                    cases.push(BoolExpr::and(vec![ca.clone(), cb.clone()]));
                } else if self.possible_copies(sa).contains(&sb) {
                    let same = self.same_reference_id(sa, sb);
                    cases.push(BoolExpr::and(vec![ca.clone(), cb.clone(), same]));
                }
            }
        }
        BoolExpr::or(cases)
    }

    pub(super) fn fresh_value(&mut self, ty: &ValueType) -> Val {
        match ty {
            ValueType::Bool => Val::Bool(self.store.fresh_bool()),
            ValueType::State { res_idx } => {
                let n = self.verifier.spec.resources.get(*res_idx).map_or(0, |r| r.states.len());
                if n > 0 {
                    Val::Int(self.store.fresh_in_range(n))
                } else {
                    Val::Int(self.store.fresh_int())
                }
            }
            _ => Val::Int(self.store.fresh_int()),
        }
    }

    pub(super) fn lookup(&self, name: &str) -> Option<&Binding> {
        self.bindings.iter().rev().find(|(n, _)| n == name).map(|(_, b)| b)
    }

    pub(super) fn lookup_row(&self, name: &str) -> Option<usize> {
        match self.lookup(name) {
            Some(Binding::Row(r)) => Some(*r),
            _ => None,
        }
    }

    pub(super) fn resource_idx(&self, res_name: &str) -> Option<usize> {
        self.verifier.spec.resources.iter().position(|r| r.name == res_name)
    }

    pub(super) fn call_return_type(&self, callee: &str) -> ValueType {
        self.verifier
            .spec
            .actions
            .iter()
            .find(|a| a.name == callee)
            .and_then(|a| a.return_type.clone())
            .unwrap_or(ValueType::Int)
    }
}
