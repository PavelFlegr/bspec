//! Pre-state invariant rule assumptions, deferred/cut rule confirmation, and commit/loop
//! checkpoint rule checking (`check_pending_rules`, `mark`, `rollback`).

use std::collections::HashMap;

use super::constraints::ConstraintStore;
use super::{
    Binding, CachedDefinition, Cell, CheckMode, Checkpoint, ExecMark, InvariantRule, RuleCheck, SkippedRules,
    SlotKind, SymExec, MAX_ASSUMPTION_DEPTH, MAX_CONFIRMATION_ROWS, MAX_DEEP_ASSUMED_ROWS,
};
use crate::ast::SrcLoc;
use crate::smt::{cancellation, BoolExpr, LinExpr, SatResult};
use crate::verify::{push_unique, Val};

impl SymExec<'_, '_> {
    /// Rows are valid at the start of their transaction window: assume every rule of the type
    /// on the pre-state values. Row-local rules are cheap (they bind no further rows) and
    /// always assumed: a row without them could be blamed for a violation it started with.
    /// Rules that follow references bind the rows they reach, whose rules bind more rows, so
    /// they are only assumed as far as `MAX_ASSUMPTION_DEPTH` allows; a rule check on a row beyond it
    /// assumes the checked rule first (`assume_checked_rule_on_pre`).
    pub(super) fn assume_rules_on_pre(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        let mut follow_references = self.assumption_chain.len() < MAX_ASSUMPTION_DEPTH;
        let reads_references = self.rules.iter().any(|r| r.ridx == ridx && !r.row_local);
        let mut cut = false;
        if !follow_references && reads_references && !self.assumption_chain.contains(&ridx) {
            // Binding rows here can take long: stop when the job's time is up.
            if self.may_assume_deep_row() {
                follow_references = true;
            } else {
                cut = true;
                self.assumptions_cut = true;
            }
        }
        self.assume_rules_on_pre_where(slot, |rule| rule.row_local || follow_references);
        self.slots[slot].pre_fully_assumed = follow_references;
        self.slots[slot].skipped_rules = cut.then_some(SkippedRules::Cut);
    }

    /// After a rebase, for a row only a rule assumption bound, once the rebase has bound
    /// `MAX_REBASE_BOUND_ROWS`: its new pre-state values satisfy the row-local rules now, the
    /// reference-following ones once the flow reads the row or an answer involves it
    /// (`SkippedRules::Deferred`). The flow has no handle on such a row; assuming its rules at
    /// once would bind new rows for every reference, with quadratically many links between
    /// copies.
    pub(super) fn defer_reference_rules(&mut self, slot: usize) {
        let ridx = self.slots[slot].ridx;
        self.assume_rules_on_pre_where(slot, |rule| rule.row_local);
        let reads_references = self.rules.iter().any(|r| r.ridx == ridx && !r.row_local);
        self.slots[slot].pre_fully_assumed = !reads_references;
        self.slots[slot].skipped_rules = reads_references.then_some(SkippedRules::Deferred);
    }

    /// May one more row beyond `MAX_ASSUMPTION_DEPTH` have its reference-following rules
    /// assumed? Counts the row if so.
    fn may_assume_deep_row(&mut self) -> bool {
        if cancellation::should_stop() {
            return false;
        }
        if self.deep_assumed_rows < MAX_DEEP_ASSUMED_ROWS {
            self.deep_assumed_rows += 1;
            true
        } else if self.confirmation_rows_left > 0 {
            self.confirmation_rows_left -= 1;
            true
        } else {
            false
        }
    }

    /// A question was answered `first`; for a SAT answer the model is a finding (a rule
    /// violation, a non-idempotent write) or proves something reachable. It may rely on rows
    /// whose reference-following rules were skipped (`skipped_rules`): values no valid state
    /// has. So while the answer is SAT and depends on such rows, their rules are assumed
    /// (binding the rows those reach; cut rows count against `MAX_CONFIRMATION_ROWS`) and the
    /// question asked again. Returns the answer, and whether it is `Unknown` because the rows
    /// ran out (no finding is reported then: it may be one no valid state allows). Inside a
    /// rule check, deferred rows the check did not bind are only listed (see
    /// `slots_before_check`): the answer is then `Unknown`, to be asked again.
    pub(super) fn confirm_finding(
        &mut self,
        assumptions_len: usize,
        goals: &[BoolExpr],
        shown: &[&Val],
        first: SatResult,
    ) -> (SatResult, bool) {
        self.confirm_answer(assumptions_len, goals, shown, first, true)
    }

    /// `confirm_finding`, also under the rules of cut rows only if `cut_rows_too`.
    pub(super) fn confirm_answer(
        &mut self,
        assumptions_len: usize,
        goals: &[BoolExpr],
        shown: &[&Val],
        first: SatResult,
        cut_rows_too: bool,
    ) -> (SatResult, bool) {
        let mut answer = first;
        self.confirmation_rows_left = MAX_CONFIRMATION_ROWS;
        let mut gave_up = false;
        while matches!(answer, SatResult::Sat(_)) {
            let mut involved = self.rows_with_skipped_rules_involved(assumptions_len, goals, shown);
            involved.retain(|&slot| cut_rows_too || self.slots[slot].skipped_rules != Some(SkippedRules::Cut));
            if involved.is_empty() {
                break;
            }
            let before_check = self.slots_before_check.unwrap_or(0);
            let (outside, inside): (Vec<usize>, Vec<usize>) = involved
                .into_iter()
                .partition(|&slot| slot < before_check && self.slots[slot].skipped_rules == Some(SkippedRules::Deferred));
            if !outside.is_empty() {
                self.deferred_rows_needed = outside;
                answer = SatResult::Unknown;
                break;
            }
            for slot in inside {
                let skipped = self.slots[slot].skipped_rules.expect("involved rows skipped rules");
                // A deferred row's rules were only put off: no cap applies to them.
                if skipped == SkippedRules::Deferred || self.may_assume_deep_row() {
                    self.assume_reference_rules_on_pre(slot);
                    self.confirmed_rows.push((slot, skipped));
                } else {
                    gave_up = true;
                }
            }
            if gave_up {
                answer = SatResult::Unknown;
                break;
            }
            answer = self.store.query_mentioning(&self.assumptions[..assumptions_len], goals, shown);
        }
        self.confirmation_rows_left = 0;
        (answer, gave_up)
    }

    /// The rows with skipped rules (`skipped_rules`) whose values the question
    /// depends on through stored formulas (`reached_without_links`). The rules of any other
    /// row cannot change the answer: either the question does not involve the row at all, or
    /// only as a possible copy of a row it reaches (through links), and that row's own rules
    /// say the same about the same values.
    fn rows_with_skipped_rules_involved(&self, assumptions_len: usize, goals: &[BoolExpr], shown: &[&Val]) -> Vec<usize> {
        if !self.slots.iter().any(|s| s.skipped_rules.is_some()) {
            return Vec::new();
        }
        let question: Vec<&BoolExpr> = self.assumptions[..assumptions_len].iter().chain(goals).collect();
        let reached = self.store.reached_without_links(&question, shown);
        (0..self.slots.len())
            .filter(|&slot| self.slots[slot].skipped_rules.is_some())
            .filter(|&slot| {
                let pre = &self.slots[slot].pre;
                let values: Vec<Val> = pre.cells().into_iter().filter_map(|c| pre.get(c)).collect();
                ConstraintStore::mentions_any(&reached, &values.iter().collect::<Vec<_>>())
            })
            .collect()
    }

    /// Assumes the rules of the slot's type that `which` selects on its pre-state.
    fn assume_rules_on_pre_where(&mut self, slot: usize, which: impl Fn(&InvariantRule) -> bool) {
        let rules = self.rules;
        let ridx = self.slots[slot].ridx;
        self.assumption_chain.push(ridx);
        for rule in rules.iter().filter(|r| r.ridx == ridx && which(r)) {
            let holds = self.rule_holds_on(rule, slot, true);
            self.store.constrain(holds);
        }
        self.assumption_chain.pop();
    }

    /// The flow reads a row bound too deep for its reference-following rules to be assumed
    /// (`a.b.c.d.v`, three references from the parameter `a`): assume them now, as if the row
    /// were a parameter. Otherwise the read could see values no valid state has: a dead branch
    /// or liveness trap would look reachable, and a copied value could look like a violation.
    /// Reads made while assuming rules do not count (each assumption reaches further rows, and
    /// rules that follow their own type's references would never stop).
    pub(super) fn assume_rules_on_rows_read(&mut self, handle: usize) {
        let slots: Vec<usize> = self.handles[handle].options.iter().map(|(slot, _)| *slot).collect();
        for slot in slots {
            let s = &self.slots[slot];
            if s.pre_fully_assumed || s.created {
                continue;
            }
            self.assume_reference_rules_on_pre(slot);
        }
    }

    /// Assumes the reference-following rules on the slot's pre-state, as if it were a
    /// parameter (the row-local ones are already assumed).
    fn assume_reference_rules_on_pre(&mut self, slot: usize) {
        self.slots[slot].pre_fully_assumed = true;
        self.slots[slot].skipped_rules = None;
        let chain = std::mem::take(&mut self.assumption_chain);
        self.assume_rules_on_pre_where(slot, |rule| !rule.row_local);
        self.assumption_chain = chain;
    }

    /// Before checking `rule` on `slot`: the row's pre-state satisfies the rule, even if the
    /// row was bound too deep for its reference-following rules to be assumed. Without this
    /// the check could report a row that broke the rule before the flow ran.
    fn assume_checked_rule_on_pre(&mut self, rule: &InvariantRule, slot: usize) {
        let s = &self.slots[slot];
        if rule.row_local || s.pre_fully_assumed || s.created {
            return;
        }
        let holds = self.rule_holds_on(rule, slot, true);
        self.store.constrain(holds);
    }

    /// `when && alive -> rules(row)` for the rules that only read the row itself.
    pub(super) fn assume_row_local_rules(&mut self, slot: usize, when: &BoolExpr) {
        let holds = self.row_local_rules_hold(slot);
        let alive = self.slots[slot].cur.alive.clone();
        self.store.constrain(BoolExpr::implies(BoolExpr::and(vec![when.clone(), alive]), holds));
    }

    /// The listed rules (of the slot's type) on its current values. Rows they bind are bound
    /// by rule assumptions.
    pub(super) fn rules_hold_now(&mut self, slot: usize, which: &[usize]) -> BoolExpr {
        let rules = self.rules;
        self.assumption_chain.push(self.slots[slot].ridx);
        let holds = which.iter().map(|&r| self.rule_holds_on(&rules[r], slot, false)).collect();
        self.assumption_chain.pop();
        BoolExpr::and(holds)
    }

    pub(super) fn row_local_rules_hold(&mut self, slot: usize) -> BoolExpr {
        let rules = self.rules;
        let ridx = self.slots[slot].ridx;
        let mut holds = Vec::new();
        for rule in rules.iter().filter(|r| r.ridx == ridx && r.row_local) {
            holds.push(self.rule_holds_on(rule, slot, false));
        }
        BoolExpr::and(holds)
    }

    pub(super) fn rule_holds_on(&mut self, rule: &InvariantRule, slot: usize, on_pre_state: bool) -> BoolExpr {
        let view = self.slot_view(slot);
        let saved = (self.reading_pre_state, self.tracking_reads, self.focus.take());
        self.reading_pre_state = on_pre_state;
        self.tracking_reads = false;
        self.bindings.push((rule.var.clone(), Binding::Row(view)));
        let holds = self.eval(&rule.body).into_bool();
        self.bindings.pop();
        (self.reading_pre_state, self.tracking_reads, self.focus) = saved;
        holds
    }

    /* ---- Rule checks ---- */

    /// Checks the rules on every row changed since the last commit point; rules reading other
    /// rows through references are checked on every row of their type and on one row no
    /// handle denotes, when a type they read changed.
    pub(super) fn check_pending_rules(&mut self, checkpoint: Checkpoint, guard: &BoolExpr, loc: SrcLoc) {
        if !self.loop_breaks_found.is_empty() {
            return;
        }
        let pending = self.pending.clone();
        let rules = self.rules;
        let mut step_proofs = HashMap::new();
        let mut unproven: Vec<(usize, Option<usize>)> = Vec::new();
        for (rule_idx, rule) in rules.iter().enumerate() {
            let candidates = if rule.row_local {
                let mut dirty = Vec::new();
                for &(slot, cell) in &pending.dirty_cells {
                    if self.slots[slot].ridx == rule.ridx && rule.reads(rule.ridx, cell) {
                        push_unique(&mut dirty, slot);
                    }
                }
                dirty
            } else if pending.changed_cells.iter().any(|&(t, cell)| rule.reads(t, cell)) {
                // Rows no handle denotes only change through callees and loops (type-wide).
                if !self.locally_checkable(rule_idx) || pending.type_havocs.contains(&rule.ridx) {
                    unproven.push((rule_idx, None));
                }
                self.slots_of_type(rule.ridx)
            } else {
                Vec::new()
            };
            for slot in candidates {
                if !self.proven_by_steps(rule_idx, slot, &mut step_proofs) {
                    unproven.push((rule_idx, Some(slot)));
                }
            }
        }
        // First every check among distinct rows (cheap, and finds most violations), then the
        // exact checks that are still open. One write through a handle that may be any of many
        // rows leaves each of them to be checked, all blamed on that write: once one of them is
        // shown to break the rule there, the others could only report that rule broken at that
        // write again, so they are skipped, above all their exact checks (searching every
        // aliasing).
        let mut violated: Vec<(usize, SrcLoc)> = Vec::new();
        let mut open = Vec::new();
        for &(rule_idx, slot) in &unproven {
            let key = (rule_idx, self.blamed_location(rule_idx, slot, checkpoint, loc));
            if violated.contains(&key) {
                self.note_may_break_rules(slot);
                continue;
            }
            match self.check_rule_on(rule_idx, slot, checkpoint, guard, loc, CheckMode::DistinctRowsFirst) {
                Some(finding_key) => {
                    violated.push(finding_key);
                    self.note_may_break_rules(slot);
                }
                None => open.push((rule_idx, slot)),
            }
        }
        for (rule_idx, slot) in open {
            let key = (rule_idx, self.blamed_location(rule_idx, slot, checkpoint, loc));
            let checks_before = self.rule_checks.len();
            if !violated.contains(&key) {
                self.check_rule_on(rule_idx, slot, checkpoint, guard, loc, CheckMode::Exact);
            }
            let proven = self.rule_checks.len() > checks_before
                && self.rule_checks.last().is_some_and(|check| matches!(check.result, SatResult::Unsat));
            if !proven {
                self.note_may_break_rules(slot);
            }
        }
    }

    /// The row may break a rule from this checkpoint on (a check found or could not exclude
    /// a violation): until the next rebase, its later changes cannot be proven write by write
    /// (`proven_by_steps` assumes rows valid at the last checkpoint). Without this a loop or
    /// callee havoc after a commit that broke one rule could not be seen to break another.
    fn note_may_break_rules(&mut self, slot: Option<usize>) {
        if let Some(slot) = slot {
            self.slots[slot].may_break_rules = true;
        }
    }

    /// Where a violation of the rule on `slot` is reported: the last write to a cell of the row
    /// the rule reads, or (for a row changed through what it references) the flow's last write
    /// before this commit.
    fn blamed_location(&self, rule_idx: usize, slot: Option<usize>, checkpoint: Checkpoint, loc: SrcLoc) -> SrcLoc {
        let own_write = slot.and_then(|s| self.last_relevant_write(&self.rules[rule_idx], s));
        match checkpoint {
            Checkpoint::Commit => own_write.or(self.pending.last_write).unwrap_or(loc),
            Checkpoint::LoopIteration => loc,
        }
    }

    /// One rule check on `slot`, or on a new row distinct from every slot when `None`. Everything
    /// allocated meanwhile is rolled back afterwards. With `DistinctRowsFirst`, an outcome only
    /// the exact question could decide is left open (`None`, nothing recorded); a recorded
    /// violation returns `(rule, blamed location)`.
    fn check_rule_on(
        &mut self,
        rule_idx: usize,
        slot: Option<usize>,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
        mode: CheckMode,
    ) -> Option<(usize, SrcLoc)> {
        loop {
            self.slots_before_check = Some(self.slots.len());
            let outcome = self.check_rule_on_once(rule_idx, slot, checkpoint, guard, loc, mode);
            self.slots_before_check = None;
            let needed = std::mem::take(&mut self.deferred_rows_needed);
            if needed.is_empty() {
                return outcome;
            }
            // The check was abandoned: assume the deferred rules it needs for good, then redo it.
            for slot in needed {
                if self.slots[slot].skipped_rules == Some(SkippedRules::Deferred) {
                    self.assume_reference_rules_on_pre(slot);
                }
            }
        }
    }

    /// `check_rule_on`, abandoned (rolled back, nothing recorded, `None`) when confirming an
    /// answer needs deferred rules of rows bound before the check (`deferred_rows_needed`).
    fn check_rule_on_once(
        &mut self,
        rule_idx: usize,
        slot: Option<usize>,
        checkpoint: Checkpoint,
        guard: &BoolExpr,
        loc: SrcLoc,
        mode: CheckMode,
    ) -> Option<(usize, SrcLoc)> {
        let rule = &self.rules[rule_idx];
        let mark = self.mark();
        let unstepped_before = self.pending.changed_without_step.len();
        let checked = match slot {
            Some(s) => s,
            None => {
                let name = format!("some {}", self.verifier.spec.resources[rule.ridx].name);
                self.new_slot(rule.ridx, &name, SlotKind::Existing)
            }
        };
        self.assume_checked_rule_on_pre(rule, checked);
        let holds = self.rule_holds_on(rule, checked, false);
        let s = &self.slots[checked];
        // A phantom slot (see `introduced_by`) is no row: only a row of its own can break a rule.
        let exists = s.introduced_by.clone().unwrap_or(BoolExpr::True);
        let goal = BoolExpr::and(vec![guard.clone(), exists, s.cur.alive.clone(), BoolExpr::not(holds)]);
        // Most violations need no aliasing: look for one among distinct rows first, a much
        // easier search (a model of the narrowed question is a model of the question).
        let decided = match mode {
            CheckMode::DistinctRowsFirst => {
                // Narrowest first: distinct rows with pinned reference ids, then distinct rows
                // whose references may still point at each other's rows (`t.src == b`).
                let (pinned, distinct) = self.distinct_rows_goals();
                let nothing_to_narrow = pinned.is_empty();
                let mut decided = None;
                for narrowing in [pinned, distinct] {
                    if decided.is_some() || narrowing.is_empty() || !self.deferred_rows_needed.is_empty() {
                        continue;
                    }
                    let mut narrowed = narrowing;
                    narrowed.push(goal.clone());
                    // Only a confirmed violation decides: a narrowed question that is not
                    // satisfiable says nothing about the exact one.
                    if let answer @ SatResult::Sat(_) = self.store.query(&self.assumptions, &narrowed) {
                        if let (confirmed @ SatResult::Sat(_), _) =
                            self.confirm_finding(self.assumptions.len(), &narrowed, &[], answer)
                        {
                            decided = Some((narrowed, confirmed, false));
                        }
                    }
                }
                if nothing_to_narrow && self.deferred_rows_needed.is_empty() {
                    // Nothing to narrow: the question is the exact one.
                    decided = Some(self.exact_rule_check(&goal));
                }
                decided
            }
            CheckMode::Exact => Some(self.exact_rule_check(&goal)),
        };
        let abandoned = !self.deferred_rows_needed.is_empty();
        let Some((goals, result, rules_cut)) = decided.filter(|_| !abandoned) else {
            self.rollback(mark);
            self.pending.changed_without_step.truncate(unstepped_before);
            return None;
        };
        let (result, rules_cut) = match result {
            SatResult::Sat(m) => {
                // The question may not need every cell of the row: ask again, keeping what
                // defines them, so the counterexample shows the values the flow computed.
                let s = &self.slots[checked];
                let shown: Vec<Val> =
                    s.pre.cells().into_iter().flat_map(|c| [s.pre.get(c), s.cur.get(c)]).flatten().collect();
                let shown: Vec<&Val> = shown.iter().collect();
                // The values shown may involve further rows whose rules were cut: confirmed too.
                match self.query_finding(self.assumptions.len(), &goals, &shown) {
                    (SatResult::Unknown, false) => (SatResult::Sat(m), false),
                    confirmed => confirmed,
                }
            }
            other => (other, rules_cut),
        };
        if !self.deferred_rows_needed.is_empty() {
            self.rollback(mark);
            self.pending.changed_without_step.truncate(unstepped_before);
            return None;
        }
        let loc = self.blamed_location(rule_idx, slot, checkpoint, loc);
        let s = &self.slots[checked];
        let violation = matches!(result, SatResult::Sat(_)).then_some((rule_idx, loc));
        self.rule_checks.push(RuleCheck {
            rule: rule_idx,
            checkpoint,
            loc,
            result,
            ridx: s.ridx,
            row_name: s.name.clone(),
            created: s.created,
            rules_cut,
            before: s.pre.clone(),
            after: s.cur.clone(),
        });
        self.rollback(mark);
        self.pending.changed_without_step.truncate(unstepped_before);
        violation
    }

    /// The exact question of a rule check (`goal`: the rule is broken), its answer confirmed
    /// (`confirm_finding`): `(goals, answer, undecided for want of rows)`.
    fn exact_rule_check(&mut self, goal: &BoolExpr) -> (Vec<BoolExpr>, SatResult, bool) {
        let goals = vec![goal.clone()];
        let answer = self.store.query(&self.assumptions, &goals);
        let (answer, rules_cut) = self.confirm_finding(self.assumptions.len(), &goals, &[], answer);
        (goals, answer, rules_cut)
    }

    /// "Every row is a row of its own": each handle that may alias earlier rows chose its own
    /// row, and every reference value is a distinct id far from the rows' labels. Ids are
    /// only ever compared for equality, so distinct ids can as well be these constants; pinned,
    /// the solver need not search orders among them (it decides `x != y` as `x < y or x > y`,
    /// and a few dozen such pairs exhaust its budget).
    ///
    /// Returns `(with pinned ids, without)`; the second is empty when it adds nothing.
    fn distinct_rows_goals(&self) -> (Vec<BoolExpr>, Vec<BoolExpr>) {
        /// Far above the labels (small counts) and below the system actors (negative).
        const DISTINCT_ID_BASE: i64 = 1 << 40;
        let mut goals = self.distinct_rows.clone();
        let mut pinned: Vec<&LinExpr> = Vec::new();
        for (_, id, _) in &self.reference_handles {
            let single_variable = matches!(id.terms[..], [(_, 1)]) && id.constant == 0;
            if single_variable && !pinned.contains(&id) {
                let value = LinExpr::constant(DISTINCT_ID_BASE + pinned.len() as i64);
                goals.push(BoolExpr::eq_lin(id, &value));
                pinned.push(id);
            }
        }
        let unpinned = if pinned.is_empty() { Vec::new() } else { self.distinct_rows.clone() };
        (goals, unpinned)
    }

    /// The location of the most recent write, since the last commit point, to a cell of `slot`
    /// that `rule` reads.
    fn last_relevant_write(&self, rule: &InvariantRule, slot: usize) -> Option<SrcLoc> {
        let ridx = self.slots[slot].ridx;
        let dirty = |cell: Cell| self.pending.dirty_cells.contains(&(slot, cell));
        self.slots[slot]
            .last_writes
            .iter()
            .rev()
            .find(|&&(cell, _)| rule.reads(ridx, cell) && dirty(cell))
            .map(|&(_, loc)| loc)
    }

    pub(super) fn mark(&self) -> ExecMark {
        ExecMark {
            cache_log: self.cache_log.len(),
            slots: self.slots.len(),
            handles: self.handles.len(),
            store: self.store.mark(),
            static_applications: self.static_applications.len(),
            quantifier_values: self.quantifier_values.len(),
            reference_handles: self.reference_handles.len(),
            confirmed_rows: self.confirmed_rows.len(),
        }
    }

    pub(super) fn rollback(&mut self, mark: ExecMark) {
        self.slots.truncate(mark.slots);
        self.handles.truncate(mark.handles);
        self.store.rollback(mark.store);
        self.static_applications.truncate(mark.static_applications);
        self.quantifier_values.truncate(mark.quantifier_values);
        self.reference_handles.truncate(mark.reference_handles);
        self.slot_views.retain(|&s, &mut h| s < mark.slots && h < mark.handles);
        // Their rules were assumed by formulas the store just dropped.
        for (slot, skipped) in self.confirmed_rows.drain(mark.confirmed_rows..) {
            if let Some(s) = self.slots.get_mut(slot) {
                s.pre_fully_assumed = false;
                s.skipped_rules = Some(skipped);
            }
        }
        // Values defined after the mark lost their definitions with the store rollback, even on
        // handles that existed before it: using them again would read unconstrained variables.
        for entry in self.cache_log.drain(mark.cache_log..) {
            match entry {
                CachedDefinition::Read(key) => {
                    self.read_cache.remove(&key);
                }
                CachedDefinition::HandleId(h) => {
                    if let Some(handle) = self.handles.get_mut(h) {
                        handle.id = None;
                    }
                }
                CachedDefinition::SameReferenceId(pair) => {
                    self.same_reference_ids.remove(&pair);
                }
            }
        }
    }
}
