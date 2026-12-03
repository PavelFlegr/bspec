//! Proving commit checks write by write.
//!
//! The direct check at a commit point asks whether a row's final value can break a rule. With
//! handles that may alias each other, that value is an `ite` over every write of every handle
//! that may be the row, and the solver has to search the aliasings (exponential in the number of
//! same-typed handles). Most writes, however, preserve the rules on their own: `x.n = x.n - 5`
//! under `assume x.n >= 5`. So every write records a *step* per row the handle may denote:
//! whether the rule holds on that row just before and just after the write, given that the
//! handle is that row and the statement runs. If every step on a row preserves the rule, the
//! row (valid at the start of the transaction window) is valid at the commit point, whatever
//! the aliasing: a step changes its row only where the handle is that row, and branch merges
//! pick values some path computed. Only when a step cannot be proven is the row checked
//! directly. Each step query fixes the aliasing choice, so unit propagation alone usually
//! refutes it.
//!
//! This applies to rules whose truth on a row depends on that row's cells alone, plus rows of
//! types the flow never changes (`locally_checkable`). Changes not made by a step (a callee
//! changing rows it finds itself, earlier loop iterations) mark the row for a direct check,
//! unless they keep the row-local rules and the steps prove every one of those (see
//! `proven_by_steps`).

use std::collections::HashMap;
use std::rc::Rc;

use super::{Cell, PendingChecks, RowValues, SymExec, WriteTarget};
use crate::ast::Expr;
use crate::smt::BoolExpr;
use crate::verify::Val;

/// One statement's change to one row its handle may denote.
pub(super) struct WriteStep {
    id: u64,
    slot: usize,
    /// The statement runs and its handle is `slot`.
    when: BoolExpr,
    rules: Vec<StepRule>,
}

/// Whether one rule holds on the row before and after a step (`alive -> rule`).
struct StepRule {
    rule: usize,
    before: BoolExpr,
    /// On the values the statement wrote, as expressions of the row's old values (no `ite`);
    /// `None` when they are unknown (a havoc whose effect on this rule is not known).
    after_written: Option<BoolExpr>,
}

/// The rule values before a change, per row, until the change is done (`finish_step`).
pub(super) struct StepStart {
    rows: Vec<RowBeforeStep>,
}

struct RowBeforeStep {
    /// Index into the write's targets.
    target: usize,
    slot: usize,
    chosen: BoolExpr,
    values: RowValues,
    /// `(rule, holds before)`
    before: Vec<(usize, BoolExpr)>,
}

impl PendingChecks {
    pub(super) fn union_steps(&mut self, other: &PendingChecks) {
        let known: std::collections::HashSet<u64> = self.steps.iter().map(|s| s.id).collect();
        for step in &other.steps {
            if !known.contains(&step.id) {
                self.steps.push(Rc::clone(step));
            }
        }
        for &(slot, keeps_row_local) in &other.changed_without_step {
            self.note_change_without_step(slot, keeps_row_local);
        }
        for &t in &other.type_havocs {
            if !self.type_havocs.contains(&t) {
                self.type_havocs.push(t);
            }
        }
    }

    /// A change to `slot` that no step fully describes; `keeps_row_local` when it is known to
    /// preserve the row-local rules taken together (havocs constrain them, see
    /// `havoc_type_cells`; `proven_by_steps` says what that allows).
    pub(super) fn note_change_without_step(&mut self, slot: usize, keeps_row_local: bool) {
        match self.changed_without_step.iter_mut().find(|(s, _)| *s == slot) {
            Some(entry) => entry.1 &= keeps_row_local,
            None => self.changed_without_step.push((slot, keeps_row_local)),
        }
    }
}

impl SymExec<'_, '_> {
    /// Does whether `rule` holds on a row depend only on that row's cells (and on rows of
    /// types this flow never changes, which keep their values within a transaction window)?
    pub(super) fn locally_checkable(&self, rule_idx: usize) -> bool {
        let rule = &self.rules[rule_idx];
        rule.row_local
            || rule.foreign_types.iter().all(|&t| {
                t != rule.ridx && self.may_change_type.as_ref().is_some_and(|may_change| !may_change[t])
            })
    }

    /// Records the rule values on the rows a write may change (`targets`, of type `ridx`)
    /// before a change of `cells`; `None` when no rule needs a step. Created rows are skipped:
    /// they are always checked directly. With `keeps_row_local`, the change is known to
    /// preserve the row-local rules (a havoc constrained to), so only the other rules need a
    /// step.
    pub(super) fn begin_step(
        &mut self,
        ridx: usize,
        targets: &[WriteTarget],
        cells: &[Cell],
        keeps_row_local: bool,
    ) -> Option<StepStart> {
        if !self.check_rules {
            return None;
        }
        let rules: Vec<usize> = (0..self.rules.len())
            .filter(|&r| {
                let rule = &self.rules[r];
                rule.ridx == ridx
                    && cells.iter().any(|&c| rule.reads(ridx, c))
                    && self.locally_checkable(r)
                    && !(keeps_row_local && rule.row_local)
            })
            .collect();
        if rules.is_empty() {
            return None;
        }
        let mut rows = Vec::new();
        for (target, WriteTarget { slot, chosen, .. }) in targets.iter().cloned().enumerate() {
            if self.slots[slot].created {
                continue;
            }
            let values = self.slots[slot].cur.clone();
            let before = rules.iter().map(|&r| (r, self.invariant_on_values(r, slot, &values))).collect();
            rows.push(RowBeforeStep { target, slot, chosen, values, before });
        }
        Some(StepStart { rows })
    }

    /// Ends a step begun by `begin_step`. `written` is the cell a write stored and its value
    /// per target (`None` for havocs).
    pub(super) fn finish_step(&mut self, start: Option<StepStart>, guard: &BoolExpr, written: Option<(Cell, &[Val])>) {
        let Some(StepStart { rows }) = start else { return };
        for row in rows {
            let written_values = written.and_then(|(cell, values)| {
                let mut after = row.values.clone();
                after.set(cell, values.get(row.target)?.clone());
                Some(after)
            });
            let mut rules = Vec::new();
            for (rule, before) in row.before {
                let after_written = written_values.as_ref().map(|v| self.invariant_on_values(rule, row.slot, v));
                rules.push(StepRule { rule, before, after_written });
            }
            self.next_step_id += 1;
            let when = BoolExpr::and(vec![guard.clone(), row.chosen]);
            self.pending.steps.push(Rc::new(WriteStep { id: self.next_step_id, slot: row.slot, when, rules }));
        }
    }

    /// `alive -> rule` on the row, as if it held `values`.
    fn invariant_on_values(&mut self, rule_idx: usize, slot: usize, values: &RowValues) -> BoolExpr {
        let rules = self.rules;
        let actual = std::mem::replace(&mut self.slots[slot].cur, values.clone());
        let holds = self.rule_holds_on(&rules[rule_idx], slot, false);
        self.slots[slot].cur = actual;
        BoolExpr::implies(values.alive.clone(), holds)
    }

    /// Records what an `assume` says about each row a handle it reads may be: the condition
    /// evaluated with the handle's reads taken from that row (as `assign` evaluates values).
    pub(super) fn focus_assumption(&mut self, cond: &Expr, guard: &BoolExpr, handles: &[usize]) {
        for &handle in handles {
            // Not about copies of the handle's rows (`write_targets`): a step on a copy is
            // proven without them, or the copy is checked directly.
            for (slot, chosen) in self.handles[handle].options.clone() {
                let saved = self.focus.replace((handle, slot));
                let holds = self.eval(cond).into_bool();
                self.focus = saved;
                let when = BoolExpr::and(vec![guard.clone(), chosen]);
                self.focused_assumptions.push((slot, BoolExpr::implies(when, holds)));
            }
        }
    }

    /// Is `rule` known to hold on `slot` because every change since the last commit point
    /// preserved it? `proofs` caches step results for the current checkpoint.
    ///
    /// A havoc (a callee's or earlier loop iterations' writes) only keeps the row-local rules
    /// *together*: the callee preserves them from a state where they all hold, and promises
    /// nothing about a row the caller already broke one of them on (`a.balance += 10` above
    /// `a.cap`, then a callee computing `a.cap - a.balance`). So after such a havoc a row-local
    /// rule is proven only if the steps preserve every row-local rule of the row, which keeps
    /// all of them holding up to and across each havoc.
    pub(super) fn proven_by_steps(&mut self, rule_idx: usize, slot: usize, proofs: &mut HashMap<(u64, usize), bool>) -> bool {
        let s = &self.slots[slot];
        // Steps only carry a row valid at the last checkpoint to the next one.
        if !self.locally_checkable(rule_idx) || s.created || s.may_break_rules {
            return false;
        }
        let row_local = self.rules[rule_idx].row_local;
        let mut havocked_together = false;
        for &(s, keeps_row_local) in &self.pending.changed_without_step {
            if s == slot {
                if !(row_local && keeps_row_local) {
                    return false;
                }
                havocked_together = true;
            }
        }
        if !havocked_together {
            return self.steps_preserve(rule_idx, slot, proofs);
        }
        let ridx = self.slots[slot].ridx;
        let row_local_rules: Vec<usize> =
            (0..self.rules.len()).filter(|&r| self.rules[r].ridx == ridx && self.rules[r].row_local).collect();
        row_local_rules.into_iter().all(|r| self.steps_preserve(r, slot, proofs))
    }

    /// Does every step on `slot` since the last commit point preserve `rule` on its own?
    fn steps_preserve(&mut self, rule_idx: usize, slot: usize, proofs: &mut HashMap<(u64, usize), bool>) -> bool {
        let steps: Vec<Rc<WriteStep>> = self.pending.steps.iter().filter(|step| step.slot == slot).cloned().collect();
        for (position, step) in steps.iter().enumerate() {
            let Some(r) = step.rules.iter().find(|r| r.rule == rule_idx) else {
                // The step changed no cell the rule reads.
                continue;
            };
            let proven = match proofs.get(&(step.id, rule_idx)) {
                Some(&proven) => proven,
                None => {
                    let proven = self.step_preserves(r, step, &steps[..position], slot);
                    proofs.insert((step.id, rule_idx), proven);
                    proven
                }
            };
            if !proven {
                return false;
            }
        }
        true
    }

    /// Does `step` keep `rule` on `slot`? `earlier` are the steps on the row before it.
    ///
    /// First a small problem: the written values and what the `assume`s say about this row,
    /// every other value unknown (fewer hypotheses only make a proof stronger). Most writes
    /// are proven so. A write whose guard was established a few writes earlier
    /// (`assume x.n >= 5; x.n = x.n + 5; ...; x.n = x.n - 5`) needs how the row's current
    /// values follow from the ones the `assume` saw: the second try keeps the definitions of
    /// the values a few writes back, and that the rule held before each of the last few steps on
    /// the row where that step ran (true once every earlier step is proven, which `steps_preserve`
    /// requires: they are proven first). When neither suffices, the direct check decides, with
    /// the whole flow in view.
    fn step_preserves(&self, r: &StepRule, step: &WriteStep, earlier: &[Rc<WriteStep>], slot: usize) -> bool {
        /// How many writes back the second try follows the row's values.
        const RECENT_VALUE_DEPTH: usize = 4;
        let Some(after) = &r.after_written else { return false };
        let mut about_row: Vec<BoolExpr> =
            self.focused_assumptions.iter().filter(|(s, _)| *s == slot).map(|(_, a)| a.clone()).collect();
        let broken = [step.when.clone(), r.before.clone(), BoolExpr::not(after.clone())];
        if self.store.refuted_by_conditions(&about_row, &broken) {
            return true;
        }
        // Steps further back than the values are followed could not connect to this one.
        let recent = &earlier[earlier.len().saturating_sub(RECENT_VALUE_DEPTH)..];
        let held_before = recent.iter().flat_map(|e| {
            e.rules.iter().filter(|er| er.rule == r.rule).map(|er| BoolExpr::implies(e.when.clone(), er.before.clone()))
        });
        about_row.extend(held_before);
        self.store.refuted_with_recent_values(&about_row, &broken, RECENT_VALUE_DEPTH)
    }
}
