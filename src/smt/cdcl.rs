//! CDCL(T) search over the Tseitin clauses built by `CnfBuilder`, with linear integer
//! arithmetic (`simplex`) as the theory.
//!
//! The search is textbook conflict-driven clause learning:
//! - unit propagation with two watched literals per clause,
//! - first-UIP conflict analysis over problem clauses, theory lemmas and learned clauses,
//!   learning the resulting clause and backjumping non-chronologically to its assertion level,
//! - VSIDS-style variable activities and Luby restarts.
//!
//! Decisions only ever try to satisfy a still-unsatisfied *problem* clause (literal chosen by
//! activity), so the search stops as soon as the input formula is satisfied and the integer check
//! sees mostly the theory atoms that this partial assignment relies on. This is not airtight:
//! the Tseitin encoding defines each `And` gate in both directions, so a clause such as
//! `(g | !a | !b)` must also be satisfied, and a decision on it can pick the gate `g` and force
//! the atoms of a conjunction (every equality is one) inside a disjunct the model does not take.
//! Such extra atoms can make the integer check give up (e.g. on near-overflow coefficients),
//! which costs completeness (`Unknown`), never soundness.
//!
//! The one exception are *preferred* literals (`Solver::prefer_value`): they are decided first,
//! in order, wherever the clauses still allow them. They are ordinary decisions (conflicts undo
//! them and learn clauses implied by the input alone), so they only steer which model is found.
//!
//! # Three-valued soundness
//!
//! The integer check can give up (`LiaResult::Unknown`). The search then adds an
//! `UnknownBlock` clause forbidding exactly that set of theory literals, so it does not retry
//! the same failing integer problem for every assignment of unrelated booleans. That clause is
//! *not* implied by the input: it may cut off real models. Conflict analysis resolves with it
//! like with any other clause, so learned clauses derived from it are not implied either, and
//! neither are level-0 assignments propagated from them.
//!
//! Instead of tracking that taint per clause, the search keeps one flag,
//! `theory_gave_up`, set before the first `UnknownBlock` clause is added. An exhausted search
//! (conflict at decision level 0) answers `Unsat` only while the flag is clear. Until then every
//! clause in the database is a problem clause, a theory lemma (a proven-infeasible atom set) or
//! the resolvent of such clauses, so a level-0 conflict is a genuine refutation. Per-clause taint
//! would not buy more `Unsat` answers: a blocked atom set came from an assignment satisfying
//! every problem clause, so refuting the formula would require refuting that atom set, which is
//! exactly what the integer check could not do.
//!
//! `Sat` answers never depend on learned clauses at all: a model is only reported after every
//! problem clause is satisfied and `check_lia` returned integers satisfying every assigned atom.
//! Running out of work, a deadline or cancellation always answers `Unknown`.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::cancellation;
use super::simplex::{self, BoundSpec, IncrementalLra, LiaResult, LinConstraint, LraExplained};
use super::{Model, SatResult};

/// The CNF handed over by `CnfBuilder`. Literals are signed SAT variables (`1..=num_sat_vars`).
pub(super) struct Cnf {
    pub num_sat_vars: usize,
    pub num_int_vars: usize,
    pub clauses: Vec<Vec<i32>>,
    /// `theory[v] = Some((constraint when v is true, constraint when v is false))`.
    pub theory: Vec<Option<(LinConstraint, LinConstraint)>>,
    /// SAT variable of each original boolean variable, for building the model.
    pub bool_to_sat: Vec<i32>,
    /// Literals decided first, in this order, wherever the clauses allow (`Solver::prefer_value`).
    pub preferred: Vec<i32>,
}

/// Decides `cnf` within `work_budget` units (one per decision or conflict, one per simplex pivot).
pub(super) fn solve(cnf: Cnf, work_budget: usize) -> SatResult {
    let Cnf { num_sat_vars, num_int_vars, clauses, theory, bool_to_sat, preferred } = cnf;
    let mut search = Search::new(num_sat_vars, num_int_vars, theory, bool_to_sat, work_budget);
    search.preferred = preferred;
    search.run(clauses)
}

type ClauseId = usize;

/// An unsatisfied problem clause with its best decision candidate `lit` (see
/// `Search::pick_decision`). Ordered best first: highest `(activity, occurrences)` of the
/// candidate, then the first clause, packed into one integer `key` (smallest first):
/// complemented activity bits (activities are never negative, so their bits order like the
/// values), complemented occurrences, slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OpenClause {
    key: u128,
    lit: i32,
}

impl OpenClause {
    fn new(activity: f64, occurrences: u32, slot: usize, lit: i32) -> Self {
        debug_assert!(activity >= 0.0 && slot <= u32::MAX as usize);
        let rank = (u128::from(!activity.to_bits()) << 32) | u128::from(!occurrences);
        OpenClause { key: (rank << 32) | slot as u128, lit }
    }

    fn slot(&self) -> usize {
        (self.key & u128::from(u32::MAX)) as usize
    }

    /// A better candidate of the same clause: higher `(activity, occurrences)`, then the
    /// higher variable.
    fn beats(&self, other: &OpenClause) -> bool {
        let (rank, other_rank) = (self.key >> 32, other.key >> 32);
        rank < other_rank || (rank == other_rank && var_of(self.lit) > var_of(other.lit))
    }

    /// The same entry (not only the same rank).
    fn same_as(&self, other: &OpenClause) -> bool {
        self == other
    }
}

impl Ord for OpenClause {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl PartialOrd for OpenClause {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Where a clause came from, which decides what may be concluded from it (see module docs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ClauseKind {
    /// Input clause from the Tseitin encoding; decisions aim to satisfy these.
    Problem,
    /// Proven by the theory: its negated literals are infeasible together.
    TheoryLemma,
    /// Resolvent from conflict analysis.
    Learned,
    /// Forbids an atom set whose integer check gave up; *not* implied by the input.
    UnknownBlock,
}

struct Clause {
    /// For clauses of two or more literals, `lits[0]` and `lits[1]` are the watched literals.
    lits: Vec<i32>,
    kind: ClauseKind,
    /// For learned clauses: the number of distinct decision levels among the literals when
    /// learned ("glue"); low values mark clauses worth keeping.
    glue: usize,
}

/// Entry of a watch list: the clause, plus one of its other literals that, when true, shows the
/// clause satisfied without touching the clause itself (most visits stop there).
#[derive(Clone, Copy)]
struct Watcher {
    clause: ClauseId,
    blocker: i32,
}

/// Watched-clause visits in unit propagation that cost one unit of work. A conflict can take
/// far more propagation than a DPLL node did, so without this the work budget would stop
/// bounding the time of hard boolean problems.
const VISITS_PER_WORK_UNIT: usize = 1024;
/// Restart interval unit: the i-th restart happens after `luby(i) * RESTART_UNIT` conflicts.
const RESTART_UNIT: usize = 64;
/// VSIDS decay: activities of variables not involved in recent conflicts fade by this factor.
const ACTIVITY_DECAY: f64 = 0.95;
/// Once the conflict-learned clauses outnumber this (growing by a tenth each time), the less
/// useful half is dropped at the next restart, keeping propagation fast on long searches.
const INITIAL_LEARNED_LIMIT: usize = 2_000;
/// Learned clauses with at most this glue are never dropped (they connect few decisions).
const KEEP_GLUE: usize = 2;

/// Value of `lit` under per-variable `values` (+1 true, -1 false, 0 unassigned).
fn value_in(values: &[i8], lit: i32) -> Option<bool> {
    match values[var_of(lit)] {
        0 => None,
        v => Some((v > 0) == (lit > 0)),
    }
}

fn var_of(lit: i32) -> usize {
    lit.unsigned_abs() as usize
}

/// Index of `lit` in per-literal tables (`watches`).
fn lit_index(lit: i32) -> usize {
    2 * var_of(lit) + usize::from(lit < 0)
}

/// Outcome of the final integer check of a complete (problem-satisfying) assignment.
enum FinalCheck {
    Sat(Model),
    Conflict(ClauseId),
    GiveUp,
}

struct Search {
    num_int_vars: usize,
    theory: Vec<Option<(LinConstraint, LinConstraint)>>,
    bool_to_sat: Vec<i32>,

    clauses: Vec<Clause>,
    /// Problem clauses with two or more literals: the clauses decisions try to satisfy.
    problem_clauses: Vec<ClauseId>,
    /// The unsatisfied problem clauses (by slot, an index into `problem_clauses`), best decision
    /// candidate first (see `pick_decision`). Until the next backtrack the trail only grows, so
    /// only clauses with a literal assigned since `open_order_trail` can change.
    /// A heap with stale entries left in: only an entry equal to its slot's `open_entry` counts.
    open_order: BinaryHeap<Reverse<OpenClause>>,
    /// Per slot, its entry in `open_order` (`None`: satisfied).
    open_entry: Vec<Option<OpenClause>>,
    /// The trail length `open_order` reflects.
    open_order_trail: usize,
    /// Set when activities are rescaled: `open_order` is rebuilt from scratch.
    open_slots_stale: bool,
    /// Literals `open_order` saw true that a backtrack unassigned since.
    open_unassigned: Vec<i32>,
    /// Variables bumped since `open_order` was updated (`open_bumped_mark` dedupes).
    open_bumped: Vec<usize>,
    open_bumped_mark: Vec<bool>,
    /// Per literal index: the slots of the problem clauses containing it.
    problem_slots_of: Vec<Vec<usize>>,
    /// Per literal index: how many problem clauses contain it (a decision tie-break).
    problem_occurrences: Vec<u32>,
    /// `watches[lit_index(l)]`: clauses watching literal `l` (visited when `l` becomes false).
    watches: Vec<Vec<Watcher>>,
    learned_count: usize,
    learned_limit: usize,

    /// Per variable: +1 true, -1 false, 0 unassigned.
    values: Vec<i8>,
    level: Vec<usize>,
    /// Clause that implied the variable's value; `None` for decisions and level-0 facts.
    reason: Vec<Option<ClauseId>>,
    trail: Vec<i32>,
    /// `trail_starts[d]`: trail length when decision level `d + 1` began.
    trail_starts: Vec<usize>,
    /// Next trail position whose consequences unit propagation has not yet visited.
    propagated: usize,

    /// Assigned theory literals, in trail order.
    active_theory: Vec<i32>,
    /// Prefix of `active_theory` the LRA relaxation already accepted.
    lra_checked: usize,
    /// The LRA relaxation over every theory atom of the query, whose asserted bounds mirror a
    /// prefix of `active_theory`. `None` (from-scratch checks instead) if building it or a
    /// later pivot overflowed.
    lra: Option<IncrementalLra>,
    /// Per theory variable: how to assert it when true and when false.
    lra_bounds: Vec<Option<(BoundSpec, BoundSpec)>>,
    /// `lra_marks[i]`: tableau checkpoint before `active_theory[i]` was asserted, for the
    /// asserted prefix.
    lra_marks: Vec<usize>,

    activity: Vec<f64>,
    activity_increment: f64,
    /// Scratch marks for conflict analysis.
    seen: Vec<bool>,

    conflicts_until_restart: usize,
    restarts: usize,
    work_left: usize,
    /// Watcher visits not yet charged to `work_left`.
    uncharged_visits: usize,
    /// Main-loop iterations, for polling cancellation at a steady rate.
    iterations: usize,
    /// An `UnknownBlock` clause was added: an exhausted search no longer proves `Unsat`.
    theory_gave_up: bool,
    /// Literals to decide before any other (see `Cnf::preferred`).
    preferred: Vec<i32>,
}

impl Search {
    fn new(
        num_sat_vars: usize,
        num_int_vars: usize,
        theory: Vec<Option<(LinConstraint, LinConstraint)>>,
        bool_to_sat: Vec<i32>,
        work_budget: usize,
    ) -> Self {
        let n = num_sat_vars + 1; // variable 0 is unused
        let pool: Vec<&LinConstraint> = theory.iter().flatten().flat_map(|(when_true, when_false)| [when_true, when_false]).collect();
        let (lra, lra_bounds) = match IncrementalLra::new(num_int_vars, &pool) {
            Ok((lra, specs)) => {
                let mut specs = specs.into_iter();
                let bounds = theory.iter().map(|atom| atom.as_ref().map(|_| (specs.next().unwrap(), specs.next().unwrap()))).collect();
                (Some(lra), bounds)
            }
            Err(_) => (None, Vec::new()),
        };
        Self {
            num_int_vars,
            theory,
            bool_to_sat,
            clauses: Vec::new(),
            problem_clauses: Vec::new(),
            open_order: BinaryHeap::new(),
            open_entry: Vec::new(),
            open_order_trail: 0,
            open_slots_stale: true,
            open_unassigned: Vec::new(),
            open_bumped: Vec::new(),
            open_bumped_mark: vec![false; n],
            problem_slots_of: Vec::new(),
            problem_occurrences: vec![0; 2 * n],
            watches: vec![Vec::new(); 2 * n],
            learned_count: 0,
            learned_limit: INITIAL_LEARNED_LIMIT,
            values: vec![0; n],
            level: vec![0; n],
            reason: vec![None; n],
            trail: Vec::with_capacity(n),
            trail_starts: Vec::new(),
            propagated: 0,
            active_theory: Vec::new(),
            lra_checked: 0,
            lra,
            lra_bounds,
            lra_marks: Vec::new(),
            activity: vec![0.0; n],
            activity_increment: 1.0,
            seen: vec![false; n],
            conflicts_until_restart: luby(1) * RESTART_UNIT,
            restarts: 0,
            work_left: work_budget,
            uncharged_visits: 0,
            iterations: 0,
            theory_gave_up: false,
            preferred: Vec::new(),
        }
    }

    /* ---- main loop ---- */

    fn run(&mut self, problem: Vec<Vec<i32>>) -> SatResult {
        let mut units = Vec::new();
        for lits in problem {
            let Some(lits) = normalize_clause(lits) else { continue }; // tautology
            match lits.len() {
                0 => return SatResult::Unsat,
                1 => units.push(lits[0]),
                _ => {
                    for &lit in &lits {
                        self.problem_occurrences[lit_index(lit)] += 1;
                    }
                    let id = self.attach_clause(lits, ClauseKind::Problem);
                    self.problem_clauses.push(id);
                }
            }
        }
        for unit in units {
            if !self.assign(unit, None) {
                return SatResult::Unsat; // only problem clauses so far: a real refutation
            }
        }

        loop {
            if !self.spend_work() {
                return SatResult::Unknown;
            }
            if let Some(conflict) = self.propagate_with_theory() {
                if !self.learn_from_conflict(conflict) {
                    return self.exhausted();
                }
                continue;
            }
            if self.conflicts_until_restart == 0 {
                self.restart();
                continue;
            }
            if let Some(lit) = self.pick_decision() {
                self.trail_starts.push(self.trail.len());
                self.assign(lit, None);
                continue;
            }
            match self.final_check() {
                FinalCheck::Sat(model) => return SatResult::Sat(model),
                FinalCheck::GiveUp => return SatResult::Unknown,
                FinalCheck::Conflict(conflict) => {
                    if !self.learn_from_conflict(conflict) {
                        return self.exhausted();
                    }
                }
            }
        }
    }

    /// Answer once conflicts reach decision level 0 (see "Three-valued soundness").
    fn exhausted(&self) -> SatResult {
        if self.theory_gave_up {
            SatResult::Unknown
        } else {
            SatResult::Unsat
        }
    }

    /// Consumes one unit of search work; false once the budget is exhausted or the job was
    /// cancelled (see `cancellation`).
    fn spend_work(&mut self) -> bool {
        self.iterations += 1;
        if self.work_left == 0 || cancellation::should_stop_at(self.iterations) {
            self.work_left = 0;
            return false;
        }
        self.work_left -= 1;
        true
    }

    /* ---- assignment and propagation ---- */

    fn decision_level(&self) -> usize {
        self.trail_starts.len()
    }

    fn value(&self, lit: i32) -> Option<bool> {
        value_in(&self.values, lit)
    }

    /// Makes `lit` true at the current level; false if it is already false.
    fn assign(&mut self, lit: i32, reason: Option<ClauseId>) -> bool {
        match self.value(lit) {
            Some(value) => value,
            None => {
                let var = var_of(lit);
                self.values[var] = if lit > 0 { 1 } else { -1 };
                self.level[var] = self.decision_level();
                self.reason[var] = reason;
                self.trail.push(lit);
                if self.theory[var].is_some() {
                    self.active_theory.push(lit);
                }
                true
            }
        }
    }

    /// Undoes every assignment above decision level `target`.
    fn backtrack_to(&mut self, target: usize) {
        if self.decision_level() <= target {
            return;
        }
        let keep = self.trail_starts[target];
        // Clauses re-filed for an assignment now undone must be re-filed again.
        if !self.open_slots_stale {
            let reflected = self.open_order_trail.min(self.trail.len());
            self.open_unassigned.extend_from_slice(&self.trail[keep.min(reflected)..reflected]);
        }
        self.open_order_trail = self.open_order_trail.min(keep);
        for i in (keep..self.trail.len()).rev() {
            let var = var_of(self.trail[i]);
            self.values[var] = 0;
            self.reason[var] = None;
            if self.theory[var].is_some() {
                let popped = self.active_theory.pop();
                debug_assert_eq!(popped.map(var_of), Some(var));
            }
        }
        self.trail.truncate(keep);
        self.trail_starts.truncate(target);
        self.propagated = keep;
        self.lra_checked = self.lra_checked.min(self.active_theory.len());
        if let Some(&checkpoint) = self.lra_marks.get(self.active_theory.len()) {
            self.lra_marks.truncate(self.active_theory.len());
            if let Some(lra) = &mut self.lra {
                lra.backtrack(checkpoint);
            }
        }
    }

    /// Unit propagation to a fixpoint, then (if it added theory atoms) the LRA relaxation as a
    /// cheap theory check. Returns a clause that is false under the current assignment, if any.
    fn propagate_with_theory(&mut self) -> Option<ClauseId> {
        if let Some(conflict) = self.propagate() {
            return Some(conflict);
        }
        if self.active_theory.len() == self.lra_checked {
            return None;
        }
        // A theory check can cost far more than polling, and pivots are polled only every
        // `POLL_INTERVAL` steps, so poll before every theory check as well.
        if cancellation::should_stop() {
            self.work_left = 0;
            return None; // the main loop answers Unknown
        }
        let outcome = if self.lra.as_ref().is_some_and(|lra| !lra.broken()) {
            self.check_lra_incrementally()
        } else {
            // The incremental tableau overflowed: rebuild from scratch for every check.
            self.lra = None;
            let constraints = self.active_constraints(&self.active_theory);
            simplex::explain_lra_within(self.num_int_vars, &constraints, &mut self.work_left)
        };
        match outcome {
            LraExplained::Infeasible(explanation) => {
                // The explanation is irredundant already (see `IncrementalLra::check`).
                let lemma: Vec<i32> = explanation.iter().map(|&i| -self.active_theory[i]).collect();
                debug_assert!(!self.lra_feasible_from_scratch(&lemma), "unsound LRA explanation {lemma:?}");
                Some(self.add_theory_clause(lemma, ClauseKind::TheoryLemma))
            }
            // Feasible, or the relaxation gave up: either way nothing to prune here.
            LraExplained::Feasible | LraExplained::Unknown => {
                self.lra_checked = self.active_theory.len();
                None
            }
        }
    }

    /// Asserts the not yet asserted theory literals into the incremental tableau and checks
    /// it. Explanations are indices into `active_theory`.
    fn check_lra_incrementally(&mut self) -> LraExplained {
        let lra = self.lra.as_mut().expect("caller checked");
        while self.lra_marks.len() < self.active_theory.len() {
            let index = self.lra_marks.len();
            let lit = self.active_theory[index];
            let (when_true, when_false) = self.lra_bounds[var_of(lit)].expect("theory literal");
            self.lra_marks.push(lra.checkpoint());
            if let Some(contradiction) = lra.assert(if lit > 0 { when_true } else { when_false }, index) {
                return LraExplained::Infeasible(contradiction);
            }
        }
        lra.check(&mut self.work_left)
    }

    /// Debug check of a theory lemma: whether a from-scratch LRA check finds its negated
    /// literals feasible together (it may also overflow and answer Unknown, which proves
    /// nothing either way).
    fn lra_feasible_from_scratch(&self, lemma: &[i32]) -> bool {
        let negated: Vec<i32> = lemma.iter().map(|&l| -l).collect();
        simplex::check_lra(self.num_int_vars, &self.active_constraints(&negated)) == simplex::LraResult::Feasible
    }

    /// Two-watched-literal unit propagation; returns a falsified clause on conflict.
    fn propagate(&mut self) -> Option<ClauseId> {
        while self.propagated < self.trail.len() {
            let false_lit = -self.trail[self.propagated];
            self.propagated += 1;
            let mut watchers = std::mem::take(&mut self.watches[lit_index(false_lit)]);
            let mut kept = 0;
            let mut conflict = None;
            let mut i = 0;
            while i < watchers.len() {
                let watcher = watchers[i];
                i += 1;
                if self.value(watcher.blocker) == Some(true) {
                    watchers[kept] = watcher;
                    kept += 1;
                    continue;
                }
                let id = watcher.clause;
                let lits = &mut self.clauses[id].lits;
                // Keep the falsified watch in `lits[1]`.
                if lits[0] == false_lit {
                    lits.swap(0, 1);
                }
                let other_watch = lits[0];
                let other_value = value_in(&self.values, other_watch);
                if other_value == Some(true) {
                    watchers[kept] = Watcher { clause: id, blocker: other_watch };
                    kept += 1;
                    continue;
                }
                if let Some(k) = (2..lits.len()).find(|&k| value_in(&self.values, lits[k]) != Some(false)) {
                    // Watch a non-false literal instead; this clause leaves `false_lit`'s list.
                    lits.swap(1, k);
                    let new_watch = lits[1];
                    self.watches[lit_index(new_watch)].push(Watcher { clause: id, blocker: other_watch });
                    continue;
                }
                watchers[kept] = Watcher { clause: id, blocker: other_watch };
                kept += 1;
                if other_value == Some(false) {
                    conflict = Some(id);
                    while i < watchers.len() {
                        watchers[kept] = watchers[i];
                        kept += 1;
                        i += 1;
                    }
                } else {
                    self.assign(other_watch, Some(id));
                }
            }
            self.charge_visits(i);
            watchers.truncate(kept);
            let slot = &mut self.watches[lit_index(false_lit)];
            debug_assert!(slot.is_empty());
            *slot = watchers;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    fn charge_visits(&mut self, visits: usize) {
        self.uncharged_visits += visits;
        let units = self.uncharged_visits / VISITS_PER_WORK_UNIT;
        self.uncharged_visits %= VISITS_PER_WORK_UNIT;
        self.work_left = self.work_left.saturating_sub(units);
    }

    /* ---- clauses ---- */

    /// Adds a clause and watches its first two literals.
    fn attach_clause(&mut self, lits: Vec<i32>, kind: ClauseKind) -> ClauseId {
        let id = self.clauses.len();
        self.watch_first_two(&lits, id);
        let mut glue = 0;
        if kind == ClauseKind::Learned {
            self.learned_count += 1;
            glue = self.glue_of(&lits);
        }
        self.clauses.push(Clause { lits, kind, glue });
        id
    }

    fn watch_first_two(&mut self, lits: &[i32], id: ClauseId) {
        if lits.len() >= 2 {
            self.watches[lit_index(lits[0])].push(Watcher { clause: id, blocker: lits[1] });
            self.watches[lit_index(lits[1])].push(Watcher { clause: id, blocker: lits[0] });
        }
    }

    /// Number of distinct decision levels among `lits`.
    fn glue_of(&self, lits: &[i32]) -> usize {
        let mut levels: Vec<usize> = lits.iter().map(|&l| self.level[var_of(l)]).collect();
        levels.sort_unstable();
        levels.dedup();
        levels.len()
    }

    /// Adds a clause from the theory, all of whose literals are false right now. Ordering them by
    /// decreasing level makes the watches valid for any later backjump: the two watched
    /// literals are the last ones to become unassigned.
    fn add_theory_clause(&mut self, mut lits: Vec<i32>, kind: ClauseKind) -> ClauseId {
        debug_assert!(lits.iter().all(|&l| self.value(l) == Some(false)));
        lits.sort_by_key(|&l| std::cmp::Reverse(self.level[var_of(l)]));
        self.attach_clause(lits, kind)
    }

    /* ---- conflicts ---- */

    /// Learns from a falsified clause and backjumps so the search can continue; false when the
    /// conflict holds at level 0 (the search is exhausted).
    fn learn_from_conflict(&mut self, conflict: ClauseId) -> bool {
        self.conflicts_until_restart = self.conflicts_until_restart.saturating_sub(1);
        let lits = &self.clauses[conflict].lits;
        let conflict_level = lits.iter().map(|&l| self.level[var_of(l)]).max().unwrap_or(0);
        if conflict_level == 0 {
            return false;
        }
        // A theory clause may only involve older levels: analysis needs the conflict to sit
        // at the current level.
        self.backtrack_to(conflict_level);

        // A clause with a single literal at the conflict level, watched together with the
        // deepest of the others (theory clauses are sorted that way), already asserts that
        // literal at a lower level: no need to learn a copy of it.
        let lits = &self.clauses[conflict].lits;
        let level_of = |i: usize| lits.get(i).map_or(0, |&l| self.level[var_of(l)]);
        let asserting_as_is = level_of(0) == conflict_level
            && (1..lits.len()).all(|i| level_of(i) < conflict_level && level_of(i) <= level_of(1));
        if asserting_as_is {
            let asserting = lits[0];
            let jump = level_of(1);
            self.backtrack_to(jump);
            self.assign(asserting, Some(conflict));
            self.decay_activities();
            return true;
        }

        let (learned, jump) = self.analyze(conflict);
        self.backtrack_to(jump);
        let asserting = learned[0];
        let reason = (learned.len() > 1).then(|| self.attach_clause(learned, ClauseKind::Learned));
        self.assign(asserting, reason);
        self.decay_activities();
        true
    }

    /// First-UIP conflict analysis: resolves the conflict clause with the reasons of
    /// current-level literals (newest first) until exactly one current-level literal remains.
    /// Returns the learned clause, with that literal first and a literal of the backjump level
    /// second, and the backjump level. Level-0 literals are dropped: they are facts.
    fn analyze(&mut self, conflict: ClauseId) -> (Vec<i32>, usize) {
        let current = self.decision_level();
        let mut learned = vec![0]; // slot for the asserting literal
        let mut pending_at_current = 0usize;
        let mut clause = conflict;
        let mut resolved_var = 0usize; // variable whose reason `clause` is (0: none yet)
        let mut trail_pos = self.trail.len();
        loop {
            for k in 0..self.clauses[clause].lits.len() {
                let lit = self.clauses[clause].lits[k];
                let var = var_of(lit);
                if var == resolved_var || self.seen[var] || self.level[var] == 0 {
                    continue;
                }
                self.seen[var] = true;
                self.bump_activity(var);
                if self.level[var] == current {
                    pending_at_current += 1;
                } else {
                    learned.push(lit);
                }
            }
            // Next marked literal on the trail.
            let implied = loop {
                trail_pos -= 1;
                let lit = self.trail[trail_pos];
                if self.seen[var_of(lit)] {
                    break lit;
                }
            };
            resolved_var = var_of(implied);
            self.seen[resolved_var] = false;
            pending_at_current -= 1;
            if pending_at_current == 0 {
                learned[0] = -implied;
                break;
            }
            clause = self.reason[resolved_var].expect("current-level literals other than the decision have reasons");
        }
        for &lit in &learned[1..] {
            self.seen[var_of(lit)] = false;
        }

        let mut jump = 0;
        if learned.len() > 1 {
            let deepest = (1..learned.len()).max_by_key(|&i| self.level[var_of(learned[i])]).unwrap();
            learned.swap(1, deepest);
            jump = self.level[var_of(learned[1])];
        }
        (learned, jump)
    }

    fn bump_activity(&mut self, var: usize) {
        // Decision candidates are ordered by activity.
        if !self.open_bumped_mark[var] {
            self.open_bumped_mark[var] = true;
            self.open_bumped.push(var);
        }
        self.activity[var] += self.activity_increment;
        if self.activity[var] > 1e100 {
            self.open_slots_stale = true;
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.activity_increment *= 1e-100;
        }
    }

    fn decay_activities(&mut self) {
        self.activity_increment /= ACTIVITY_DECAY;
        if self.activity_increment > 1e100 {
            self.open_slots_stale = true;
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.activity_increment *= 1e-100;
        }
    }

    /* ---- restarts and clause database ---- */

    fn restart(&mut self) {
        self.backtrack_to(0);
        self.restarts += 1;
        self.conflicts_until_restart = luby(self.restarts + 1) * RESTART_UNIT;
        if self.learned_count > self.learned_limit {
            self.reduce_learned_clauses();
            self.learned_limit += self.learned_limit / 10;
        }
    }

    /// Drops the worse half of the conflict-learned clauses: highest glue first, then longest.
    /// Clauses with glue up to `KEEP_GLUE` always stay.
    /// Only called at level 0, where no reason is ever consulted again, so any clause may go.
    /// Problem clauses, theory lemmas and `UnknownBlock` clauses are always kept: the first are
    /// the input, the others are expensive to rediscover.
    fn reduce_learned_clauses(&mut self) {
        debug_assert_eq!(self.decision_level(), 0);
        let mut learned: Vec<(usize, usize, ClauseId)> = (0..self.clauses.len())
            .filter(|&id| self.clauses[id].kind == ClauseKind::Learned)
            .map(|id| (self.clauses[id].glue, self.clauses[id].lits.len(), id))
            .collect();
        learned.sort_unstable();
        let mut dropped = vec![false; self.clauses.len()];
        for &(glue, _, id) in &learned[learned.len() / 2..] {
            dropped[id] = glue > KEEP_GLUE;
        }

        let old = std::mem::take(&mut self.clauses);
        let mut new_id = vec![usize::MAX; old.len()];
        for (id, clause) in old.into_iter().enumerate() {
            if dropped[id] {
                continue;
            }
            new_id[id] = self.clauses.len();
            self.clauses.push(clause);
        }
        self.learned_count = self.clauses.iter().filter(|c| c.kind == ClauseKind::Learned).count();
        for id in &mut self.problem_clauses {
            *id = new_id[*id];
        }
        for reason in &mut self.reason {
            *reason = None; // only level-0 facts remain assigned
        }

        // Re-watch every clause on two literals that are not false at level 0 where possible.
        // After full propagation a clause with fewer than two such literals is satisfied by a
        // level-0 fact, which is never undone, so watching it on that literal stays valid.
        for list in &mut self.watches {
            list.clear();
        }
        for id in 0..self.clauses.len() {
            let mut lits = std::mem::take(&mut self.clauses[id].lits);
            lits.sort_by_key(|&l| match self.value(l) {
                Some(true) => 0,
                None => 1,
                Some(false) => 2,
            });
            self.watch_first_two(&lits, id);
            self.clauses[id].lits = lits;
        }
    }

    /* ---- decisions ---- */

    /// Picks a literal satisfying some unsatisfied problem clause: among all their unassigned
    /// literals, the most active variable; on ties (at the start of a search all activities are
    /// zero) the literal occurring in the most problem clauses, then one of the first open
    /// clause, the highest variable there.
    ///
    /// Both tie-breaks make one decision settle as much as possible. A guard `!exists_r` shared
    /// by the clauses `!exists_r | atom_i` of 300 rules satisfies them all at once instead of
    /// deciding the atoms one by one. Tseitin numbers a gate after its inputs, so the highest
    /// variable of a definition clause is its gate, whose propagation settles the subformula:
    /// a chain of 1000 implications takes 5 decisions instead of 3000.
    /// `None` once every problem clause is satisfied.
    fn pick_decision(&mut self) -> Option<i32> {
        if let Some(&lit) = self.preferred.iter().find(|&&lit| self.value(lit).is_none()) {
            return Some(lit);
        }
        // Many clauses to re-file: rebuilding is cheaper (and gives the same order).
        let changes = self.open_unassigned.len() + self.open_bumped.len() + self.trail.len() - self.open_order_trail;
        if changes > self.problem_clauses.len() / 4 {
            self.open_slots_stale = true;
        }
        if self.open_slots_stale {
            self.rebuild_open_order();
        } else {
            self.file_open_changes();
        }
        while let Some(Reverse(top)) = self.open_order.peek() {
            if self.open_entry[top.slot()].is_some_and(|entry| entry.same_as(top)) {
                return Some(top.lit);
            }
            self.open_order.pop();
        }
        None
    }

    /// Makes `entry` the slot's entry in `open_order`.
    fn set_open_entry(&mut self, slot: usize, entry: Option<OpenClause>) {
        if let Some(open) = entry {
            if self.open_entry[slot].is_some_and(|old| old.same_as(&open)) {
                return;
            }
            self.open_order.push(Reverse(open));
        }
        self.open_entry[slot] = entry;
        // Stale entries are dropped when the heap is far larger than the live ones.
        if self.open_order.len() > 2 * self.open_entry.len() + 64 {
            self.open_order = self.open_entry.iter().flatten().map(|&open| Reverse(open)).collect();
        }
    }

    /// Brings `open_order` up to date: every entry becomes what `open_clause` gives for the
    /// current assignment and activities. Each kind of change only touches the entries it can
    /// change, judged against the current state (so the order of the steps does not matter):
    /// - `lit` unassigned: a clause containing `lit` may be open again (computed afresh); one
    ///   containing `-lit` gains a candidate;
    /// - `var` bumped: its literals rank higher as candidates (or as the best one);
    /// - `lit` assigned (`file_assignment`).
    fn file_open_changes(&mut self) {
        let unassigned = std::mem::take(&mut self.open_unassigned);
        for &lit in &unassigned {
            for i in 0..self.problem_slots_of[lit_index(lit)].len() {
                let slot = self.problem_slots_of[lit_index(lit)][i];
                self.refresh_open_clause(slot);
            }
            for i in 0..self.problem_slots_of[lit_index(-lit)].len() {
                let slot = self.problem_slots_of[lit_index(-lit)][i];
                self.offer_candidate(slot, -lit);
            }
        }
        self.open_unassigned = unassigned;
        self.open_unassigned.clear();
        let bumped = std::mem::take(&mut self.open_bumped);
        for &var in &bumped {
            self.open_bumped_mark[var] = false;
            for lit in [var as i32, -(var as i32)] {
                for i in 0..self.problem_slots_of[lit_index(lit)].len() {
                    let slot = self.problem_slots_of[lit_index(lit)][i];
                    match self.open_entry[slot] {
                        Some(best) if best.lit == lit => {
                            let rekeyed = self.candidate(slot, lit);
                            self.set_open_entry(slot, Some(rekeyed));
                        }
                        _ => self.offer_candidate(slot, lit),
                    }
                }
            }
        }
        self.open_bumped = bumped;
        self.open_bumped.clear();
        while self.open_order_trail < self.trail.len() {
            let lit = self.trail[self.open_order_trail];
            self.open_order_trail += 1;
            self.file_assignment(lit);
        }
    }

    /// `lit` of an open clause, unassigned now, may beat the clause's best candidate.
    fn offer_candidate(&mut self, slot: usize, lit: i32) {
        let Some(best) = self.open_entry[slot] else { return };
        if self.value(lit).is_none() {
            let candidate = self.candidate(slot, lit);
            if candidate.beats(&best) {
                self.set_open_entry(slot, Some(candidate));
            }
        }
    }

    fn candidate(&self, slot: usize, lit: i32) -> OpenClause {
        OpenClause::new(self.activity[var_of(lit)], self.problem_occurrences[lit_index(lit)], slot, lit)
    }

    /// Updates `open_order` for `lit` having become true, every entry being exact for the
    /// assignment before (or already for the current one): clauses containing `lit` are
    /// satisfied; a clause containing `-lit` only changes if `-lit` was its best candidate (the
    /// best of the others stays the best).
    fn file_assignment(&mut self, lit: i32) {
        for i in 0..self.problem_slots_of[lit_index(lit)].len() {
            let slot = self.problem_slots_of[lit_index(lit)][i];
            self.open_entry[slot] = None;
        }
        for i in 0..self.problem_slots_of[lit_index(-lit)].len() {
            let slot = self.problem_slots_of[lit_index(-lit)][i];
            if self.open_entry[slot].is_some_and(|open| open.lit == -lit) {
                self.refresh_open_clause(slot);
            }
        }
    }

    /// `open_order` from scratch, for the current assignment and activities.
    fn rebuild_open_order(&mut self) {
        if self.problem_slots_of.is_empty() {
            self.problem_slots_of = vec![Vec::new(); self.problem_occurrences.len()];
            for (slot, &id) in self.problem_clauses.iter().enumerate() {
                for &lit in &self.clauses[id].lits {
                    self.problem_slots_of[lit_index(lit)].push(slot);
                }
            }
        }
        self.open_entry = (0..self.problem_clauses.len()).map(|slot| self.open_clause(slot)).collect();
        // Collected at once (sorted, then built in bulk), much faster than inserting each.
        self.open_order = self.open_entry.iter().flatten().map(|&open| Reverse(open)).collect();
        self.open_order_trail = self.trail.len();
        self.open_slots_stale = false;
        self.open_unassigned.clear();
        for var in self.open_bumped.drain(..) {
            self.open_bumped_mark[var] = false;
        }
    }

    /// Re-files one problem clause in `open_order` after an assignment to one of its literals.
    fn refresh_open_clause(&mut self, slot: usize) {
        let entry = self.open_clause(slot);
        self.set_open_entry(slot, entry);
    }

    /// The clause's best decision candidate: its unassigned literal with the highest
    /// `(activity, occurrences, variable)`; `None` once it is satisfied.
    fn open_clause(&self, slot: usize) -> Option<OpenClause> {
        let mut best: Option<OpenClause> = None;
        for &lit in &self.clauses[self.problem_clauses[slot]].lits {
            match self.value(lit) {
                Some(true) => return None,
                Some(false) => {}
                None => {
                    let candidate = self.candidate(slot, lit);
                    if best.is_none_or(|b| candidate.beats(&b)) {
                        best = Some(candidate);
                    }
                }
            }
        }
        best
    }

    /* ---- theory ---- */

    fn active_constraints(&self, lits: &[i32]) -> Vec<LinConstraint> {
        lits.iter()
            .map(|&lit| {
                let (when_true, when_false) = self.theory[var_of(lit)].as_ref().expect("theory literal");
                if lit > 0 { when_true.clone() } else { when_false.clone() }
            })
            .collect()
    }

    /// Every problem clause is satisfied: decide the integer constraints of the assigned atoms.
    fn final_check(&mut self) -> FinalCheck {
        let constraints = self.active_constraints(&self.active_theory);
        if cancellation::should_stop() {
            self.work_left = 0;
        }
        match simplex::check_lia_within(self.num_int_vars, &constraints, &mut self.work_left) {
            LiaResult::Sat(ints) => {
                let bools = self.bool_to_sat.iter().map(|&v| self.value(v) == Some(true)).collect();
                FinalCheck::Sat(Model { bools, ints })
            }
            LiaResult::Unsat => {
                let lemma = self.active_theory.iter().map(|&lit| -lit).collect();
                FinalCheck::Conflict(self.add_theory_clause(lemma, ClauseKind::TheoryLemma))
            }
            LiaResult::Unknown if self.work_left == 0 || self.active_theory.is_empty() => FinalCheck::GiveUp,
            LiaResult::Unknown => {
                // Never claim Unsat from here on (module docs), but do block this atom set:
                // otherwise every assignment of unrelated booleans re-runs the same failing
                // integer search, exponentially often.
                self.theory_gave_up = true;
                let block = self.active_theory.iter().map(|&lit| -lit).collect();
                FinalCheck::Conflict(self.add_theory_clause(block, ClauseKind::UnknownBlock))
            }
        }
    }
}

/// Sorts out duplicate literals; `None` for a tautology (`l | -l`).
fn normalize_clause(mut lits: Vec<i32>) -> Option<Vec<i32>> {
    lits.sort_unstable_by_key(|&l| (var_of(l), l));
    lits.dedup();
    if lits.windows(2).any(|w| var_of(w[0]) == var_of(w[1])) {
        return None;
    }
    Some(lits)
}

/// The Luby sequence 1, 1, 2, 1, 1, 2, 4, 1, ... (1-indexed), a restart schedule that mixes
/// many short runs with geometrically rarer long ones.
fn luby(i: usize) -> usize {
    let mut i = i;
    loop {
        // Smallest k with i <= 2^k - 1.
        let mut k = 1;
        while (1usize << k) - 1 < i {
            k += 1;
        }
        if i == (1usize << k) - 1 {
            return 1 << (k - 1);
        }
        i -= (1usize << (k - 1)) - 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn search(num_vars: usize, clauses: &[&[i32]]) -> Search {
        let mut s = Search::new(num_vars, 0, vec![None; num_vars + 1], Vec::new(), usize::MAX);
        for c in clauses {
            s.attach_clause(c.to_vec(), ClauseKind::Problem);
        }
        s
    }

    fn decide(s: &mut Search, lit: i32) {
        s.trail_starts.push(s.trail.len());
        assert!(s.assign(lit, None));
    }

    #[test]
    fn luby_sequence() {
        let first: Vec<usize> = (1..=15).map(luby).collect();
        assert_eq!(first, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }

    #[test]
    fn first_uip_learning_backjumps_over_unrelated_decisions() {
        // 1 at level 1, unrelated 2 and 3 at levels 2 and 3, then 4 at level 4 conflicts with
        // 1 through 5: (-1 | -4 | 5), (-1 | -4 | -5). The learned clause is (-4 | -1), and the
        // search jumps straight back to level 1 instead of flipping 3, then 2.
        let mut s = search(5, &[&[-1, -4, 5], &[-1, -4, -5]]);
        for (lit, level) in [(1, 1), (2, 2), (3, 3), (4, 4)] {
            decide(&mut s, lit);
            assert_eq!(s.decision_level(), level);
            if lit < 4 {
                assert_eq!(s.propagate(), None);
            }
        }
        let conflict = s.propagate().expect("conflict on 5");
        assert!(s.learn_from_conflict(conflict));
        assert_eq!(s.decision_level(), 1, "backjump to the level of literal 1");
        assert_eq!(s.value(4), Some(false), "asserting literal -4 propagated");
        let learned = s.clauses.last().unwrap();
        assert_eq!(learned.kind, ClauseKind::Learned);
        let mut lits = learned.lits.clone();
        lits.sort_unstable();
        assert_eq!(lits, [-4, -1]);
    }

    #[test]
    fn conflict_at_level_zero_is_exhaustion() {
        let mut s = search(2, &[&[1, 2], &[1, -2]]);
        assert!(s.assign(-1, None));
        let conflict = s.propagate().expect("conflict");
        assert!(!s.learn_from_conflict(conflict));
        assert!(matches!(s.exhausted(), SatResult::Unsat));
        s.theory_gave_up = true;
        assert!(matches!(s.exhausted(), SatResult::Unknown));
    }

    #[test]
    fn learned_unit_lands_on_level_zero() {
        // Deciding 1 forces both 2 and -2: learn (-1) and assert it at level 0.
        let mut s = search(2, &[&[-1, 2], &[-1, -2]]);
        decide(&mut s, 1);
        let conflict = s.propagate().expect("conflict");
        assert!(s.learn_from_conflict(conflict));
        assert_eq!(s.decision_level(), 0);
        assert_eq!(s.value(1), Some(false));
    }

    #[test]
    fn theory_clause_from_older_levels_backjumps() {
        // A theory clause falsified only by levels 1 and 2 while the search sits at level 3:
        // it asserts its level-2 literal's negation back at level 1.
        let mut s = search(3, &[]);
        decide(&mut s, 1);
        decide(&mut s, 2);
        decide(&mut s, 3);
        let lemma = s.add_theory_clause(vec![-1, -2], ClauseKind::TheoryLemma);
        assert_eq!(s.clauses[lemma].lits[0], -2, "deepest literal first");
        assert!(s.learn_from_conflict(lemma));
        assert_eq!(s.decision_level(), 1);
        assert_eq!(s.value(2), Some(false));
        assert_eq!(s.reason[2], Some(lemma));
    }

    #[test]
    fn reducing_learned_clauses_keeps_search_state_valid() {
        let mut s = search(4, &[&[1, 2], &[3, 4]]);
        s.problem_clauses = vec![0, 1];
        for i in 0..10 {
            let long = s.attach_clause(vec![1, 2, -3, if i % 2 == 0 { 4 } else { -4 }], ClauseKind::Learned);
            let short = s.attach_clause(vec![1, -3], ClauseKind::Learned);
            s.clauses[long].glue = 3;
            s.clauses[short].glue = 3;
        }
        s.attach_clause(vec![-1, -2], ClauseKind::UnknownBlock);
        assert!(s.assign(-1, None));
        assert_eq!(s.propagate(), None);
        s.reduce_learned_clauses();
        // The ten longer learned clauses go; problem, short learned and blocking clauses stay.
        assert_eq!(s.learned_count, 10);
        assert!(s.clauses.iter().filter(|c| c.kind == ClauseKind::Learned).all(|c| c.lits.len() == 2));
        assert!(s.clauses.iter().any(|c| c.kind == ClauseKind::UnknownBlock));
        assert!(s.problem_clauses.iter().all(|&id| s.clauses[id].kind == ClauseKind::Problem));
        // Level-0 facts propagated before the reduction: 2 from (1 | 2), -3 from (1 | -3),
        // then 4 from (3 | 4).
        assert_eq!((s.value(2), s.value(3), s.value(4)), (Some(true), Some(false), Some(true)));
        assert_eq!(s.propagate(), None);
    }

    #[test]
    fn decay_activities_rescales_increment_before_float_overflow() {
        let mut s = search(2, &[&[1, 2]]);
        for _ in 0..20_000 {
            s.decay_activities();
            assert!(s.activity_increment.is_finite() && s.activity_increment <= 1e100);
        }
    }
}
