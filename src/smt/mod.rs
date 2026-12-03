pub mod rat;
pub mod simplex;

/// Cooperative cancellation of solver work, for callers that must stay responsive (the web
/// studio verifies on one worker thread and must move on when a view's time budget is spent
/// or a newer version of the spec arrives).
///
/// A single slow query can run for minutes, and the verifier only looks at the clock between
/// checks, so the solver itself checks the job's deadline and cancel flag wherever it already
/// counts its work budget. Once either trips, every query on the thread answers
/// `SatResult::Unknown` promptly, which the verifier reports as `INCONCLUSIVE`.
pub mod cancellation {
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    use std::time::Instant;

    struct Watch {
        deadline: Instant,
        cancel: Arc<AtomicBool>,
        tripped: bool,
    }

    thread_local! {
        static WATCH: RefCell<Option<Watch>> = const { RefCell::new(None) };
    }

    /// Restores the enclosing job's watch when a job ends, also by panic.
    struct Restore(Option<Watch>);

    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            WATCH.with(|watch| *watch.borrow_mut() = previous);
        }
    }

    /// Runs `job` on this thread with every solver query giving up once `deadline` passes or
    /// `cancel` is set. Returns the job's result and whether any query gave up for that reason
    /// (its `INCONCLUSIVE` findings may then be artifacts of the cancellation).
    pub fn run_cancellable<T>(deadline: Instant, cancel: Arc<AtomicBool>, job: impl FnOnce() -> T) -> (T, bool) {
        let previous = WATCH.with(|watch| watch.borrow_mut().replace(Watch { deadline, cancel, tripped: false }));
        let restore = Restore(previous);
        let result = job();
        let tripped = WATCH.with(|watch| watch.borrow().as_ref().is_some_and(|w| w.tripped));
        drop(restore);
        (result, tripped)
    }

    /// True once the running job's deadline has passed or it was cancelled; always false
    /// outside `run_cancellable`. Cheap, but callers still poll it only every few work units.
    pub fn should_stop() -> bool {
        WATCH.with(|watch| match watch.borrow_mut().as_mut() {
            None => false,
            Some(watch) => {
                if !watch.tripped && (watch.cancel.load(Ordering::Relaxed) || Instant::now() >= watch.deadline) {
                    watch.tripped = true;
                }
                watch.tripped
            }
        })
    }

    /// How many work units pass between two `should_stop` polls: a unit is a DPLL node or a
    /// simplex pivot (microseconds each), so cancellation takes effect within milliseconds.
    pub const POLL_INTERVAL: usize = 64;

    /// `should_stop`, polled once every `POLL_INTERVAL` units of the remaining `work`.
    pub fn should_stop_at(work: usize) -> bool {
        work % POLL_INTERVAL == 0 && should_stop()
    }
}

use std::collections::HashMap;
use simplex::{LiaResult, LinConstraint, LraResult};

/// Linear expression over integer variables: `sum(coeff_i * x_i) + constant`.
///
/// Arithmetic is checked: when a coefficient or the constant leaves the `i64` range (or a
/// coefficient hits `i64::MIN`, so negating terms stays safe) the result is "overflowed" and
/// carries no value. Any solver query that uses an overflowed expression answers
/// `SatResult::Unknown`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinExpr {
    pub terms: Vec<(usize, i64)>,
    pub constant: i64,
    pub overflowed: bool,
}

impl LinExpr {
    pub fn constant(c: i64) -> Self {
        Self {
            terms: Vec::new(),
            constant: c,
            overflowed: false,
        }
        .normalize()
    }

    pub fn var(v: usize) -> Self {
        Self {
            terms: vec![(v, 1)],
            constant: 0,
            overflowed: false,
        }
    }

    fn overflow() -> Self {
        Self {
            terms: Vec::new(),
            constant: 0,
            overflowed: true,
        }
    }

    /// Sorts and merges terms, drops zero coefficients, and poisons the expression on overflow.
    pub fn normalize(mut self) -> Self {
        if self.overflowed {
            return Self::overflow();
        }
        self.terms.sort_unstable_by_key(|&(v, _)| v);
        let mut merged: Vec<(usize, i64)> = Vec::with_capacity(self.terms.len());
        for (v, c) in self.terms {
            if let Some(last) = merged.last_mut() {
                if last.0 == v {
                    let Some(sum) = last.1.checked_add(c) else {
                        return Self::overflow();
                    };
                    last.1 = sum;
                    continue;
                }
            }
            merged.push((v, c));
        }
        merged.retain(|&(_, c)| c != 0);
        if merged.iter().any(|&(_, c)| c == i64::MIN) {
            return Self::overflow();
        }
        self.terms = merged;
        self
    }

    pub fn add(&self, other: &Self) -> Self {
        let Some(constant) = self.constant.checked_add(other.constant) else {
            return Self::overflow();
        };
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&other.terms);
        Self {
            terms,
            constant,
            overflowed: self.overflowed || other.overflowed,
        }
        .normalize()
    }

    pub fn add_constant(&self, k: i64) -> Self {
        self.add(&Self::constant(k))
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn neg(&self) -> Self {
        self.scale(-1)
    }

    pub fn scale(&self, k: i64) -> Self {
        if self.overflowed {
            return Self::overflow();
        }
        if k == 0 {
            return Self::constant(0);
        }
        let terms: Option<Vec<(usize, i64)>> =
            self.terms.iter().map(|&(v, c)| c.checked_mul(k).map(|ck| (v, ck))).collect();
        match (terms, self.constant.checked_mul(k)) {
            (Some(terms), Some(constant)) => Self {
                terms,
                constant,
                overflowed: false,
            }
            .normalize(),
            _ => Self::overflow(),
        }
    }

    /// Multiplies by `factor`, which must be a constant expression (no terms).
    pub fn scale_by_constant(&self, factor: &LinExpr) -> Self {
        debug_assert!(factor.terms.is_empty());
        if factor.overflowed {
            return Self::overflow();
        }
        self.scale(factor.constant)
    }
}

/// Boolean formula over boolean variables and integer linear inequalities (`LeZero(e)` means `e <= 0`).
#[derive(Debug, Clone)]
pub enum BoolExpr {
    True,
    False,
    Var(usize),
    LeZero(LinExpr),
    Not(Box<BoolExpr>),
    And(Vec<BoolExpr>),
    Or(Vec<BoolExpr>),
}

impl BoolExpr {
    pub fn not(e: BoolExpr) -> BoolExpr {
        match e {
            BoolExpr::True => BoolExpr::False,
            BoolExpr::False => BoolExpr::True,
            BoolExpr::Not(inner) => *inner,
            // Exact integer negation: !(e <= 0) <=> e >= 1 <=> -e + 1 <= 0
            BoolExpr::LeZero(lin) => {
                let negated = lin.neg().add_constant(1);
                if negated.overflowed && !lin.overflowed {
                    // e.g. a constant of i64::MIN: keep the exact atom, the solver negates it in i128.
                    BoolExpr::Not(Box::new(BoolExpr::LeZero(lin)))
                } else {
                    BoolExpr::LeZero(negated)
                }
            }
            other => BoolExpr::Not(Box::new(other)),
        }
    }

    pub fn and(items: Vec<BoolExpr>) -> BoolExpr {
        let mut flat = Vec::with_capacity(items.len());
        for item in items {
            match item {
                BoolExpr::False => return BoolExpr::False,
                BoolExpr::True => {}
                BoolExpr::And(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => BoolExpr::True,
            1 => flat.pop().unwrap(),
            _ => BoolExpr::And(flat),
        }
    }

    pub fn or(items: Vec<BoolExpr>) -> BoolExpr {
        let mut flat = Vec::with_capacity(items.len());
        for item in items {
            match item {
                BoolExpr::True => return BoolExpr::True,
                BoolExpr::False => {}
                BoolExpr::Or(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => BoolExpr::False,
            1 => flat.pop().unwrap(),
            _ => BoolExpr::Or(flat),
        }
    }

    pub fn implies(a: BoolExpr, b: BoolExpr) -> BoolExpr {
        BoolExpr::or(vec![BoolExpr::not(a), b])
    }

    pub fn le(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::LeZero(lhs.sub(rhs))
    }

    pub fn lt(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::LeZero(lhs.sub(rhs).add_constant(1))
    }

    pub fn ge(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::le(rhs, lhs)
    }

    pub fn gt(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::lt(rhs, lhs)
    }

    pub fn eq_lin(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::and(vec![BoolExpr::le(lhs, rhs), BoolExpr::le(rhs, lhs)])
    }

    pub fn neq_lin(lhs: &LinExpr, rhs: &LinExpr) -> BoolExpr {
        BoolExpr::or(vec![BoolExpr::lt(lhs, rhs), BoolExpr::lt(rhs, lhs)])
    }
}

/// Answer of a satisfiability query.
#[derive(Debug, Clone)]
pub enum SatResult {
    Sat(Model),
    Unsat,
    /// The solver gave up (search budget, arithmetic overflow): neither SAT nor UNSAT is proven.
    Unknown,
}

#[derive(Debug, Clone)]
pub struct Model {
    pub bools: Vec<bool>,
    pub ints: Vec<i64>,
}

/// Incremental push/pop QF_LIA solver.
pub struct Solver {
    num_bool_vars: usize,
    num_int_vars: usize,
    assertions: Vec<BoolExpr>,
    scopes: Vec<(usize, usize, usize)>,
}

impl Solver {
    pub fn new() -> Self {
        Self {
            num_bool_vars: 0,
            num_int_vars: 0,
            assertions: Vec::new(),
            scopes: Vec::new(),
        }
    }

    pub fn fresh_bool(&mut self) -> usize {
        let id = self.num_bool_vars;
        self.num_bool_vars += 1;
        id
    }

    pub fn fresh_int(&mut self) -> usize {
        let id = self.num_int_vars;
        self.num_int_vars += 1;
        id
    }

    pub fn assert(&mut self, expr: BoolExpr) {
        self.assertions.push(expr);
    }

    pub fn push(&mut self) {
        self.scopes
            .push((self.num_bool_vars, self.num_int_vars, self.assertions.len()));
    }

    pub fn pop(&mut self) {
        if let Some((nb, ni, na)) = self.scopes.pop() {
            self.num_bool_vars = nb;
            self.num_int_vars = ni;
            self.assertions.truncate(na);
        }
    }

    pub fn check_sat(&self) -> SatResult {
        if cancellation::should_stop() {
            return SatResult::Unknown;
        }
        let mut cnf = CnfBuilder::new(self.num_bool_vars, self.num_int_vars);
        for a in &self.assertions {
            // Encoding a large formula alone can take a while.
            if cancellation::should_stop() {
                return SatResult::Unknown;
            }
            let lit = cnf.encode(a);
            cnf.add_clause(vec![lit]);
        }
        if cnf.saw_overflow {
            return SatResult::Unknown;
        }
        cnf.solve()
    }
}

/* ---- Tseitin CNF + DPLL(T) ---- */

/// Total work one `check_sat` may spend before answering Unknown. One unit is one DPLL node or
/// one simplex pivot (in LRA pruning, core minimization, or branch-and-bound), so every query
/// terminates promptly no matter how many boolean assignments it would otherwise visit.
const MAX_SEARCH_WORK: usize = 200_000;

/// Signed literal: positive `v` means `var(v) == true`, negative `-v` means `var(v) == false`.
/// SAT variables are 1-indexed (`1..=num_sat_vars`).
struct CnfBuilder {
    num_orig_bools: usize,
    num_int_vars: usize,
    num_sat_vars: usize,
    clauses: Vec<Vec<i32>>,
    /// Map from `orig_bool_var` -> SAT var (1-indexed)
    bool_to_sat: Vec<i32>,
    /// Map from canonical `LinExpr` (`e <= 0`) -> signed SAT literal
    lin_to_lit: HashMap<LinExpr, i32>,
    /// Theory atom attached to a SAT var: `theory[sat_var] = Some((pos_constraint, neg_constraint))`
    theory: Vec<Option<(LinConstraint, LinConstraint)>>,
    /// Some atom's arithmetic overflowed, so the formula cannot be decided.
    saw_overflow: bool,
    /// Remaining units of `MAX_SEARCH_WORK`.
    work_left: usize,
}

impl CnfBuilder {
    fn new(num_orig_bools: usize, num_int_vars: usize) -> Self {
        let mut bool_to_sat = Vec::with_capacity(num_orig_bools);
        let mut theory = vec![None]; // index 0 unused
        for i in 0..num_orig_bools {
            bool_to_sat.push((i + 1) as i32);
            theory.push(None);
        }
        Self {
            num_orig_bools,
            num_int_vars,
            num_sat_vars: num_orig_bools,
            clauses: Vec::new(),
            bool_to_sat,
            lin_to_lit: HashMap::new(),
            theory,
            saw_overflow: false,
            work_left: MAX_SEARCH_WORK,
        }
    }

    /// Consumes one unit of search work; false once the budget is exhausted or the job was
    /// cancelled (see `cancellation`).
    fn spend_work(&mut self) -> bool {
        if self.work_left == 0 || cancellation::should_stop_at(self.work_left) {
            self.work_left = 0;
            return false;
        }
        self.work_left -= 1;
        true
    }

    /// LRA check that counts against the search budget (an exhausted budget answers Unknown).
    fn check_lra_budgeted(&mut self, constraints: &[LinConstraint]) -> LraResult {
        // Building the tableau costs far more than polling, and pivots are polled only every
        // `POLL_INTERVAL` units, so poll before every theory check as well.
        if cancellation::should_stop() {
            self.work_left = 0;
            return LraResult::Unknown;
        }
        simplex::check_lra_within(self.num_int_vars, constraints, &mut self.work_left)
    }

    fn fresh_sat_var(&mut self) -> i32 {
        self.num_sat_vars += 1;
        self.theory.push(None);
        self.num_sat_vars as i32
    }

    fn add_clause(&mut self, cl: Vec<i32>) {
        self.clauses.push(cl);
    }

    fn encode(&mut self, expr: &BoolExpr) -> i32 {
        match expr {
            BoolExpr::True => {
                let v = self.fresh_sat_var();
                self.add_clause(vec![v]);
                v
            }
            BoolExpr::False => {
                let v = self.fresh_sat_var();
                self.add_clause(vec![-v]);
                v
            }
            BoolExpr::Var(b) => self.bool_to_sat[*b],
            BoolExpr::LeZero(lin) => {
                let norm = lin.clone().normalize();
                // Exact integer negation: !(e <= 0) <=> -e + 1 <= 0
                let neg = norm.neg().add_constant(1);
                if norm.overflowed {
                    // Leave the atom unconstrained; `check_sat` reports Unknown anyway.
                    self.saw_overflow = true;
                    return self.fresh_sat_var();
                }
                if norm.terms.is_empty() {
                    return if norm.constant <= 0 {
                        self.encode(&BoolExpr::True)
                    } else {
                        self.encode(&BoolExpr::False)
                    };
                }
                if let Some(&lit) = self.lin_to_lit.get(&norm) {
                    return lit;
                }
                if !neg.overflowed {
                    if let Some(&neg_lit) = self.lin_to_lit.get(&neg) {
                        return -neg_lit;
                    }
                }

                // Constraint rhs values are i128, so `-i64::MIN` and `i64::MIN - 1` are exact.
                let v = self.fresh_sat_var();
                let pos_c = LinConstraint {
                    terms: norm.terms.clone(),
                    rhs: -(norm.constant as i128),
                };
                // !(e <= 0)  <=>  -e + 1 <= 0  <=>  -terms <= constant - 1
                let neg_c = LinConstraint {
                    terms: norm.terms.iter().map(|&(v, k)| (v, -k)).collect(),
                    rhs: norm.constant as i128 - 1,
                };
                self.theory[v as usize] = Some((pos_c, neg_c));
                self.lin_to_lit.insert(norm, v);
                v
            }
            BoolExpr::Not(inner) => -self.encode(inner),
            BoolExpr::And(items) => {
                let lits: Vec<i32> = items.iter().map(|e| self.encode(e)).collect();
                let out = self.fresh_sat_var();
                // out -> each lit: (-out | lit)
                for &l in &lits {
                    self.add_clause(vec![-out, l]);
                }
                // (all lits) -> out: (out | -l_1 | ... | -l_k)
                let mut big = Vec::with_capacity(lits.len() + 1);
                big.push(out);
                for &l in &lits {
                    big.push(-l);
                }
                self.add_clause(big);
                out
            }
            BoolExpr::Or(items) => {
                let lits: Vec<i32> = items.iter().map(|e| self.encode(e)).collect();
                let out = self.fresh_sat_var();
                // each lit -> out: (-lit | out)
                for &l in &lits {
                    self.add_clause(vec![-l, out]);
                }
                // out -> (some lit): (-out | l_1 | ... | l_k)
                let mut big = Vec::with_capacity(lits.len() + 1);
                big.push(-out);
                for &l in &lits {
                    big.push(l);
                }
                self.add_clause(big);
                out
            }
        }
    }

    /// Iterative DPLL(T) with theory-conflict learning and backjumping (an explicit decision
    /// stack instead of recursion, so deep searches cannot overflow the call stack).
    fn solve(&mut self) -> SatResult {
        let mut search = Search::new(self.num_sat_vars);
        let mut decisions: Vec<Decision> = Vec::new();
        // Set when an integer check gave up: an exhausted search then proves nothing.
        let mut incomplete = false;
        loop {
            if !self.spend_work() {
                return SatResult::Unknown;
            }
            let cur_level = decisions.len();
            let mut conflict_lvl = match self.explore_node(cur_level, &mut search, &mut incomplete) {
                NodeOutcome::Sat(model) => return SatResult::Sat(model),
                NodeOutcome::Decide(lit) => {
                    let level = cur_level + 1;
                    decisions.push(Decision {
                        lit,
                        level,
                        saved_trail: search.trail.len(),
                        saved_lin: search.active_lin.len(),
                        first_branch_conflict: None,
                    });
                    if self.assign_lit(lit, level, &mut search) {
                        continue;
                    }
                    level
                }
                NodeOutcome::Conflict(lvl) => lvl,
            };

            // Backtrack until some decision still has its second branch to try.
            loop {
                let Some(decision) = decisions.last_mut() else {
                    return if incomplete { SatResult::Unknown } else { SatResult::Unsat };
                };
                search.undo_to(decision.saved_trail, decision.saved_lin);
                match decision.first_branch_conflict {
                    None if conflict_lvl < decision.level => {
                        // The conflict did not depend on this decision: backjump past it.
                        decisions.pop();
                    }
                    None => {
                        decision.first_branch_conflict = Some(conflict_lvl);
                        let (lit, level) = (-decision.lit, decision.level);
                        if self.assign_lit(lit, level, &mut search) {
                            break;
                        }
                        conflict_lvl = level;
                    }
                    Some(first) => {
                        // Both branches failed: blame the enclosing decisions.
                        conflict_lvl = first.max(conflict_lvl).min(decision.level - 1);
                        decisions.pop();
                    }
                }
            }
        }
    }

    /// Propagates at `cur_level`, prunes with the LRA relaxation, and either picks the next
    /// decision literal or (with every clause satisfied) decides the integer constraints.
    fn explore_node(
        &mut self,
        cur_level: usize,
        search: &mut Search,
        incomplete: &mut bool,
    ) -> NodeOutcome {
        let lin_before_propagation = search.active_lin.len();
        if let Err(conflict_lvl) = self.propagate(cur_level, search) {
            return NodeOutcome::Conflict(conflict_lvl);
        }

        // Early LRA pruning (only when propagation added theory atoms, to keep it cheap) with
        // minimal UNSAT core learning + backjumping. An Unknown relaxation just skips pruning.
        if search.active_lin.len() > lin_before_propagation {
            let cs: Vec<LinConstraint> = search.active_lin.iter().map(|(c, _, _)| c.clone()).collect();
            if self.check_lra_budgeted(&cs) == LraResult::Infeasible {
                return NodeOutcome::Conflict(self.learn_theory_conflict(&search.active_lin));
            }
        }

        if let Some(lit) = self.pick_branch_literal(&search.assign) {
            return NodeOutcome::Decide(lit);
        }

        let cs: Vec<LinConstraint> = search.active_lin.iter().map(|(c, _, _)| c.clone()).collect();
        if cancellation::should_stop() {
            self.work_left = 0;
        }
        match simplex::check_lia_within(self.num_int_vars, &cs, &mut self.work_left) {
            LiaResult::Sat(ints) => {
                let bools = (0..self.num_orig_bools)
                    .map(|i| search.assign[self.bool_to_sat[i] as usize].unwrap_or(false))
                    .collect();
                NodeOutcome::Sat(Model { bools, ints })
            }
            LiaResult::Unsat => {
                let max_lvl = search.active_lin.iter().map(|&(_, _, l)| l).max().unwrap_or(0);
                NodeOutcome::Conflict(max_lvl)
            }
            LiaResult::Unknown => {
                // Never claim UNSAT from here on, but do block this theory assignment: otherwise
                // every assignment of unrelated booleans re-runs the same failing integer search,
                // exponentially often. The blocking clause may cut off models, which is fine
                // because `incomplete` already downgrades an exhausted search to Unknown.
                *incomplete = true;
                NodeOutcome::Conflict(self.block_theory_assignment(&search.active_lin))
            }
        }
    }

    /// Picks an unassigned literal from the smallest unsatisfied clause.
    fn pick_branch_literal(&self, assign: &[Option<bool>]) -> Option<i32> {
        let mut branch_lit: Option<i32> = None;
        let mut best_len = usize::MAX;
        for cl in &self.clauses {
            let mut sat = false;
            let mut first_unassigned = None;
            let mut count = 0;
            for &lit in cl {
                match assign[lit.unsigned_abs() as usize] {
                    Some(v) if v == (lit > 0) => {
                        sat = true;
                        break;
                    }
                    Some(_) => {}
                    None => {
                        first_unassigned.get_or_insert(lit);
                        count += 1;
                    }
                }
            }
            if !sat && count < best_len {
                best_len = count;
                branch_lit = first_unassigned;
                if best_len == 2 {
                    break;
                }
            }
        }
        branch_lit
    }

    fn assign_lit(&self, lit: i32, cur_level: usize, search: &mut Search) -> bool {
        let var = lit.unsigned_abs() as usize;
        let val = lit > 0;
        if let Some(existing) = search.assign[var] {
            return existing == val;
        }
        search.assign[var] = Some(val);
        search.level[var] = cur_level;
        search.trail.push(lit);
        if let Some((ref pos_c, ref neg_c)) = self.theory[var] {
            let constraint = if val { pos_c.clone() } else { neg_c.clone() };
            search.active_lin.push((constraint, lit, cur_level));
        }
        true
    }

    /// Unit propagation to a fixpoint; `Err(level)` reports a conflict and its highest level.
    fn propagate(&self, cur_level: usize, search: &mut Search) -> Result<(), usize> {
        loop {
            let mut changed = false;
            for cl in &self.clauses {
                let mut satisfied = false;
                let mut unassigned_lit = 0i32;
                let mut unassigned_count = 0usize;
                let mut max_conflict_lvl = 0usize;
                for &lit in cl {
                    let var = lit.unsigned_abs() as usize;
                    match search.assign[var] {
                        Some(v) if v == (lit > 0) => {
                            satisfied = true;
                            break;
                        }
                        Some(_) => {
                            max_conflict_lvl = max_conflict_lvl.max(search.level[var]);
                        }
                        None => {
                            unassigned_lit = lit;
                            unassigned_count += 1;
                            if unassigned_count > 1 {
                                break;
                            }
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned_count == 0 {
                    return Err(max_conflict_lvl);
                }
                if unassigned_count == 1 {
                    if !self.assign_lit(unassigned_lit, cur_level, search) {
                        return Err(cur_level);
                    }
                    changed = true;
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }

    /// Shrinks an LRA-infeasible set of active linear constraints to a minimal infeasible core,
    /// learns the blocking clause, and returns the highest decision level in the core.
    fn learn_theory_conflict(&mut self, active_lin: &[(LinConstraint, i32, usize)]) -> usize {
        let mut keep = vec![true; active_lin.len()];
        // Greedy deletion from oldest to newest (keeps recent conflicts tight).
        for i in 0..active_lin.len() {
            keep[i] = false;
            let subset: Vec<LinConstraint> = active_lin
                .iter()
                .enumerate()
                .filter(|&(j, _)| keep[j])
                .map(|(_, (c, _, _))| c.clone())
                .collect();
            // Drop a constraint only when the rest is *proven* infeasible, so the lemma stays sound.
            if self.check_lra_budgeted(&subset) != LraResult::Infeasible {
                keep[i] = true;
            }
        }

        let mut lemma = Vec::new();
        let mut max_lvl = 0usize;
        for (i, &(_, lit, lvl)) in active_lin.iter().enumerate() {
            if keep[i] {
                lemma.push(-lit);
                max_lvl = max_lvl.max(lvl);
            }
        }
        if !lemma.is_empty() {
            self.clauses.push(lemma);
        }
        max_lvl
    }

    /// Learns a clause forbidding the current set of active theory literals (the integer check
    /// on exactly these gave up) and returns the highest decision level among them.
    fn block_theory_assignment(&mut self, active_lin: &[(LinConstraint, i32, usize)]) -> usize {
        let blocking_clause: Vec<i32> = active_lin.iter().map(|&(_, lit, _)| -lit).collect();
        let max_lvl = active_lin.iter().map(|&(_, _, lvl)| lvl).max().unwrap_or(0);
        if !blocking_clause.is_empty() {
            self.clauses.push(blocking_clause);
        }
        max_lvl
    }
}

/// Mutable assignment state of the DPLL search.
struct Search {
    assign: Vec<Option<bool>>,
    level: Vec<usize>,
    trail: Vec<i32>,
    /// Active theory constraints: (constraint, activating SAT literal, decision level).
    active_lin: Vec<(LinConstraint, i32, usize)>,
}

impl Search {
    fn new(num_sat_vars: usize) -> Self {
        Self {
            assign: vec![None; num_sat_vars + 1],
            level: vec![0; num_sat_vars + 1],
            trail: Vec::with_capacity(num_sat_vars),
            active_lin: Vec::new(),
        }
    }

    fn undo_to(&mut self, saved_trail: usize, saved_lin: usize) {
        for lit in self.trail.drain(saved_trail..) {
            self.assign[lit.unsigned_abs() as usize] = None;
        }
        self.active_lin.truncate(saved_lin);
    }
}

/// One entry of the DPLL decision stack.
struct Decision {
    lit: i32,
    /// Decision level of `lit` (stack depth including this decision).
    level: usize,
    saved_trail: usize,
    saved_lin: usize,
    /// Backjump level reported by the `lit = true` branch once it failed.
    first_branch_conflict: Option<usize>,
}

enum NodeOutcome {
    Sat(Model),
    Decide(i32),
    Conflict(usize),
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(c: i64) -> LinExpr {
        LinExpr::constant(c)
    }

    fn eval(e: &LinExpr, ints: &[i64]) -> i128 {
        e.terms.iter().map(|&(v, k)| k as i128 * ints[v] as i128).sum::<i128>() + e.constant as i128
    }

    fn holds(b: &BoolExpr, m: &Model) -> bool {
        match b {
            BoolExpr::True => true,
            BoolExpr::False => false,
            BoolExpr::Var(v) => m.bools[*v],
            BoolExpr::LeZero(e) => eval(e, &m.ints) <= 0,
            BoolExpr::Not(inner) => !holds(inner, m),
            BoolExpr::And(items) => items.iter().all(|e| holds(e, m)),
            BoolExpr::Or(items) => items.iter().any(|e| holds(e, m)),
        }
    }

    #[test]
    fn lin_expr_overflow_poisons_instead_of_wrapping() {
        let x = LinExpr::var(0);
        assert!(x.scale(4611686018427387904).scale(4).overflowed); // 2^64 used to wrap to 0
        assert!(int(i64::MAX).add(&int(1)).overflowed);
        assert!(x.scale(i64::MAX).add(&x).overflowed); // merged coefficient overflows
        assert!(!int(i64::MIN).overflowed);
        assert!(int(i64::MIN).neg().overflowed); // -(-2^63) does not fit in i64
        assert!(x.scale(4611686018427387904).scale(-2).overflowed);
        let poisoned = int(i64::MAX).add(&int(1));
        assert!(x.scale_by_constant(&poisoned).overflowed);
        assert!(poisoned.neg().add(&x).overflowed);
        assert!(!x.scale(3).sub(&x.scale(3)).overflowed);
    }

    #[test]
    fn overflowing_assertion_is_unknown() {
        // x * 4 * 2^62 == 0 and x != 0: wrapped coefficients used to make this look SAT.
        let mut s = Solver::new();
        let x = LinExpr::var(s.fresh_int());
        s.assert(BoolExpr::eq_lin(&x.scale(4).scale(4611686018427387904), &int(0)));
        s.assert(BoolExpr::neq_lin(&x, &int(0)));
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    /// Integer constraints over four fresh vars (one bounded) on which branch-and-bound exhausts
    /// its node budget, so `check_lia` answers Unknown. Returns the vars and the constraints.
    fn undecidable_core(s: &mut Solver) -> (Vec<LinExpr>, BoolExpr) {
        let vars: Vec<LinExpr> = (0..4).map(|_| LinExpr::var(s.fresh_int())).collect();
        let row = |coeffs: [i64; 4]| vars.iter().zip(coeffs).fold(int(0), |acc, (v, k)| acc.add(&v.scale(k)));
        let in_range = |coeffs: [i64; 4], lo: i64, hi: i64| {
            BoolExpr::and(vec![BoolExpr::ge(&row(coeffs), &int(lo)), BoolExpr::le(&row(coeffs), &int(hi))])
        };
        let core = BoolExpr::and(vec![
            BoolExpr::le(&vars[0], &int(4)),
            BoolExpr::le(&row([187, 51, -123, 179]), &int(551)),
            in_range([119, 70, 28, -151], -482, -480),
            in_range([-192, -102, -106, 31], 492, 493),
            in_range([-36, -139, 126, 106], 222, 223),
        ]);
        (vars, core)
    }

    #[test]
    fn undecidable_core_is_unknown_to_lia() {
        let mut s = Solver::new();
        let (_, core) = undecidable_core(&mut s);
        s.assert(core);
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    #[test]
    fn theory_unknown_is_not_retried_for_every_boolean_assignment() {
        // Twelve unrelated `a | b` clauses: the old DPLL re-ran the failing integer search for
        // each of their 3^12 satisfying assignments (~4x slower per clause).
        let mut s = Solver::new();
        let (_, core) = undecidable_core(&mut s);
        s.assert(core);
        for _ in 0..12 {
            let (a, b) = (s.fresh_bool(), s.fresh_bool());
            s.assert(BoolExpr::or(vec![BoolExpr::Var(a), BoolExpr::Var(b)]));
        }
        let started = std::time::Instant::now();
        assert!(matches!(s.check_sat(), SatResult::Unknown));
        assert!(started.elapsed() < std::time::Duration::from_secs(5), "{:?}", started.elapsed());
    }

    #[test]
    fn theory_unknown_with_varying_atoms_stops_at_work_budget() {
        // Each clause adds a distinct (irrelevant) theory atom, so every boolean assignment yields
        // a new active constraint set; only the global work budget bounds the search.
        let mut s = Solver::new();
        let (vars, core) = undecidable_core(&mut s);
        s.assert(core);
        for i in 0..24 {
            let b = s.fresh_bool();
            let irrelevant_bound = BoolExpr::le(&vars[i % 4], &int(100 + i as i64));
            s.assert(BoolExpr::or(vec![irrelevant_bound, BoolExpr::Var(b)]));
        }
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    /// A query that would run until its work budget is spent gives up within milliseconds of
    /// its job's deadline or cancellation, and only inside the cancellable job.
    #[test]
    fn cancelled_jobs_get_unknown_promptly() {
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::sync::Arc;
        use std::time::{Duration, Instant};
        let slow_query = || {
            let mut s = Solver::new();
            let (vars, core) = undecidable_core(&mut s);
            s.assert(core);
            for i in 0..24 {
                let b = s.fresh_bool();
                s.assert(BoolExpr::or(vec![BoolExpr::le(&vars[i % 4], &int(100 + i as i64)), BoolExpr::Var(b)]));
            }
            s
        };
        let started = Instant::now();
        let (result, gave_up) = cancellation::run_cancellable(started + Duration::from_millis(20), Arc::new(AtomicBool::new(false)), || {
            slow_query().check_sat()
        });
        assert!(matches!(result, SatResult::Unknown) && gave_up);
        assert!(started.elapsed() < Duration::from_millis(500), "deadline ignored: {:?}", started.elapsed());

        let cancel = Arc::new(AtomicBool::new(false));
        let canceller = {
            let cancel = Arc::clone(&cancel);
            std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(20));
                cancel.store(true, Ordering::Relaxed);
            })
        };
        let started = Instant::now();
        let far = started + Duration::from_secs(3600);
        let (result, gave_up) = cancellation::run_cancellable(far, cancel, || slow_query().check_sat());
        canceller.join().unwrap();
        assert!(matches!(result, SatResult::Unknown) && gave_up);
        assert!(started.elapsed() < Duration::from_millis(500), "cancel ignored: {:?}", started.elapsed());

        // Easy queries are unaffected, and nothing stops outside a job.
        let (result, gave_up) = cancellation::run_cancellable(far, Arc::new(AtomicBool::new(false)), || {
            let mut s = Solver::new();
            let x = LinExpr::var(s.fresh_int());
            s.assert(BoolExpr::ge(&x, &int(3)));
            s.check_sat()
        });
        assert!(matches!(result, SatResult::Sat(_)) && !gave_up);
        assert!(!cancellation::should_stop());
    }

    #[test]
    fn theory_unknown_is_never_reported_unsat() {
        // The only alternative to the undecidable core is infeasible: the search exhausts every
        // branch, yet one branch gave up, so the answer must stay Unknown.
        let mut s = Solver::new();
        let (vars, core) = undecidable_core(&mut s);
        let flag = s.fresh_bool();
        let infeasible = BoolExpr::and(vec![BoolExpr::le(&vars[1], &int(-1)), BoolExpr::ge(&vars[1], &int(0))]);
        s.assert(BoolExpr::or(vec![BoolExpr::and(vec![BoolExpr::Var(flag), core]), infeasible]));
        let other = s.fresh_bool();
        s.assert(BoolExpr::or(vec![BoolExpr::Var(flag), BoolExpr::Var(other)]));
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    #[test]
    fn parity_rule_is_sat() {
        // 2a - 2b + c == 1, 0 <= c <= 1 (review repro reported as RULE_CONTRADICTION).
        let mut s = Solver::new();
        let (a, b, c) = (LinExpr::var(s.fresh_int()), LinExpr::var(s.fresh_int()), LinExpr::var(s.fresh_int()));
        let rule = BoolExpr::and(vec![
            BoolExpr::eq_lin(&a.scale(2).sub(&b.scale(2)).add(&c), &int(1)),
            BoolExpr::ge(&c, &int(0)),
            BoolExpr::le(&c, &int(1)),
        ]);
        s.assert(rule.clone());
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert!(holds(&rule, &m), "{m:?}");
    }

    #[test]
    fn disjunctions_agree_with_brute_force() {
        // Random formulas `AND of ORs of linear atoms` over two vars boxed in -3..=3.
        let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = |range: i64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % range as u64) as i64
        };
        for _ in 0..300 {
            let mut s = Solver::new();
            let (x, y) = (LinExpr::var(s.fresh_int()), LinExpr::var(s.fresh_int()));
            let mut parts = Vec::new();
            for v in [&x, &y] {
                parts.push(BoolExpr::ge(v, &int(-3)));
                parts.push(BoolExpr::le(v, &int(3)));
            }
            for _ in 0..2 + next(4) {
                let atoms = (0..1 + next(3))
                    .map(|_| {
                        let lhs = x.scale(next(7) - 3).add(&y.scale(next(7) - 3));
                        let rhs = int(next(7) - 3);
                        match next(3) {
                            0 => BoolExpr::le(&lhs, &rhs),
                            1 => BoolExpr::eq_lin(&lhs, &rhs),
                            _ => BoolExpr::neq_lin(&lhs, &rhs),
                        }
                    })
                    .collect();
                parts.push(BoolExpr::or(atoms));
            }
            let formula = BoolExpr::and(parts);
            s.assert(formula.clone());
            let brute_force_sat = (-3..=3).any(|a| {
                (-3..=3).any(|b| holds(&formula, &Model { bools: Vec::new(), ints: vec![a, b] }))
            });
            match s.check_sat() {
                SatResult::Sat(m) => assert!(holds(&formula, &m), "bad model {m:?} for {formula:?}"),
                SatResult::Unsat => assert!(!brute_force_sat, "false UNSAT for {formula:?}"),
                SatResult::Unknown => panic!("unexpected Unknown for {formula:?}"),
            }
        }
    }
}
