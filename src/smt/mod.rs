mod cdcl;
pub mod rat;
pub mod simplex;
pub mod z3;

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

    /// How many work steps pass between two `should_stop` polls: a step is a CDCL decision or
    /// conflict or a simplex pivot (microseconds each), so cancellation takes effect within
    /// milliseconds.
    pub const POLL_INTERVAL: usize = 64;

    /// `should_stop`, polled once every `POLL_INTERVAL` steps of a counter `step` that changes
    /// by one per step (the remaining work of a simplex check, a search's iteration count).
    pub fn should_stop_at(step: usize) -> bool {
        step % POLL_INTERVAL == 0 && should_stop()
    }
}

use simplex::LinConstraint;

/// Hash maps keyed by small integers and expressions, hashed with a fast non-cryptographic
/// hash (FxHash's multiply-rotate). The solver's maps never see untrusted keys chosen to
/// collide, and SipHash showed up in profiles of every query.
pub type FastMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = std::collections::HashSet<K, std::hash::BuildHasherDefault<FastHasher>>;

#[derive(Default, Clone, Copy)]
pub struct FastHasher(u64);

impl std::hash::Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_i64(&mut self, n: i64) {
        self.write_u64(n as u64);
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
}

/// Exact signed 256-bit integer `hi * 2^128 + lo` for overflow-free evaluation of linear
/// combinations over `i64` variables and coefficients (`c_i * x_i` fits in signed 127 bits,
/// whereas summing several extreme terms in `i128` alone would overflow).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct I256 {
    hi: i128,
    lo: u128,
}

impl I256 {
    pub const ZERO: Self = Self { hi: 0, lo: 0 };

    pub fn from_i128(x: i128) -> Self {
        Self { hi: if x < 0 { -1 } else { 0 }, lo: x as u128 }
    }

    pub fn add(self, other: Self) -> Self {
        let (lo, carry) = self.lo.overflowing_add(other.lo);
        let hi = self.hi.wrapping_add(other.hi).wrapping_add(i128::from(carry));
        Self { hi, lo }
    }

    pub fn try_to_i64(self) -> Option<i64> {
        let min = Self::from_i128(i128::from(i64::MIN));
        let max = Self::from_i128(i128::from(i64::MAX));
        (self >= min && self <= max).then_some((self.lo as i128) as i64)
    }

    pub fn to_clamped_i64(self) -> i64 {
        let min = Self::from_i128(i128::from(i64::MIN));
        let max = Self::from_i128(i128::from(i64::MAX));
        if self <= min {
            i64::MIN
        } else if self >= max {
            i64::MAX
        } else {
            (self.lo as i128) as i64
        }
    }
}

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
        BoolExpr::not(BoolExpr::le(rhs, lhs))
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
        BoolExpr::not(BoolExpr::eq_lin(lhs, rhs))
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

#[derive(Clone, Copy)]
struct Scope {
    bool_vars: usize,
    int_vars: usize,
    assertions: usize,
    preferred: usize,
}

/// Incremental push/pop QF_LIA solver.
pub struct Solver {
    num_bool_vars: usize,
    num_int_vars: usize,
    assertions: Vec<BoolExpr>,
    /// Per `push`: variable counts and lengths of `assertions` and `preferred` to restore.
    scopes: Vec<Scope>,
    /// Preferred values of integer variables (see `prefer_value`).
    preferred: Vec<(usize, i64)>,
}

impl Solver {
    pub fn new() -> Self {
        Self {
            num_bool_vars: 0,
            num_int_vars: 0,
            assertions: Vec::new(),
            scopes: Vec::new(),
            preferred: Vec::new(),
        }
    }

    /// Asks the search to try `var == value` before anything else (in the order of these
    /// calls). Not a constraint: only the model found may differ, never the answer. A
    /// preference whose atoms cannot be represented (`x >= i64::MIN` is `i64::MIN - x <= 0`,
    /// fine, but `x <= i64::MIN` overflows) or whose variable does not exist when checking
    /// (created later, or dropped by `pop`) is ignored, and a search the preferences led to
    /// give up (`Unknown`) is repeated without them. `pop` drops the preferences made since
    /// the matching `push`.
    pub fn prefer_value(&mut self, var: usize, value: i64) {
        self.preferred.push((var, value));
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
        bump_var_bounds(&expr, &mut self.num_bool_vars, &mut self.num_int_vars);
        self.assertions.push(expr);
    }

    pub fn push(&mut self) {
        self.scopes.push(Scope {
            bool_vars: self.num_bool_vars,
            int_vars: self.num_int_vars,
            assertions: self.assertions.len(),
            preferred: self.preferred.len(),
        });
    }

    pub fn pop(&mut self) {
        if let Some(scope) = self.scopes.pop() {
            self.num_bool_vars = scope.bool_vars;
            self.num_int_vars = scope.int_vars;
            self.assertions.truncate(scope.assertions);
            self.preferred.truncate(scope.preferred);
        }
    }

    pub fn check_sat(&self) -> SatResult {
        self.check_sat_within(MAX_SEARCH_WORK)
    }

    /// `check_sat` with a smaller work budget (`Unknown` once it is spent), for a quick try
    /// before other ways of asking.
    pub fn check_sat_within(&self, work_budget: usize) -> SatResult {
        let work_budget = work_budget.min(MAX_SEARCH_WORK);
        if z3::is_selected() {
            if cancellation::should_stop() {
                return SatResult::Unknown;
            }
            return z3::check_sat(self, work_budget);
        }
        z3::drop_unused_session();
        let preferred = self.representable_preferences();
        match self.search(work_budget, &preferred) {
            // Preferences only steer the search: one they led astray is redone without them.
            SatResult::Unknown if !preferred.is_empty() && !cancellation::should_stop() => self.search(work_budget, &[]),
            answer => answer,
        }
    }

    /// One search within `work_budget` deciding the preferences first, without the plain
    /// retry of `check_sat_within`: it may answer `Unknown` where the plain search decides
    /// (the answer is otherwise the same). For callers with a fallback of their own.
    pub fn check_sat_preferring_within(&self, work_budget: usize) -> SatResult {
        let work_budget = work_budget.min(MAX_SEARCH_WORK);
        if z3::is_selected() {
            if cancellation::should_stop() {
                return SatResult::Unknown;
            }
            return z3::check_sat(self, work_budget);
        }
        z3::drop_unused_session();
        self.search(work_budget, &self.representable_preferences())
    }

    /// The preferences `check_sat` can state: of existing variables, as atoms `x <= value` and
    /// `x >= value` that do not overflow (`x <= i64::MIN` is written `!(x >= i64::MIN + 1)` so
    /// the constant stays inside `i64`).
    fn representable_preferences(&self) -> Vec<[BoolExpr; 2]> {
        let mut atoms = Vec::new();
        for &(var, value) in &self.preferred {
            if var >= self.num_int_vars {
                continue;
            }
            let x = LinExpr::var(var);
            let upper = if value == i64::MIN {
                BoolExpr::lt(&x, &LinExpr::constant(i64::MIN + 1))
            } else {
                BoolExpr::le(&x, &LinExpr::constant(value))
            };
            let lower = BoolExpr::ge(&x, &LinExpr::constant(value));
            let pair = [upper, lower];
            if pair.iter().all(|atom| !atom_overflowed(atom)) {
                atoms.push(pair);
            }
        }
        atoms
    }

    /// Variable counts covering both the live scope and any stale variable indices left in
    /// assertions after `pop()`, so encoding never panics on out-of-bounds indices.
    pub(super) fn effective_var_counts(&self) -> (usize, usize) {
        let (mut bools, mut ints) = (self.num_bool_vars, self.num_int_vars);
        for a in &self.assertions {
            bump_var_bounds(a, &mut bools, &mut ints);
        }
        (bools, ints)
    }

    /// One CDCL(T) search over the assertions, deciding the `preferred` atoms first.
    fn search(&self, work_budget: usize, preferred: &[[BoolExpr; 2]]) -> SatResult {
        if cancellation::should_stop() {
            return SatResult::Unknown;
        }
        let (num_bool_vars, num_int_vars) = self.effective_var_counts();
        let mut cnf = CnfBuilder::new(num_bool_vars, num_int_vars);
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
        let preferred_literals = preferred.iter().flatten().map(|atom| cnf.encode(atom)).collect();
        let mut cnf = cnf.finish();
        cnf.preferred = preferred_literals;
        cdcl::solve(cnf, work_budget)
    }
}

fn atom_overflowed(expr: &BoolExpr) -> bool {
    match expr {
        BoolExpr::LeZero(l) => l.overflowed,
        BoolExpr::Not(inner) => atom_overflowed(inner),
        _ => false,
    }
}

fn bump_var_bounds(expr: &BoolExpr, bools: &mut usize, ints: &mut usize) {
    match expr {
        BoolExpr::True | BoolExpr::False => {}
        BoolExpr::Var(b) => *bools = (*bools).max(b.saturating_add(1)),
        BoolExpr::LeZero(lin) => {
            for &(v, _) in &lin.terms {
                *ints = (*ints).max(v.saturating_add(1));
            }
        }
        BoolExpr::Not(inner) => bump_var_bounds(inner, bools, ints),
        BoolExpr::And(items) | BoolExpr::Or(items) => {
            for item in items {
                bump_var_bounds(item, bools, ints);
            }
        }
    }
}

/* ---- Tseitin CNF (searched by `cdcl`) ---- */

/// Total work one `check_sat` may spend before answering Unknown. One unit is one decision or
/// conflict of the CDCL search or one simplex pivot (in LRA pruning, core minimization, or
/// branch-and-bound), so every query terminates promptly however large its search space.
const MAX_SEARCH_WORK: usize = 200_000;

/// Signed literal: positive `v` means `var(v) == true`, negative `-v` means `var(v) == false`.
/// SAT variables are 1-indexed (`1..=num_sat_vars`).
struct CnfBuilder {
    num_int_vars: usize,
    num_sat_vars: usize,
    clauses: Vec<Vec<i32>>,
    /// Map from `orig_bool_var` -> SAT var (1-indexed)
    bool_to_sat: Vec<i32>,
    /// Map from canonical `LinExpr` (`e <= 0`) -> signed SAT literal
    lin_to_lit: FastMap<LinExpr, i32>,
    /// Theory atom attached to a SAT var: `theory[sat_var] = Some((pos_constraint, neg_constraint))`
    theory: Vec<Option<(LinConstraint, LinConstraint)>>,
    /// Some atom's arithmetic overflowed, so the formula cannot be decided.
    saw_overflow: bool,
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
            num_int_vars,
            num_sat_vars: num_orig_bools,
            clauses: Vec::new(),
            bool_to_sat,
            lin_to_lit: FastMap::default(),
            theory,
            saw_overflow: false,
        }
    }

    fn finish(self) -> cdcl::Cnf {
        cdcl::Cnf {
            num_sat_vars: self.num_sat_vars,
            num_int_vars: self.num_int_vars,
            clauses: self.clauses,
            theory: self.theory,
            bool_to_sat: self.bool_to_sat,
            preferred: Vec::new(),
        }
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
}

#[cfg(test)]
pub(crate) static BACKEND_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;

    fn lock_builtin() -> std::sync::MutexGuard<'static, ()> {
        BACKEND_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
    }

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
        let _guard = lock_builtin();
        let mut s = Solver::new();
        let (_, core) = undecidable_core(&mut s);
        s.assert(core);
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    #[test]
    fn theory_unknown_is_not_retried_for_every_boolean_assignment() {
        let _guard = lock_builtin();
        // Twelve unrelated `a | b` clauses: a plain DPLL re-ran the failing integer search for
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
    fn theory_unknown_with_varying_atoms_is_unknown() {
        let _guard = lock_builtin();
        // Each clause adds a distinct (irrelevant) theory atom, so every boolean assignment yields
        // a new active constraint set. Each gives up; learning from the blocking clauses must
        // still end in Unknown (never Unsat), well within the work budget.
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
        // Ten pigeons in nine holes: exponential for resolution, so even CDCL runs until its
        // work budget is spent.
        let slow_query = || {
            let mut s = Solver::new();
            let holes = pigeonhole(&mut s, 9);
            s.assert(holes);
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

    /// `holes + 1` pigeons sit in `holes` holes, at most one per hole: unsatisfiable, and
    /// exponentially hard for resolution.
    fn pigeonhole(s: &mut Solver, holes: usize) -> BoolExpr {
        let sits: Vec<Vec<usize>> = (0..=holes).map(|_| (0..holes).map(|_| s.fresh_bool()).collect()).collect();
        let mut clauses = Vec::new();
        for pigeon in &sits {
            clauses.push(BoolExpr::or(pigeon.iter().map(|&v| BoolExpr::Var(v)).collect()));
        }
        for hole in 0..holes {
            for a in 0..=holes {
                for b in a + 1..=holes {
                    clauses.push(BoolExpr::or(vec![BoolExpr::not(BoolExpr::Var(sits[a][hole])), BoolExpr::not(BoolExpr::Var(sits[b][hole]))]));
                }
            }
        }
        BoolExpr::and(clauses)
    }

    #[test]
    fn theory_unknown_is_never_reported_unsat() {
        let _guard = lock_builtin();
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
    fn learned_clauses_never_turn_theory_unknown_into_unsat() {
        let _guard = lock_builtin();
        // `(flag & core) | (!flag & pigeonhole)`: the pigeonhole side is refuted only through
        // many learned clauses, and after the core's integer check gives up its blocking clause
        // takes part in conflict analysis too. Level-0 conflicts still must not answer Unsat.
        let mut s = Solver::new();
        let (_, core) = undecidable_core(&mut s);
        let flag = s.fresh_bool();
        let holes = pigeonhole(&mut s, 5);
        s.assert(BoolExpr::or(vec![
            BoolExpr::and(vec![BoolExpr::Var(flag), core]),
            BoolExpr::and(vec![BoolExpr::not(BoolExpr::Var(flag)), holes]),
        ]));
        assert!(matches!(s.check_sat(), SatResult::Unknown));
    }

    #[test]
    fn conflict_learning_skips_unrelated_decisions() {
        // Thirty unrelated open choices next to an unsatisfiable pigeonhole core: chronological
        // backtracking retries the core under every combination of the choices it made first;
        // learning refutes it once.
        let mut s = Solver::new();
        for _ in 0..30 {
            let (a, b) = (s.fresh_bool(), s.fresh_bool());
            s.assert(BoolExpr::or(vec![BoolExpr::Var(a), BoolExpr::Var(b)]));
        }
        let holes = pigeonhole(&mut s, 5);
        s.assert(holes);
        assert!(matches!(s.check_sat(), SatResult::Unsat));
    }

    /// `count` integers in `0..slots`, pairwise distinct: each distinctness is a disjunction
    /// `x_i < x_j | x_j < x_i`, so the search lives on LRA conflict explanations.
    fn distinct_in_range(s: &mut Solver, count: usize, slots: i64) -> BoolExpr {
        let xs: Vec<LinExpr> = (0..count).map(|_| LinExpr::var(s.fresh_int())).collect();
        let mut parts = Vec::new();
        for x in &xs {
            parts.push(BoolExpr::ge(x, &int(0)));
            parts.push(BoolExpr::le(x, &int(slots - 1)));
        }
        for i in 0..count {
            for j in i + 1..count {
                parts.push(BoolExpr::neq_lin(&xs[i], &xs[j]));
            }
        }
        BoolExpr::and(parts)
    }

    #[test]
    fn theory_lemmas_from_explanations_decide_integer_disjunctions() {
        let mut s = Solver::new();
        let too_many = distinct_in_range(&mut s, 6, 5);
        s.assert(too_many);
        assert!(matches!(s.check_sat(), SatResult::Unsat));

        let mut s = Solver::new();
        let permutation = distinct_in_range(&mut s, 8, 8);
        s.assert(permutation.clone());
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert!(holds(&permutation, &m), "{m:?}");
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

    #[test]
    fn unrepresentable_preference_leaves_the_answer_alone() {
        // `x <= i64::MIN` overflows: the preference is ignored rather than answering Unknown.
        for value in [i64::MIN, i64::MIN + 1, i64::MAX] {
            let mut s = Solver::new();
            let x = s.fresh_int();
            s.assert(BoolExpr::ge(&LinExpr::var(x), &int(0)));
            s.prefer_value(x, value);
            let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT preferring {value}") };
            assert!(m.ints[x] >= 0);
        }
    }

    #[test]
    fn pop_drops_the_preferences_of_its_scope() {
        let mut s = Solver::new();
        let x = s.fresh_int();
        s.assert(BoolExpr::ge(&LinExpr::var(x), &int(0)));
        s.push();
        let y = s.fresh_int();
        s.prefer_value(y, 5);
        s.prefer_value(x, 7);
        s.pop();
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert_eq!(m.ints.len(), 1);
        // A preference made before its variable exists counts once it does, and only then.
        let mut s = Solver::new();
        s.prefer_value(0, 3);
        assert!(matches!(s.check_sat(), SatResult::Sat(_)));
        let x = s.fresh_int();
        s.assert(BoolExpr::ge(&LinExpr::var(x), &int(0)));
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert_eq!(m.ints[x], 3);
    }

    #[test]
    fn preferences_that_make_the_search_give_up_are_dropped() {
        // Found by differential fuzzing: preferring these values led the integer search into
        // coefficients it cannot handle (Unknown), while the plain search finds a model.
        let lin = |terms: &[(usize, i64)], c: i64| {
            terms.iter().fold(int(c), |e, &(v, k)| e.add(&LinExpr::var(v).scale(k)))
        };
        let le = |terms: &[(usize, i64)], c: i64| BoolExpr::LeZero(lin(terms, c));
        let eq = |terms: &[(usize, i64)], c: i64| {
            let negated: Vec<(usize, i64)> = terms.iter().map(|&(v, k)| (v, -k)).collect();
            BoolExpr::and(vec![le(terms, c), le(&negated, -c)])
        };
        let not = BoolExpr::not;
        let mut s = Solver::new();
        let b: Vec<BoolExpr> = (0..3).map(|_| BoolExpr::Var(s.fresh_bool())).collect();
        for _ in 0..3 {
            s.fresh_int();
        }
        let big = 2305843009213693951;
        let formulas = vec![
            le(&[(0, 1)], -3),
            le(&[(0, -1)], -3),
            le(&[(1, 1)], -3),
            le(&[(1, -1)], -3),
            le(&[(2, 1)], -3),
            le(&[(2, -1)], -3),
            BoolExpr::and(vec![le(&[(1, 1), (2, big)], -3), le(&[(1, -1), (2, -big)], 3)]),
            BoolExpr::or(vec![le(&[(1, 1)], -4), not(b[1].clone()), le(&[(0, 1), (1, -1), (2, 4)], -2)]),
            BoolExpr::or(vec![le(&[(0, 1)], 6), not(b[2].clone())]),
            b[0].clone(),
            BoolExpr::or(vec![
                le(&[(0, 999999937), (1, 3037000499), (2, -1)], -3),
                not(le(&[(0, 2147483648), (1, 3), (2, 1)], -6)),
                not(b[0].clone()),
            ]),
            BoolExpr::or(vec![b[2].clone(), not(eq(&[(0, 4), (1, -1), (2, -4)], 0))]),
        ];
        for f in &formulas {
            s.assert(f.clone());
        }
        for (var, value) in [(2, -3), (2, -3), (1, -4), (1, -1), (2, 4), (1, 2), (1, -2)] {
            s.prefer_value(var, value);
        }
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert!(formulas.iter().all(|f| holds(f, &m)), "{m:?}");
    }

    #[test]
    fn lt_and_neq_lin_handle_i64_extremes_without_overflow() {
        let mut s = Solver::new();
        let x = LinExpr::var(s.fresh_int());
        s.assert(BoolExpr::ge(&x, &int(i64::MIN)));
        s.assert(BoolExpr::le(&x, &int(i64::MAX)));
        s.assert(BoolExpr::neq_lin(&x, &int(i64::MAX)));
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT for x != i64::MAX") };
        assert_ne!(m.ints[0], i64::MAX);

        let mut s = Solver::new();
        let y = LinExpr::var(s.fresh_int());
        s.assert(BoolExpr::ge(&y, &int(i64::MIN)));
        s.assert(BoolExpr::lt(&y, &int(i64::MIN)));
        assert!(matches!(s.check_sat(), SatResult::Unsat));
    }

    #[test]
    fn prefer_value_supports_i64_min_and_pop_guards_stale_vars() {
        let _guard = lock_builtin();
        let mut s = Solver::new();
        let x = s.fresh_int();
        s.assert(BoolExpr::ge(&LinExpr::var(x), &int(i64::MIN)));
        s.assert(BoolExpr::le(&LinExpr::var(x), &int(0)));
        s.prefer_value(x, i64::MIN);
        let SatResult::Sat(m) = s.check_sat() else { panic!("expected SAT") };
        assert_eq!(m.ints[x], i64::MIN);

        let mut s = Solver::new();
        s.push();
        let stale_b = s.fresh_bool();
        let stale_i = s.fresh_int();
        s.pop();
        s.assert(BoolExpr::Var(stale_b));
        s.assert(BoolExpr::eq_lin(&LinExpr::var(stale_i), &int(42)));
        let next_b = s.fresh_bool();
        let next_i = s.fresh_int();
        assert!(next_b > stale_b && next_i > stale_i);
        s.assert(BoolExpr::not(BoolExpr::Var(next_b)));
        s.assert(BoolExpr::eq_lin(&LinExpr::var(next_i), &int(-7)));
        let SatResult::Sat(m) = s.check_sat() else { panic!("stale vars must not panic") };
        assert!(m.bools[stale_b] && !m.bools[next_b]);
        assert_eq!(m.ints[stale_i], 42);
        assert_eq!(m.ints[next_i], -7);
    }
}

