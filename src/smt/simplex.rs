use std::collections::{BTreeSet, HashMap, VecDeque};

use super::rat::{Overflow, Rat};

/// Linear inequality: `sum(coeff_i * x_i) <= rhs`. The rhs is the negated (or shifted) constant
/// of an i64 LinExpr, so it needs a little more than i64 range (e.g. `-i64::MIN`).
#[derive(Debug, Clone)]
pub struct LinConstraint {
    pub terms: Vec<(usize, i64)>,
    pub rhs: i128,
}

/// Outcome of a rational (LRA) feasibility check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LraResult {
    Feasible,
    Infeasible,
    /// Pivot limit hit or arithmetic overflow: no answer either way.
    Unknown,
}

/// Outcome of an integer (LIA) feasibility check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiaResult {
    Sat(Vec<i64>),
    Unsat,
    /// Search budget exhausted or arithmetic overflow: no answer either way.
    Unknown,
}

/// Simplex pivots per LRA check. Bland's rule terminates, so this is only a safety net.
const MAX_PIVOTS: usize = 10_000;
/// Branch-and-bound nodes (each one an LRA check) per LIA check.
const MAX_BRANCH_NODES: usize = 2_000;

#[derive(Clone)]
struct Tableau {
    num_orig_vars: usize,
    total_vars: usize,
    /// `is_basic[v]` is true if `v` is currently a basic (row) variable.
    is_basic: Vec<bool>,
    /// `rows[b]` holds `(non_basic_var, coeff)` for each basic variable `b`.
    rows: Vec<Vec<(usize, Rat)>>,
    val: Vec<Rat>,
    lower: Vec<Option<Rat>>,
    upper: Vec<Option<Rat>>,
    /// Index of the input constraint that set each bound (for infeasibility explanations);
    /// `None` for bounds added by branch-and-bound.
    lower_origin: Vec<Option<usize>>,
    upper_origin: Vec<Option<usize>>,
    /// After `check_lra` answered Infeasible: the basic variable whose row cannot reach its
    /// bound, and whether that bound is its lower one.
    stuck_row: Option<(usize, bool)>,
    /// Every basic variable outside its bounds is in here (and maybe others): the ones whose
    /// value or bounds changed since `check_lra` last saw them within bounds.
    maybe_violated: BTreeSet<usize>,
}

/// Result of building a tableau: contradictory bounds are already an explanation.
enum Built {
    Tableau(Tableau),
    /// Indices of input constraints that are infeasible together.
    Contradiction(Vec<usize>),
}

/// Tightens `bound` to `candidate` when it is stricter (`stricter(candidate, old)`), recording
/// the constraint it came from.
fn tighten_bound(
    bound: &mut Option<Rat>,
    origin: &mut Option<usize>,
    candidate: Rat,
    from: usize,
    stricter: impl Fn(Rat, Rat) -> bool,
) {
    if bound.is_none_or(|old| stricter(candidate, old)) {
        *bound = Some(candidate);
        *origin = Some(from);
    }
}

impl Tableau {
    /// Builds the tableau, or reports which constraints' bounds alone are contradictory.
    fn from_constraints(num_vars: usize, constraints: &[LinConstraint]) -> Result<Built, Overflow> {
        let mut lower: Vec<Option<Rat>> = vec![None; num_vars];
        let mut upper: Vec<Option<Rat>> = vec![None; num_vars];
        let mut lower_origin: Vec<Option<usize>> = vec![None; num_vars];
        let mut upper_origin: Vec<Option<usize>> = vec![None; num_vars];

        // Group multi-term constraints by canonical LHS so `e <= c` and `-e <= d` share one slack.
        let mut slack_map: HashMap<Vec<(usize, i64)>, usize> = HashMap::new();
        let mut slack_terms: Vec<Vec<(usize, i64)>> = Vec::new();
        let mut slack_lower: Vec<Option<Rat>> = Vec::new();
        let mut slack_upper: Vec<Option<Rat>> = Vec::new();
        let mut slack_lower_origin: Vec<Option<usize>> = Vec::new();
        let mut slack_upper_origin: Vec<Option<usize>> = Vec::new();
        let contradiction = |lower: Option<usize>, upper: Option<usize>| {
            let mut core: Vec<usize> = lower.into_iter().chain(upper).collect();
            core.sort_unstable();
            Built::Contradiction(core)
        };

        for (index, c) in constraints.iter().enumerate() {
            if c.terms.is_empty() {
                if 0 > c.rhs {
                    return Ok(Built::Contradiction(vec![index])); // 0 <= negative
                }
                continue;
            }
            if c.terms.len() == 1 {
                let (var, coeff) = c.terms[0];
                let bound = Rat::new(c.rhs, coeff as i128)?;
                if coeff > 0 {
                    tighten_bound(&mut upper[var], &mut upper_origin[var], bound, index, |new, old| new < old);
                } else {
                    // coeff < 0: coeff * x <= rhs  <=>  x >= rhs / coeff
                    tighten_bound(&mut lower[var], &mut lower_origin[var], bound, index, |new, old| new > old);
                }
                if let (Some(lo), Some(hi)) = (lower[var], upper[var]) {
                    if lo > hi {
                        return Ok(contradiction(lower_origin[var], upper_origin[var]));
                    }
                }
                continue;
            }

            // Canonicalize sign by making the first coefficient positive.
            let flip = c.terms[0].1 < 0;
            let key: Vec<(usize, i64)> = if flip {
                c.terms.iter().map(|&(v, k)| (v, -k)).collect()
            } else {
                c.terms.clone()
            };

            let s_idx = if let Some(&idx) = slack_map.get(&key) {
                idx
            } else {
                let idx = slack_terms.len();
                slack_map.insert(key.clone(), idx);
                slack_terms.push(key);
                slack_lower.push(None);
                slack_upper.push(None);
                slack_lower_origin.push(None);
                slack_upper_origin.push(None);
                idx
            };

            if flip {
                // -s <= rhs  <=>  s >= -rhs
                let bound = -Rat::new(c.rhs, 1)?;
                tighten_bound(&mut slack_lower[s_idx], &mut slack_lower_origin[s_idx], bound, index, |new, old| new > old);
            } else {
                let bound = Rat::new(c.rhs, 1)?;
                tighten_bound(&mut slack_upper[s_idx], &mut slack_upper_origin[s_idx], bound, index, |new, old| new < old);
            }
            if let (Some(lo), Some(hi)) = (slack_lower[s_idx], slack_upper[s_idx]) {
                if lo > hi {
                    return Ok(contradiction(slack_lower_origin[s_idx], slack_upper_origin[s_idx]));
                }
            }
        }

        let num_slacks = slack_terms.len();
        let total_vars = num_vars + num_slacks;
        let mut is_basic = vec![false; total_vars];
        let mut rows = vec![Vec::new(); total_vars];
        let mut val = vec![Rat::ZERO; total_vars];

        lower.extend(slack_lower);
        upper.extend(slack_upper);
        lower_origin.extend(slack_lower_origin);
        upper_origin.extend(slack_upper_origin);

        // Initialize non-basic original variables inside their bounds (prefer 0 when valid).
        for v in 0..num_vars {
            let mut x = Rat::ZERO;
            if let Some(lo) = lower[v] {
                x = x.max(lo);
            }
            if let Some(hi) = upper[v] {
                x = x.min(hi);
            }
            val[v] = x;
        }

        // Build basic rows for slack variables and compute their initial values.
        for (i, terms) in slack_terms.into_iter().enumerate() {
            let b = num_vars + i;
            is_basic[b] = true;
            let mut sum = Rat::ZERO;
            let mut row = Vec::with_capacity(terms.len());
            for (v, k) in terms {
                let rk = Rat::new(k as i128, 1)?;
                sum = sum.checked_add(rk.checked_mul(val[v])?)?;
                row.push((v, rk));
            }
            rows[b] = row;
            val[b] = sum;
        }

        Ok(Built::Tableau(Self {
            num_orig_vars: num_vars,
            total_vars,
            is_basic,
            rows,
            val,
            lower,
            upper,
            lower_origin,
            upper_origin,
            stuck_row: None,
            maybe_violated: (num_vars..total_vars).collect(),
        }))
    }

    /// Dutertre–de Moura Simplex with Bland's rule (guaranteed termination, no cycling).
    /// Every iteration (one pivot, or the final feasibility scan) consumes one unit of `work`.
    fn check_lra(&mut self, work: &mut usize) -> LraResult {
        for _ in 0..MAX_PIVOTS {
            if *work == 0 || super::cancellation::should_stop_at(*work) {
                *work = 0;
                return LraResult::Unknown;
            }
            *work -= 1;
            // Find smallest-index basic variable violating a bound (`maybe_violated` holds
            // all of them); the ones found within bounds leave the set.
            let mut violating: Option<(usize, bool, Rat)> = None; // (basic_var, is_below_lower, target)
            let mut fine = Vec::new();
            for &b in &self.maybe_violated {
                if self.is_basic[b] {
                    if let Some(lo) = self.lower[b] {
                        if self.val[b] < lo {
                            violating = Some((b, true, lo));
                            break;
                        }
                    }
                    if let Some(hi) = self.upper[b] {
                        if self.val[b] > hi {
                            violating = Some((b, false, hi));
                            break;
                        }
                    }
                }
                fine.push(b);
            }
            for b in fine {
                self.maybe_violated.remove(&b);
            }

            let Some((b, below_lower, target)) = violating else {
                return LraResult::Feasible;
            };

            // Bland's rule: find smallest-index non-basic variable in row `b` that can move `b` toward `target`.
            let mut chosen: Option<(usize, Rat)> = None;
            for &(n, coeff) in &self.rows[b] {
                let can_increase = self.upper[n].map_or(true, |hi| self.val[n] < hi);
                let can_decrease = self.lower[n].map_or(true, |lo| self.val[n] > lo);
                let can_move = if below_lower {
                    (coeff.is_pos() && can_increase) || (coeff.is_neg() && can_decrease)
                } else {
                    (coeff.is_neg() && can_increase) || (coeff.is_pos() && can_decrease)
                };
                if can_move && chosen.map_or(true, |(best_n, _)| n < best_n) {
                    chosen = Some((n, coeff));
                }
            }

            let Some((n, coeff)) = chosen else {
                self.stuck_row = Some((b, below_lower));
                return LraResult::Infeasible;
            };

            if self.pivot_and_update(b, n, coeff, target).is_err() {
                return LraResult::Unknown;
            }
        }
        LraResult::Unknown
    }

    /// After `check_lra` answered Infeasible: input constraints that are infeasible together
    /// (a Farkas certificate). The stuck row `b = sum(a_n * n)` must reach a bound of `b`, but
    /// every `n` already sits at the bound that limits `b` in that direction, so `b`'s bound
    /// and those bounds of the `n` contradict the row, which is a consequence of the slack
    /// definitions alone. `None` if a bound came from branch-and-bound.
    fn infeasibility_explanation(&self) -> Option<Vec<usize>> {
        let (b, below_lower) = self.stuck_row?;
        let mut core = vec![if below_lower { self.lower_origin[b] } else { self.upper_origin[b] }?];
        for &(n, coeff) in &self.rows[b] {
            // Raising `b` needs `n` up when `coeff > 0` (blocked by its upper bound) and down
            // when `coeff < 0` (blocked by its lower bound); lowering `b` the other way round.
            let blocked_by_upper = coeff.is_pos() == below_lower;
            core.push(if blocked_by_upper { self.upper_origin[n] } else { self.lower_origin[n] }?);
        }
        core.sort_unstable();
        core.dedup();
        Some(core)
    }

    fn pivot_and_update(&mut self, b: usize, n: usize, a_bn: Rat, target_b: Rat) -> Result<(), Overflow> {
        let theta = target_b.checked_sub(self.val[b])?.checked_div(a_bn)?;
        self.val[b] = target_b;
        self.val[n] = self.val[n].checked_add(theta)?;

        // Solve row `b` for `n`: n = (1/a_bn) * b + sum_{j != n} (-a_bj / a_bn) * j
        let inv = Rat::ONE.checked_div(a_bn)?;
        let old_row_b = std::mem::take(&mut self.rows[b]);
        let mut new_row_n = Vec::with_capacity(old_row_b.len());
        new_row_n.push((b, inv));
        for &(j, c) in &old_row_b {
            if j != n {
                new_row_n.push((j, -c.checked_mul(inv)?));
            }
        }
        new_row_n.sort_unstable_by_key(|&(v, _)| v);

        // Substitute `n` in every other basic row `r` and update `val[r]`.
        for r in 0..self.total_vars {
            if !self.is_basic[r] || r == b {
                continue;
            }
            let Some(pos) = self.rows[r].iter().position(|&(v, _)| v == n) else {
                continue;
            };
            let a_rn = self.rows[r][pos].1;
            self.val[r] = self.val[r].checked_add(a_rn.checked_mul(theta)?)?;
            self.maybe_violated.insert(r);

            // Remove `n` from row `r`, then add `a_rn * new_row_n`.
            self.rows[r].swap_remove(pos);
            for &(j, c_nj) in &new_row_n {
                let delta = a_rn.checked_mul(c_nj)?;
                if let Some(entry) = self.rows[r].iter_mut().find(|(v, _)| *v == j) {
                    entry.1 = entry.1.checked_add(delta)?;
                } else {
                    self.rows[r].push((j, delta));
                }
            }
            self.rows[r].retain(|&(_, c)| !c.is_zero());
        }

        self.is_basic[b] = false;
        self.is_basic[n] = true;
        self.rows[n] = new_row_n;
        self.maybe_violated.insert(n);
        Ok(())
    }

    /// Adds `var <= hi`; `Ok(false)` means the bounds of `var` became contradictory.
    fn tighten_upper(&mut self, var: usize, hi: Rat) -> Result<bool, Overflow> {
        let hi = self.upper[var].map_or(hi, |old| old.min(hi));
        self.upper[var] = Some(hi);
        if self.lower[var].is_some_and(|lo| lo > hi) {
            return Ok(false);
        }
        if !self.is_basic[var] && self.val[var] > hi {
            self.update_non_basic(var, hi)?;
        }
        self.maybe_violated.insert(var);
        Ok(true)
    }

    /// Adds `var >= lo`; `Ok(false)` means the bounds of `var` became contradictory.
    fn tighten_lower(&mut self, var: usize, lo: Rat) -> Result<bool, Overflow> {
        let lo = self.lower[var].map_or(lo, |old| old.max(lo));
        self.lower[var] = Some(lo);
        if self.upper[var].is_some_and(|hi| lo > hi) {
            return Ok(false);
        }
        if !self.is_basic[var] && self.val[var] < lo {
            self.update_non_basic(var, lo)?;
        }
        self.maybe_violated.insert(var);
        Ok(true)
    }

    fn update_non_basic(&mut self, n: usize, new_val: Rat) -> Result<(), Overflow> {
        let delta = new_val.checked_sub(self.val[n])?;
        self.val[n] = new_val;
        for r in 0..self.total_vars {
            if !self.is_basic[r] {
                continue;
            }
            if let Some(&(_, coeff)) = self.rows[r].iter().find(|&&(v, _)| v == n) {
                self.val[r] = self.val[r].checked_add(coeff.checked_mul(delta)?)?;
                self.maybe_violated.insert(r);
            }
        }
        Ok(())
    }

    /// Branch-and-bound over original integer variables, explored breadth-first so an
    /// unbounded variable cannot drag the search down one infinite branch.
    /// Returns the integer values of the original variables.
    /// Simplex pivots of every node are charged to `work`; an exhausted budget gives up.
    fn branch_and_bound(self, work: &mut usize) -> Result<Option<Vec<i128>>, Unknown> {
        let mut queue = VecDeque::from([self]);
        let mut incomplete = false;
        for _ in 0..MAX_BRANCH_NODES {
            let Some(mut node) = queue.pop_front() else {
                return if incomplete { Err(Unknown) } else { Ok(None) };
            };
            match node.check_lra(work) {
                LraResult::Infeasible => continue,
                LraResult::Unknown => {
                    incomplete = true;
                    continue;
                }
                LraResult::Feasible => {}
            }

            let fractional = (0..node.num_orig_vars).find(|&v| !node.val[v].is_int());
            let Some(v) = fractional else {
                return Ok(Some((0..node.num_orig_vars).map(|i| node.val[i].num).collect()));
            };

            // Split on `v <= floor` / `v >= floor + 1`; overflowing bounds make the search incomplete.
            let floor = node.val[v].floor();
            let mut below = node.clone();
            match Rat::new(floor, 1).and_then(|hi| below.tighten_upper(v, hi)) {
                Ok(true) => queue.push_back(below),
                Ok(false) => {}
                Err(Overflow) => incomplete = true,
            }
            let mut above = node;
            let above_bound = floor.checked_add(1).ok_or(Overflow).and_then(|lo| Rat::new(lo, 1));
            match above_bound.and_then(|lo| above.tighten_lower(v, lo)) {
                Ok(true) => queue.push_back(above),
                Ok(false) => {}
                Err(Overflow) => incomplete = true,
            }
        }
        if queue.is_empty() && !incomplete { Ok(None) } else { Err(Unknown) }
    }
}

/// Marker for "the search gave up" inside the LIA pipeline.
struct Unknown;

impl From<Overflow> for Unknown {
    fn from(_: Overflow) -> Self {
        Unknown
    }
}

/// Rational feasibility check without a work budget.
#[allow(dead_code)] // The solver uses `check_lra_within`; kept as the standalone entry point.
pub fn check_lra(num_vars: usize, constraints: &[LinConstraint]) -> LraResult {
    let mut unlimited_work = usize::MAX;
    check_lra_within(num_vars, constraints, &mut unlimited_work)
}

/// Rational feasibility check (used for pruning partial boolean assignments), charging its
/// simplex pivots to a caller-owned work budget so a solver can bound the total work.
pub fn check_lra_within(num_vars: usize, constraints: &[LinConstraint], work: &mut usize) -> LraResult {
    match explain_lra_within(num_vars, constraints, work) {
        LraExplained::Feasible => LraResult::Feasible,
        LraExplained::Infeasible(_) => LraResult::Infeasible,
        LraExplained::Unknown => LraResult::Unknown,
    }
}

/// Outcome of `explain_lra_within`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LraExplained {
    Feasible,
    /// Indices (ascending) of a subset of the input constraints that is already infeasible.
    /// Usually small, but not necessarily minimal.
    Infeasible(Vec<usize>),
    Unknown,
}

/// `check_lra_within` that also explains infeasibility, so a caller can learn a small lemma
/// without re-checking subsets.
pub fn explain_lra_within(num_vars: usize, constraints: &[LinConstraint], work: &mut usize) -> LraExplained {
    match Tableau::from_constraints(num_vars, constraints) {
        Ok(Built::Tableau(mut tab)) => match tab.check_lra(work) {
            LraResult::Feasible => LraExplained::Feasible,
            LraResult::Unknown => LraExplained::Unknown,
            LraResult::Infeasible => {
                let core = tab.infeasibility_explanation();
                debug_assert!(core.is_some(), "input bounds always have an origin");
                LraExplained::Infeasible(core.unwrap_or_else(|| (0..constraints.len()).collect()))
            }
        },
        Ok(Built::Contradiction(core)) => LraExplained::Infeasible(core),
        Err(Overflow) => LraExplained::Unknown,
    }
}

/// Exact integer feasibility check returning a concrete integer assignment.
#[allow(dead_code)] // The solver uses `check_lia_within`; kept as the standalone entry point.
pub fn check_lia(num_vars: usize, constraints: &[LinConstraint]) -> LiaResult {
    let mut unlimited_work = usize::MAX;
    check_lia_within(num_vars, constraints, &mut unlimited_work)
}

/// `check_lia` charging the simplex pivots of all its branch-and-bound nodes to a caller-owned
/// work budget (on top of the per-call `MAX_BRANCH_NODES` limit).
pub fn check_lia_within(num_vars: usize, constraints: &[LinConstraint], work: &mut usize) -> LiaResult {
    match solve_lia(num_vars, constraints, work) {
        Ok(Some(model)) => LiaResult::Sat(model),
        Ok(None) => LiaResult::Unsat,
        Err(Unknown) => LiaResult::Unknown,
    }
}

fn solve_lia(num_vars: usize, constraints: &[LinConstraint], work: &mut usize) -> Result<Option<Vec<i64>>, Unknown> {
    let Some((equalities, inequalities)) = split_equalities(constraints)? else {
        return Ok(None);
    };
    let Some(reduced) = eliminate_equalities(num_vars, equalities, inequalities)? else {
        return Ok(None);
    };

    let tableau_constraints: Vec<LinConstraint> = reduced.inequalities.iter().map(tighten).collect();
    let Built::Tableau(tableau) = Tableau::from_constraints(reduced.num_vars, &tableau_constraints)? else {
        return Ok(None);
    };
    let Some(mut values) = tableau.branch_and_bound(work)? else {
        return Ok(None);
    };

    // Recover eliminated variables; later definitions only use variables still free at that time.
    for (var, definition) in reduced.definitions.iter().rev() {
        values[*var] = eval_affine(definition, &values)?;
    }
    let model = values[..num_vars]
        .iter()
        .map(|&v| i64::try_from(v).map_err(|_| Unknown))
        .collect::<Result<Vec<i64>, Unknown>>()?;
    Ok(Some(model))
}

/// Integer-sound tightening: `sum(g*a_i*x_i) <= rhs`  =>  `sum(a_i*x_i) <= floor(rhs / g)`.
fn tighten(c: &LinConstraint) -> LinConstraint {
    let g = c.terms.iter().fold(0i128, |g, &(_, k)| gcd(g, k as i128));
    if g <= 1 {
        return c.clone();
    }
    LinConstraint {
        terms: c.terms.iter().map(|&(v, k)| (v, (k as i128 / g) as i64)).collect(),
        rhs: c.rhs.div_euclid(g),
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Linear form `sum(coeff_i * x_i) + constant` with an `i128` constant so bounds near `i64::MIN`
/// and `i64::MAX` (`rhs` in `i128`) are never narrowed through `i64` during equality elimination.
#[derive(Clone)]
struct Affine {
    terms: Vec<(usize, i64)>,
    constant: i128,
}

impl Affine {
    fn normalize(mut self) -> Result<Self, Overflow> {
        self.terms.sort_unstable_by_key(|&(v, _)| v);
        let mut merged: Vec<(usize, i64)> = Vec::with_capacity(self.terms.len());
        for (v, c) in self.terms {
            if let Some(last) = merged.last_mut() {
                if last.0 == v {
                    last.1 = last.1.checked_add(c).ok_or(Overflow)?;
                    continue;
                }
            }
            merged.push((v, c));
        }
        merged.retain(|&(_, c)| c != 0);
        if merged.iter().any(|&(_, c)| c == i64::MIN) {
            return Err(Overflow);
        }
        self.terms = merged;
        if self.constant == i128::MIN {
            return Err(Overflow);
        }
        Ok(self)
    }

    fn scale(&self, k: i64) -> Result<Self, Overflow> {
        if k == 0 {
            return Ok(Self { terms: Vec::new(), constant: 0 });
        }
        let terms: Option<Vec<(usize, i64)>> =
            self.terms.iter().map(|&(v, c)| c.checked_mul(k).map(|ck| (v, ck))).collect();
        let constant = self.constant.checked_mul(k as i128).ok_or(Overflow)?;
        Self { terms: terms.ok_or(Overflow)?, constant }.normalize()
    }

    fn add(&self, other: &Self) -> Result<Self, Overflow> {
        let constant = self.constant.checked_add(other.constant).ok_or(Overflow)?;
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&other.terms);
        Self { terms, constant }.normalize()
    }

    fn without_var(&self, var: usize) -> Self {
        Self {
            terms: self.terms.iter().copied().filter(|&(v, _)| v != var).collect(),
            constant: self.constant,
        }
    }
}

/// Splits constraints into equalities `e == 0` (an upper and lower bound on the same linear
/// form that meet) and remaining inequalities `terms <= rhs`. `Ok(None)` means two bounds conflict.
fn split_equalities(constraints: &[LinConstraint]) -> Result<Option<(Vec<Affine>, Vec<LinConstraint>)>, Overflow> {
    // Bounds per canonical form (first coefficient positive): `lower <= form <= upper`.
    let mut bounds: HashMap<Vec<(usize, i64)>, (Option<i128>, Option<i128>)> = HashMap::new();
    let mut order: Vec<Vec<(usize, i64)>> = Vec::new();
    for c in constraints {
        let c = tighten(c);
        if c.rhs == i128::MIN {
            return Err(Overflow);
        }
        if c.terms.is_empty() {
            if c.rhs < 0 {
                return Ok(None);
            }
            continue;
        }
        let flip = c.terms[0].1 < 0;
        // Flipping never overflows: coefficients are never i64::MIN (LinExpr invariant).
        let form: Vec<(usize, i64)> = c.terms.iter().map(|&(v, k)| (v, if flip { -k } else { k })).collect();
        let entry = bounds.entry(form.clone()).or_insert_with(|| {
            order.push(form);
            (None, None)
        });
        if flip {
            // -form <= rhs  <=>  form >= -rhs
            let lo = c.rhs.checked_neg().ok_or(Overflow)?;
            entry.0 = Some(entry.0.map_or(lo, |old| old.max(lo)));
        } else {
            entry.1 = Some(entry.1.map_or(c.rhs, |old| old.min(c.rhs)));
        }
    }

    let mut equalities = Vec::new();
    let mut inequalities = Vec::new();
    for form in order {
        let (lower, upper) = bounds[&form];
        let negated_form: Vec<(usize, i64)> = form.iter().map(|&(v, k)| (v, -k)).collect();
        match (lower, upper) {
            (Some(lo), Some(hi)) if lo > hi => return Ok(None),
            (Some(lo), Some(hi)) if lo == hi => {
                let neg_lo = lo.checked_neg().ok_or(Overflow)?;
                equalities.push(Affine { terms: form, constant: neg_lo }.normalize()?);
            }
            _ => {
                if let Some(hi) = upper {
                    inequalities.push(LinConstraint { terms: form, rhs: hi }); // form <= hi
                }
                if let Some(lo) = lower {
                    let neg_lo = lo.checked_neg().ok_or(Overflow)?;
                    inequalities.push(LinConstraint { terms: negated_form, rhs: neg_lo }); // -form <= -lo
                }
            }
        }
    }
    Ok(Some((equalities, inequalities)))
}

/// Integer problem after equality elimination.
struct ReducedProblem {
    /// Original variables plus the fresh ones introduced while eliminating.
    num_vars: usize,
    /// `var := affine form`, in elimination order.
    definitions: Vec<(usize, Affine)>,
    /// Remaining constraints `terms <= rhs`.
    inequalities: Vec<LinConstraint>,
}

/// Removes all equalities by integer substitution, so branch-and-bound never has to hunt
/// for points on a thin lattice (e.g. `9973x - 10007y == 1`). Each step solves an equality
/// for its smallest-coefficient variable `x_k`; when that coefficient is not ±1 it instead
/// substitutes `x_k = t - sum(q_i x_i)`, which keeps integrality and shrinks the other
/// coefficients to remainders mod `a_k` (Euclid's algorithm). `Ok(None)` means infeasible.
fn eliminate_equalities(
    num_orig_vars: usize,
    mut equalities: Vec<Affine>,
    mut inequalities: Vec<LinConstraint>,
) -> Result<Option<ReducedProblem>, Overflow> {
    let mut num_vars = num_orig_vars;
    let mut definitions = Vec::new();
    while let Some(equality) = equalities.pop() {
        if equality.terms.is_empty() {
            if equality.constant != 0 {
                return Ok(None);
            }
            continue;
        }
        let g = equality.terms.iter().fold(0i128, |g, &(_, k)| gcd(g, k as i128));
        if equality.constant % g != 0 {
            return Ok(None); // No integer solution: gcd of coefficients does not divide the constant.
        }
        let equality = Affine {
            terms: equality.terms.iter().map(|&(v, k)| (v, (k as i128 / g) as i64)).collect(),
            constant: equality.constant / g,
        };

        let &(var, coeff) = equality.terms.iter().min_by_key(|&&(_, k)| k.unsigned_abs()).unwrap();
        let definition = if coeff.unsigned_abs() == 1 {
            // coeff*x + rest == 0  =>  x = -coeff * rest  (coeff is ±1)
            equality.without_var(var).scale(-coeff)?
        } else {
            // x = t - sum(q_i * x_i) - q_c, with q = floor(a / coeff), leaves remainders < |coeff|.
            let fresh = num_vars;
            num_vars += 1;
            let mut terms = vec![(fresh, 1)];
            for &(v, k) in &equality.terms {
                if v != var {
                    let q = k.checked_div_euclid(coeff).ok_or(Overflow)?.checked_neg().ok_or(Overflow)?;
                    terms.push((v, q));
                }
            }
            let constant = equality
                .constant
                .checked_div_euclid(coeff as i128)
                .ok_or(Overflow)?
                .checked_neg()
                .ok_or(Overflow)?;
            let definition = Affine { terms, constant }.normalize()?;
            equalities.push(substitute_affine(&equality, var, &definition)?);
            definition
        };

        for e in &mut equalities {
            *e = substitute_affine(e, var, &definition)?;
        }
        for c in &mut inequalities {
            *c = substitute_constraint(c, var, &definition)?;
        }
        definitions.push((var, definition));
    }
    Ok(Some(ReducedProblem { num_vars, definitions, inequalities }))
}

/// Replaces `var` in `e` by `definition`.
fn substitute_affine(e: &Affine, var: usize, definition: &Affine) -> Result<Affine, Overflow> {
    match e.terms.iter().find(|&&(v, _)| v == var) {
        Some(&(_, coeff)) => e.without_var(var).add(&definition.scale(coeff)?),
        None => Ok(e.clone()),
    }
}

/// Replaces `var` in `c` (`terms <= rhs`) by `definition` (`sum + constant`).
fn substitute_constraint(c: &LinConstraint, var: usize, definition: &Affine) -> Result<LinConstraint, Overflow> {
    let Some(&(_, coeff)) = c.terms.iter().find(|&&(v, _)| v == var) else {
        return Ok(c.clone());
    };
    let scaled = definition.scale(coeff)?;
    let mut terms: Vec<(usize, i64)> = c.terms.iter().copied().filter(|&(v, _)| v != var).collect();
    terms.extend_from_slice(&scaled.terms);
    let normalized = Affine { terms, constant: 0 }.normalize()?;
    let rhs = c.rhs.checked_sub(scaled.constant).ok_or(Overflow)?;
    if rhs == i128::MIN {
        return Err(Overflow);
    }
    Ok(LinConstraint { terms: normalized.terms, rhs })
}

fn eval_affine(e: &Affine, values: &[i128]) -> Result<i128, Overflow> {
    let mut sum = e.constant;
    for &(v, k) in &e.terms {
        let term = (k as i128).checked_mul(values[v]).ok_or(Overflow)?;
        sum = sum.checked_add(term).ok_or(Overflow)?;
    }
    Ok(sum)
}

/// How asserting one constraint changes the incremental tableau: a bound on one variable (an
/// original one, or the slack of a multi-term form).
#[derive(Debug, Clone, Copy)]
pub enum BoundSpec {
    /// The constraint has no variables and holds (`0 <= rhs`) or not.
    Constant(bool),
    Bound { var: usize, upper: bool, value: Rat },
}

/// LRA feasibility of a changing set of constraints drawn from a fixed pool (the theory atoms
/// of one query), as in Dutertre and de Moura's DPLL(T) simplex: the tableau holds one slack
/// per distinct multi-term form of the pool, and asserting a constraint only tightens a bound.
/// Checks warm-start from the previous basis, and retracting bounds (backtracking) keeps the
/// current assignment valid, so each check typically costs a few pivots instead of rebuilding
/// the whole tableau.
///
/// Bounds carry a caller-chosen origin id, which infeasibility explanations report.
/// After an arithmetic overflow the tableau may be half-updated: it reports itself `broken`,
/// and the caller must stop using it.
pub struct IncrementalLra {
    tableau: Tableau,
    /// Old bound values to restore on `backtrack`, newest last.
    undo: Vec<BoundUndo>,
    /// Non-basic variables whose new bound their value may violate; `check` moves them all
    /// into bounds in one pass over the rows (asserting a query's facts one by one would
    /// otherwise pass over every row per fact).
    pending_moves: Vec<usize>,
    broken: bool,
}

struct BoundUndo {
    var: usize,
    upper: bool,
    old: Option<Rat>,
    old_origin: Option<usize>,
}

impl IncrementalLra {
    /// A tableau over `num_vars` original variables and the slacks the `pool` needs, with no
    /// bounds asserted, plus how to assert each pool constraint.
    pub fn new(num_vars: usize, pool: &[&LinConstraint]) -> Result<(Self, Vec<BoundSpec>), Overflow> {
        let mut slack_of: HashMap<Vec<(usize, i64)>, usize> = HashMap::new();
        let mut slack_terms: Vec<Vec<(usize, i64)>> = Vec::new();
        let mut specs = Vec::with_capacity(pool.len());
        for c in pool {
            let spec = match c.terms.as_slice() {
                [] => BoundSpec::Constant(c.rhs >= 0),
                &[(var, coeff)] => BoundSpec::Bound { var, upper: coeff > 0, value: Rat::new(c.rhs, coeff as i128)? },
                terms => {
                    // Same canonical form as `from_constraints`: first coefficient positive.
                    let flip = terms[0].1 < 0;
                    let key: Vec<(usize, i64)> = if flip { terms.iter().map(|&(v, k)| (v, -k)).collect() } else { terms.to_vec() };
                    let slack = *slack_of.entry(key.clone()).or_insert_with(|| {
                        slack_terms.push(key);
                        num_vars + slack_terms.len() - 1
                    });
                    let rhs = Rat::new(c.rhs, 1)?;
                    // `-s <= rhs` is `s >= -rhs`.
                    if flip {
                        BoundSpec::Bound { var: slack, upper: false, value: -rhs }
                    } else {
                        BoundSpec::Bound { var: slack, upper: true, value: rhs }
                    }
                }
            };
            specs.push(spec);
        }

        let total_vars = num_vars + slack_terms.len();
        let mut is_basic = vec![false; total_vars];
        let mut rows = vec![Vec::new(); total_vars];
        for (i, terms) in slack_terms.into_iter().enumerate() {
            is_basic[num_vars + i] = true;
            rows[num_vars + i] = terms.into_iter().map(|(v, k)| Ok((v, Rat::new(k as i128, 1)?))).collect::<Result<_, Overflow>>()?;
        }
        let tableau = Tableau {
            num_orig_vars: num_vars,
            total_vars,
            is_basic,
            rows,
            val: vec![Rat::ZERO; total_vars], // all zero: consistent with every row
            lower: vec![None; total_vars],
            upper: vec![None; total_vars],
            lower_origin: vec![None; total_vars],
            upper_origin: vec![None; total_vars],
            stuck_row: None,
            maybe_violated: BTreeSet::new(), // no bounds yet
        };
        Ok((Self { tableau, undo: Vec::new(), pending_moves: Vec::new(), broken: false }, specs))
    }

    pub fn broken(&self) -> bool {
        self.broken
    }

    /// Position to `backtrack` to.
    pub fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    /// Retracts every bound asserted since `checkpoint`. The assignment stays valid: it
    /// satisfies every row, and non-basic values stay within the (looser) bounds.
    pub fn backtrack(&mut self, checkpoint: usize) {
        while self.undo.len() > checkpoint {
            let undo = self.undo.pop().expect("non-empty");
            let t = &mut self.tableau;
            if undo.upper {
                t.upper[undo.var] = undo.old;
                t.upper_origin[undo.var] = undo.old_origin;
            } else {
                t.lower[undo.var] = undo.old;
                t.lower_origin[undo.var] = undo.old_origin;
            }
        }
    }

    /// Asserts one pool constraint. Returns the origins of an immediate contradiction with an
    /// opposite bound (or `[origin]` for a false constant constraint), without any pivoting.
    pub fn assert(&mut self, spec: BoundSpec, origin: usize) -> Option<Vec<usize>> {
        let (var, upper, value) = match spec {
            BoundSpec::Constant(true) => return None,
            BoundSpec::Constant(false) => return Some(vec![origin]),
            BoundSpec::Bound { var, upper, value } => (var, upper, value),
        };
        let t = &mut self.tableau;
        let (bound, bound_origin) = if upper { (&mut t.upper[var], &mut t.upper_origin[var]) } else { (&mut t.lower[var], &mut t.lower_origin[var]) };
        let tighter = bound.is_none_or(|old| if upper { value < old } else { value > old });
        if !tighter {
            return None;
        }
        self.undo.push(BoundUndo { var, upper, old: *bound, old_origin: *bound_origin });
        *bound = Some(value);
        *bound_origin = Some(origin);
        t.maybe_violated.insert(var);

        let (lower, upper_bound) = (t.lower[var], t.upper[var]);
        if let (Some(lo), Some(hi)) = (lower, upper_bound) {
            if lo > hi {
                let mut core = vec![t.lower_origin[var].expect("asserted"), t.upper_origin[var].expect("asserted")];
                core.sort_unstable();
                return Some(core);
            }
        }
        // A non-basic variable must be within its bounds when `check` pivots; basic ones are
        // what the pivoting fixes.
        if !t.is_basic[var] && (if upper { t.val[var] > value } else { t.val[var] < value }) {
            self.pending_moves.push(var);
        }
        None
    }

    /// Moves the non-basic variables of `pending_moves` into their current bounds and updates
    /// every basic variable once for all of them.
    fn move_pending_into_bounds(&mut self) -> Result<(), Overflow> {
        let t = &mut self.tableau;
        let mut delta: Vec<Option<Rat>> = Vec::new();
        for var in self.pending_moves.drain(..) {
            let current = t.val[var];
            let mut target = current;
            if let Some(lo) = t.lower[var] {
                target = target.max(lo);
            }
            if let Some(hi) = t.upper[var] {
                target = target.min(hi);
            }
            if target != current && !t.is_basic[var] {
                if delta.is_empty() {
                    delta = vec![None; t.total_vars];
                }
                let change = target.checked_sub(current)?;
                delta[var] = Some(delta[var].map_or(Ok(change), |d| d.checked_add(change))?);
                t.val[var] = target;
            }
        }
        if delta.is_empty() {
            return Ok(());
        }
        for b in 0..t.total_vars {
            if !t.is_basic[b] {
                continue;
            }
            let mut change = Rat::ZERO;
            for &(n, coeff) in &t.rows[b] {
                if let Some(d) = delta[n] {
                    change = change.checked_add(coeff.checked_mul(d)?)?;
                }
            }
            if !change.is_zero() {
                t.val[b] = t.val[b].checked_add(change)?;
                t.maybe_violated.insert(b);
            }
        }
        Ok(())
    }

    /// Feasibility of the asserted bounds, warm-started from the current basis. Infeasibility
    /// is explained by the origins of the bounds involved (an irredundant set: see
    /// `Tableau::infeasibility_explanation`).
    pub fn check(&mut self, work: &mut usize) -> LraExplained {
        if self.broken || self.move_pending_into_bounds().is_err() {
            self.broken = true;
            return LraExplained::Unknown;
        }
        self.tableau.stuck_row = None;
        match self.tableau.check_lra(work) {
            LraResult::Feasible => LraExplained::Feasible,
            LraResult::Infeasible => match self.tableau.infeasibility_explanation() {
                Some(core) => LraExplained::Infeasible(core),
                None => LraExplained::Unknown, // unreachable: every bound here has an origin
            },
            LraResult::Unknown => {
                // A pivot may have overflowed half-way; out of work leaves a valid state, but
                // telling the two apart is not worth it this late in a query.
                self.broken = true;
                LraExplained::Unknown
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn le(terms: &[(usize, i64)], rhs: i64) -> LinConstraint {
        LinConstraint { terms: terms.to_vec(), rhs: rhs as i128 }
    }

    /// `terms == rhs` as two inequalities.
    fn eq(terms: &[(usize, i64)], rhs: i64) -> [LinConstraint; 2] {
        let negated: Vec<(usize, i64)> = terms.iter().map(|&(v, k)| (v, -k)).collect();
        [le(terms, rhs), le(&negated, -rhs)]
    }

    fn holds(model: &[i64], c: &LinConstraint) -> bool {
        c.terms.iter().map(|&(v, k)| k as i128 * model[v] as i128).sum::<i128>() <= c.rhs
    }

    fn assert_sat(num_vars: usize, constraints: &[LinConstraint]) {
        let LiaResult::Sat(model) = check_lia(num_vars, constraints) else {
            panic!("expected SAT for {constraints:?}");
        };
        for c in constraints {
            assert!(holds(&model, c), "model {model:?} violates {c:?}");
        }
    }

    #[test]
    fn parity_equation_with_unbounded_vars_is_sat() {
        // 2a - 2b + c == 1, 0 <= c <= 1: needs c = 1; plain floor-first B&B dives forever on a, b.
        let mut cs = eq(&[(0, 2), (1, -2), (2, 1)], 1).to_vec();
        cs.push(le(&[(2, -1)], 0));
        cs.push(le(&[(2, 1)], 1));
        assert_sat(3, &cs);
    }

    #[test]
    fn large_coprime_equation_is_sat() {
        // 9973x - 10007y == 1, x, y >= 0: the smallest solution is far from the LP optimum.
        let mut cs = eq(&[(0, 9973), (1, -10007)], 1).to_vec();
        cs.push(le(&[(0, -1)], 0));
        cs.push(le(&[(1, -1)], 0));
        assert_sat(2, &cs);
    }

    #[test]
    fn even_equals_odd_is_unsat() {
        let cs = eq(&[(0, 2), (1, -2)], 1);
        assert_eq!(check_lia(2, &cs), LiaResult::Unsat);
    }

    #[test]
    fn huge_coefficients_are_solved_or_unknown_never_wrong() {
        // Coefficients from a review repro whose i128 cross products used to wrap.
        let cs = [
            le(&[(1, 152300), (2, 437555)], -132816),
            le(&[(0, -223523), (1, -179231)], -504652),
            le(&[(0, 167722), (1, -388715), (2, 491351)], -192961),
            le(&[(0, -113566), (1, 471562), (2, -30861)], -128916),
            le(&[(0, 143739), (1, -113234), (2, 202272)], -752284),
        ];
        match check_lia(3, &cs) {
            LiaResult::Sat(model) => assert!(cs.iter().all(|c| holds(&model, c)), "{model:?}"),
            LiaResult::Unknown => {}
            LiaResult::Unsat => panic!("(3, 0, -6) is a solution"),
        }
    }

    #[test]
    fn integer_gap_is_unsat() {
        // 1 <= 3x <= 2 has rational but no integer solutions.
        let cs = [le(&[(0, 3)], 2), le(&[(0, -3)], -1)];
        assert_eq!(check_lia(1, &cs), LiaResult::Unsat);
    }

    #[test]
    fn fixed_var_exposes_integer_gap() {
        // z == 0 (from two bounds) leaves 1 <= 3x - 3y <= 2, which has no integer points.
        let cs = [
            le(&[(0, 3), (1, -3), (2, 1)], 2),
            le(&[(0, -3), (1, 3), (2, -1)], -1),
            le(&[(2, 1)], 0),
            le(&[(2, -1)], 0),
        ];
        assert_eq!(check_lia(3, &cs), LiaResult::Unsat);
    }

    #[test]
    fn agrees_with_brute_force_on_small_boxes() {
        // Random small systems (equalities included) inside the box -3..=3, checked exhaustively.
        let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = |range: i64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % range as u64) as i64
        };
        for _ in 0..400 {
            let mut cs = Vec::new();
            for v in 0..3 {
                cs.push(le(&[(v, 1)], 3));
                cs.push(le(&[(v, -1)], 3));
            }
            for _ in 0..1 + next(3) {
                let terms: Vec<(usize, i64)> =
                    (0..3).map(|v| (v, next(9) - 4)).filter(|&(_, k)| k != 0).collect();
                if terms.is_empty() {
                    continue;
                }
                let rhs = next(9) - 4;
                if next(2) == 0 {
                    cs.extend(eq(&terms, rhs));
                } else {
                    cs.push(le(&terms, rhs));
                }
            }
            let brute_force_sat = (-3..=3).any(|a| {
                (-3..=3).any(|b| (-3..=3).any(|c| cs.iter().all(|con| holds(&[a, b, c], con))))
            });
            match check_lia(3, &cs) {
                LiaResult::Sat(model) => {
                    assert!(cs.iter().all(|c| holds(&model, c)), "bad model {model:?} for {cs:?}")
                }
                LiaResult::Unsat => assert!(!brute_force_sat, "false UNSAT for {cs:?}"),
                LiaResult::Unknown => panic!("unexpected Unknown for {cs:?}"),
            }
        }
    }

    #[test]
    fn infeasibility_explanations_are_infeasible_subsets() {
        // Random systems over three vars (box bounds listed in random places): every explained
        // core must itself be infeasible, and no integer point of the box may satisfy it.
        let mut seed: u64 = 0x5851_f42d_4c95_7f2d;
        let mut next = |range: i64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % range as u64) as i64
        };
        let mut explained = 0;
        for _ in 0..2000 {
            let mut cs = Vec::new();
            for _ in 0..2 + next(6) {
                let mut terms = Vec::new();
                for v in 0..3 {
                    let k = next(9) - 4;
                    if k != 0 && next(3) > 0 {
                        terms.push((v, k));
                    }
                }
                if !terms.is_empty() {
                    cs.push(le(&terms, next(13) - 6));
                }
                if next(3) == 0 {
                    let v = next(3) as usize;
                    cs.push(le(&[(v, if next(2) == 0 { 1 } else { -1 })], 3));
                }
            }
            let LraExplained::Infeasible(core) = explain_lra_within(3, &cs, &mut usize::MAX.clone()) else { continue };
            explained += 1;
            assert!(!core.is_empty() && core.windows(2).all(|w| w[0] < w[1]) && core.iter().all(|&i| i < cs.len()));
            let subset: Vec<LinConstraint> = core.iter().map(|&i| cs[i].clone()).collect();
            assert_eq!(check_lra(3, &subset), LraResult::Infeasible, "core {core:?} of {cs:?}");
            let integer_point = (-3..=3).any(|a| (-3..=3).any(|b| (-3..=3).any(|c| subset.iter().all(|con| holds(&[a, b, c], con)))));
            assert!(!integer_point, "core {core:?} of {cs:?} has an integer point");
        }
        assert!(explained > 200, "too few infeasible systems: {explained}");
    }

    #[test]
    fn incremental_lra_agrees_with_from_scratch_checks() {
        // Random assert / check / backtrack sequences over a pool of constraints on three vars:
        // every verdict must match a from-scratch check of the asserted set, and every
        // explanation must name an infeasible subset of it.
        let mut seed: u64 = 0x1405_7b7e_f767_814f;
        let mut next = |range: i64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % range as u64) as i64
        };
        let mut infeasible_seen = 0;
        for _ in 0..300 {
            let mut pool = Vec::new();
            for _ in 0..12 {
                let mut terms = Vec::new();
                for v in 0..3 {
                    let k = next(7) - 3;
                    if k != 0 && next(2) == 0 {
                        terms.push((v, k));
                    }
                }
                pool.push(le(&terms, next(11) - 5));
            }
            let refs: Vec<&LinConstraint> = pool.iter().collect();
            let (mut lra, specs) = IncrementalLra::new(3, &refs).expect("small numbers");
            // Asserted pool indices, each with the checkpoint taken before asserting it.
            let mut asserted: Vec<(usize, usize)> = Vec::new();
            for _ in 0..30 {
                if !asserted.is_empty() && next(3) == 0 {
                    let keep = next(asserted.len() as i64) as usize;
                    lra.backtrack(asserted[keep].1);
                    asserted.truncate(keep);
                    continue;
                }
                let index = next(pool.len() as i64) as usize;
                asserted.push((index, lra.checkpoint()));
                let origin = asserted.len() - 1;
                let outcome = match lra.assert(specs[index], origin) {
                    Some(core) => LraExplained::Infeasible(core),
                    None => lra.check(&mut usize::MAX.clone()),
                };
                let current: Vec<LinConstraint> = asserted.iter().map(|&(i, _)| pool[i].clone()).collect();
                let scratch = check_lra(3, &current);
                match outcome {
                    LraExplained::Feasible => assert_eq!(scratch, LraResult::Feasible, "{current:?}"),
                    LraExplained::Infeasible(core) => {
                        infeasible_seen += 1;
                        assert_eq!(scratch, LraResult::Infeasible, "{current:?}");
                        let subset: Vec<LinConstraint> = core.iter().map(|&o| current[o].clone()).collect();
                        assert_eq!(check_lra(3, &subset), LraResult::Infeasible, "core {core:?} of {current:?}");
                        // Infeasible: retract the last bound, as the solver's backjump would.
                        let (_, checkpoint) = asserted.pop().unwrap();
                        lra.backtrack(checkpoint);
                    }
                    LraExplained::Unknown => panic!("unexpected Unknown for {current:?}"),
                }
                assert!(!lra.broken());
            }
        }
        assert!(infeasible_seen > 100, "too few conflicts: {infeasible_seen}");
    }

    #[test]
    fn split_equalities_handles_i128_bounds_outside_i64() {
        // -x <= 2^63 (x >= i64::MIN) and x <= i64::MIN: equality at i64::MIN, whose negated
        // constant +2^63 exceeds i64::MAX and used to fail `i64::try_from` in `split_equalities`.
        let min_abs = 1i128 << 63;
        let cs = [
            LinConstraint { terms: vec![(0, -1)], rhs: min_abs },
            LinConstraint { terms: vec![(0, 1)], rhs: -min_abs },
        ];
        assert_eq!(check_lia(1, &cs), LiaResult::Sat(vec![i64::MIN]));
    }
}
