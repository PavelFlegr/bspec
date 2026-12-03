use std::collections::{HashMap, VecDeque};

use super::rat::{Overflow, Rat};
use super::LinExpr;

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
}

impl Tableau {
    /// Builds the tableau; `Ok(None)` means the bounds alone are already contradictory.
    fn from_constraints(num_vars: usize, constraints: &[LinConstraint]) -> Result<Option<Self>, Overflow> {
        let mut lower: Vec<Option<Rat>> = vec![None; num_vars];
        let mut upper: Vec<Option<Rat>> = vec![None; num_vars];

        // Group multi-term constraints by canonical LHS so `e <= c` and `-e <= d` share one slack.
        let mut slack_map: HashMap<Vec<(usize, i64)>, usize> = HashMap::new();
        let mut slack_terms: Vec<Vec<(usize, i64)>> = Vec::new();
        let mut slack_lower: Vec<Option<Rat>> = Vec::new();
        let mut slack_upper: Vec<Option<Rat>> = Vec::new();

        for c in constraints {
            if c.terms.is_empty() {
                if 0 > c.rhs {
                    return Ok(None); // Trivially UNSAT: 0 <= negative
                }
                continue;
            }
            if c.terms.len() == 1 {
                let (var, coeff) = c.terms[0];
                let bound = Rat::new(c.rhs, coeff as i128)?;
                if coeff > 0 {
                    upper[var] = Some(upper[var].map_or(bound, |old| old.min(bound)));
                } else {
                    // coeff < 0: coeff * x <= rhs  <=>  x >= rhs / coeff
                    lower[var] = Some(lower[var].map_or(bound, |old| old.max(bound)));
                }
                if let (Some(lo), Some(hi)) = (lower[var], upper[var]) {
                    if lo > hi {
                        return Ok(None);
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
                idx
            };

            if flip {
                // -s <= rhs  <=>  s >= -rhs
                let bound = -Rat::new(c.rhs, 1)?;
                slack_lower[s_idx] = Some(slack_lower[s_idx].map_or(bound, |old| old.max(bound)));
            } else {
                let bound = Rat::new(c.rhs, 1)?;
                slack_upper[s_idx] = Some(slack_upper[s_idx].map_or(bound, |old| old.min(bound)));
            }
            if let (Some(lo), Some(hi)) = (slack_lower[s_idx], slack_upper[s_idx]) {
                if lo > hi {
                    return Ok(None);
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

        Ok(Some(Self {
            num_orig_vars: num_vars,
            total_vars,
            is_basic,
            rows,
            val,
            lower,
            upper,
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
            // Find smallest-index basic variable violating a bound.
            let mut violating: Option<(usize, bool, Rat)> = None; // (basic_var, is_below_lower, target)
            for b in 0..self.total_vars {
                if !self.is_basic[b] {
                    continue;
                }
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
                return LraResult::Infeasible;
            };

            if self.pivot_and_update(b, n, coeff, target).is_err() {
                return LraResult::Unknown;
            }
        }
        LraResult::Unknown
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
    match Tableau::from_constraints(num_vars, constraints) {
        Ok(Some(mut tab)) => tab.check_lra(work),
        Ok(None) => LraResult::Infeasible,
        Err(Overflow) => LraResult::Unknown,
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

    let mut tableau_constraints = Vec::with_capacity(reduced.inequalities.len());
    for e in &reduced.inequalities {
        let rhs = -(e.constant as i128);
        tableau_constraints.push(tighten(&LinConstraint { terms: e.terms.clone(), rhs }));
    }
    let Some(tableau) = Tableau::from_constraints(reduced.num_vars, &tableau_constraints)? else {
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

/// Splits constraints into equalities `e == 0` (an upper and lower bound on the same linear
/// form that meet) and remaining inequalities `e <= 0`. `Ok(None)` means two bounds conflict.
fn split_equalities(constraints: &[LinConstraint]) -> Result<Option<(Vec<LinExpr>, Vec<LinExpr>)>, Overflow> {
    // Bounds per canonical form (first coefficient positive): `lower <= form <= upper`.
    let mut bounds: HashMap<Vec<(usize, i64)>, (Option<i128>, Option<i128>)> = HashMap::new();
    let mut order: Vec<Vec<(usize, i64)>> = Vec::new();
    for c in constraints {
        let c = tighten(c);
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
            let lo = -c.rhs;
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
            (Some(lo), Some(hi)) if lo == hi => equalities.push(affine(&form, -lo)?),
            _ => {
                if let Some(hi) = upper {
                    inequalities.push(affine(&form, -hi)?); // form - hi <= 0
                }
                if let Some(lo) = lower {
                    inequalities.push(affine(&negated_form, lo)?); // lo - form <= 0
                }
            }
        }
    }
    Ok(Some((equalities, inequalities)))
}

/// `terms + constant` as a LinExpr; the constant must fit in i64.
fn affine(terms: &[(usize, i64)], constant: i128) -> Result<LinExpr, Overflow> {
    let constant = i64::try_from(constant).map_err(|_| Overflow)?;
    Ok(LinExpr { terms: terms.to_vec(), constant, overflowed: false })
}

/// Integer problem after equality elimination.
struct ReducedProblem {
    /// Original variables plus the fresh ones introduced while eliminating.
    num_vars: usize,
    /// `var := affine form`, in elimination order.
    definitions: Vec<(usize, LinExpr)>,
    /// Remaining constraints `e <= 0`.
    inequalities: Vec<LinExpr>,
}

/// Removes all equalities by integer substitution, so branch-and-bound never has to hunt
/// for points on a thin lattice (e.g. `9973x - 10007y == 1`). Each step solves an equality
/// for its smallest-coefficient variable `x_k`; when that coefficient is not ±1 it instead
/// substitutes `x_k = t - sum(q_i x_i)`, which keeps integrality and shrinks the other
/// coefficients to remainders mod `a_k` (Euclid's algorithm). `Ok(None)` means infeasible.
fn eliminate_equalities(
    num_orig_vars: usize,
    mut equalities: Vec<LinExpr>,
    mut inequalities: Vec<LinExpr>,
) -> Result<Option<ReducedProblem>, Overflow> {
    let mut num_vars = num_orig_vars;
    let mut definitions = Vec::new();
    while let Some(equality) = equalities.pop() {
        if equality.overflowed {
            return Err(Overflow);
        }
        if equality.terms.is_empty() {
            if equality.constant != 0 {
                return Ok(None);
            }
            continue;
        }
        let g = equality.terms.iter().fold(0i128, |g, &(_, k)| gcd(g, k as i128));
        if (equality.constant as i128) % g != 0 {
            return Ok(None); // No integer solution: gcd of coefficients does not divide the constant.
        }
        let equality = LinExpr {
            terms: equality.terms.iter().map(|&(v, k)| (v, (k as i128 / g) as i64)).collect(),
            constant: (equality.constant as i128 / g) as i64,
            overflowed: false,
        };

        let &(var, coeff) = equality.terms.iter().min_by_key(|&&(_, k)| k.unsigned_abs()).unwrap();
        let definition = if coeff.unsigned_abs() == 1 {
            // coeff*x + rest == 0  =>  x = -coeff * rest  (coeff is ±1)
            without_var(&equality, var).scale(-coeff)
        } else {
            // x = t - sum(q_i * x_i) - q_c, with q = floor(a / coeff), leaves remainders < |coeff|.
            let fresh = num_vars;
            num_vars += 1;
            let mut terms = vec![(fresh, 1)];
            for &(v, k) in &equality.terms {
                if v != var {
                    terms.push((v, -k.div_euclid(coeff)));
                }
            }
            let constant = -equality.constant.div_euclid(coeff);
            let definition = LinExpr { terms, constant, overflowed: false }.normalize();
            equalities.push(substitute(&equality, var, &definition));
            definition
        };

        for e in equalities.iter_mut().chain(inequalities.iter_mut()) {
            *e = substitute(e, var, &definition);
        }
        if definition.overflowed {
            return Err(Overflow);
        }
        definitions.push((var, definition));
    }
    if inequalities.iter().any(|e| e.overflowed) {
        return Err(Overflow);
    }
    Ok(Some(ReducedProblem { num_vars, definitions, inequalities }))
}

fn without_var(e: &LinExpr, var: usize) -> LinExpr {
    LinExpr {
        terms: e.terms.iter().copied().filter(|&(v, _)| v != var).collect(),
        constant: e.constant,
        overflowed: e.overflowed,
    }
}

/// Replaces `var` in `e` by `definition`.
fn substitute(e: &LinExpr, var: usize, definition: &LinExpr) -> LinExpr {
    match e.terms.iter().find(|&&(v, _)| v == var) {
        Some(&(_, coeff)) => without_var(e, var).add(&definition.scale(coeff)),
        None => e.clone(),
    }
}

fn eval_affine(e: &LinExpr, values: &[i128]) -> Result<i128, Overflow> {
    let mut sum = e.constant as i128;
    for &(v, k) in &e.terms {
        let term = (k as i128).checked_mul(values[v]).ok_or(Overflow)?;
        sum = sum.checked_add(term).ok_or(Overflow)?;
    }
    Ok(sum)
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
}
