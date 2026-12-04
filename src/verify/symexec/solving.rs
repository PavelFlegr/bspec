//! Hands a set of formulas to the SMT solver in independent pieces.
//!
//! A query often mixes unrelated parts: `assume`s about other rows, the aliasing choices of
//! handles the question does not involve, the goal itself. Once the boolean facts the formulas
//! fix outright are substituted (a hint that every handle is a row of its own, a path that is
//! known to run), these parts no longer share variables. The DPLL search is exponential in the
//! number of decisions it combines, so solving each connected part on its own is much cheaper
//! than solving their conjunction, and gives the same answer: the conjunction is satisfiable
//! exactly when every part is, and the parts' models combine into one.
//!
//! Integers the formulas pin to a constant (`x <= 5` and `x >= 5` as top-level facts, like the
//! distinct ids of a narrowed rule check) are substituted the same way: a comparison of two
//! pinned ids then is `true` or `false` before the search starts, instead of a disjunction the
//! search has to refute.


use std::borrow::Cow;

use crate::smt::{BoolExpr, FastMap as HashMap, I256, LinExpr, Model, SatResult, Solver};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

/// Is the conjunction of `formulas` satisfiable? Variables are numbered as in the caller's
/// store (`bools` and `ints` of them); a model covers all of them (unused ones are 0/false;
/// with fewer, it covers only those).
pub(super) fn solve(formulas: Vec<&BoolExpr>, bools: usize, ints: usize) -> SatResult {
    solve_preferring(formulas, bools, ints, &[], usize::MAX)
}

/// `solve`, with the search trying `var == value` for each of `preferred` first (see
/// `Solver::prefer_value`), within `work_budget` per independent part: a model takes those
/// values where it can. It may answer `Unknown` where the preferences led the search astray
/// and a plain search would decide (`Solver::check_sat_preferring_within`).
pub(super) fn solve_preferring(
    formulas: Vec<&BoolExpr>,
    bools: usize,
    ints: usize,
    preferred: &[(usize, i64)],
    work_budget: usize,
) -> SatResult {
    let mut known = Facts::default();
    let Some(formulas) = substitute_facts(formulas, &mut known) else { return SatResult::Unsat };
    let mut model = Model { bools: vec![false; bools], ints: vec![0; ints] };
    for (&v, &value) in &known.bools {
        if let Some(slot) = model.bools.get_mut(v) {
            *slot = value;
        }
    }
    for (&v, &value) in &known.ints {
        if let Some(slot) = model.ints.get_mut(v) {
            *slot = value;
        }
    }
    let mut clauses = Vec::with_capacity(formulas.len());
    for f in formulas {
        flatten_to_clauses(f, &mut clauses);
    }
    let mut placed = vec![false; preferred.len()];
    for part in connected_parts(clauses) {
        match solve_part(part, preferred, &mut placed, work_budget) {
            (SatResult::Sat(part_model), renaming) => renaming.copy_into(&part_model, &mut model),
            (SatResult::Unsat, _) => return SatResult::Unsat,
            (SatResult::Unknown, _) => return SatResult::Unknown,
        }
    }
    // A preferred variable no formula mentions takes its value as it is.
    for (&(v, value), placed) in preferred.iter().zip(placed) {
        if !placed && !known.ints.contains_key(&v) {
            if let Some(slot) = model.ints.get_mut(v) {
                *slot = value;
            }
        }
    }
    SatResult::Sat(model)
}

/// Values the formulas fix outright: boolean literals and pinned integers.
#[derive(Default)]
struct Facts {
    bools: HashMap<usize, bool>,
    ints: HashMap<usize, i64>,
    /// Per integer variable, the bounds `(lowest, highest)` top-level facts state on it alone.
    bounds: HashMap<usize, (Option<i64>, Option<i64>)>,
}

impl Facts {
    /// Records a top-level fact if it fixes a value. `Err(())`: it contradicts an earlier
    /// fact; `Ok(Some(v))`: variable `v` just became known.
    fn learn(&mut self, f: &BoolExpr) -> Result<Option<Var>, ()> {
        if let Some((v, value)) = literal(f) {
            return match self.bools.insert(v, value) {
                Some(old) if old != value => Err(()),
                Some(_) => Ok(None),
                None => Ok(Some(Var::Bool(v))),
            };
        }
        let Some((v, lower, upper)) = single_variable_bound(f) else { return Ok(None) };
        let bounds = self.bounds.entry(v).or_insert((None, None));
        if let Some(lo) = lower {
            bounds.0 = Some(bounds.0.map_or(lo, |old| old.max(lo)));
        }
        if let Some(hi) = upper {
            bounds.1 = Some(bounds.1.map_or(hi, |old| old.min(hi)));
        }
        match *bounds {
            (Some(lo), Some(hi)) if lo > hi => Err(()),
            (Some(lo), Some(hi)) if lo == hi && !self.ints.contains_key(&v) => {
                self.ints.insert(v, lo);
                Ok(Some(Var::Int(v)))
            }
            _ => Ok(None),
        }
    }
}

/// `x <= c` or `x >= c` (`LeZero(x - c)` / `LeZero(-x + c)`) as `(x, lower, upper)`.
fn single_variable_bound(f: &BoolExpr) -> Option<(usize, Option<i64>, Option<i64>)> {
    let BoolExpr::LeZero(l) = f else { return None };
    match l.terms[..] {
        [(v, 1)] if !l.overflowed => Some((v, None, Some(l.constant.checked_neg()?))),
        [(v, -1)] if !l.overflowed => Some((v, Some(l.constant), None)),
        _ => None,
    }
}

/// Splits top-level conjunctions, records the facts the formulas assert (boolean literals,
/// integers pinned by a lower and an upper bound) and substitutes them into the formulas
/// mentioning them, until no new fact appears. `None` when a formula becomes `false`.
fn substitute_facts(formulas: Vec<&BoolExpr>, known: &mut Facts) -> Option<Vec<BoolExpr>> {
    let mut flat = Vec::with_capacity(formulas.len());
    for f in formulas {
        flatten_and_borrowed(f, &mut flat);
    }
    let mut slots: Vec<Option<BoolExpr>> = Vec::with_capacity(flat.len());
    let mut mentions: HashMap<Var, Vec<usize>> = HashMap::default();
    let mut learned: Vec<Var> = Vec::new();
    // Files a formula with the facts known so far substituted: facts are recorded, the rest
    // waits for its variables (a fact learned later is substituted when it is learned). A
    // bound is also kept as a formula: it alone does not fix the variable.
    fn file(
        f: Cow<BoolExpr>,
        slots: &mut Vec<Option<BoolExpr>>,
        mentions: &mut HashMap<Var, Vec<usize>>,
        known: &mut Facts,
        learned: &mut Vec<Var>,
    ) -> Option<()> {
        let mut parts = Vec::new();
        // Most formulas mention no known variable: copied as they are, not rebuilt.
        let substituted = if mentions_known(&f, known) { substitute(&f, known) } else { f.into_owned() };
        flatten_and(substituted, &mut parts);
        for part in parts {
            if matches!(part, BoolExpr::False) {
                return None;
            }
            if let Some(v) = known.learn(&part).ok()? {
                learned.push(v);
            }
            if literal(&part).is_some() {
                continue;
            }
            let idx = slots.len();
            let mut vars = Vec::new();
            vars_of(&part, &mut vars);
            for v in vars {
                mentions.entry(v).or_default().push(idx);
            }
            slots.push(Some(part));
        }
        Some(())
    }
    for f in flat {
        file(f, &mut slots, &mut mentions, known, &mut learned)?;
    }
    while let Some(v) = learned.pop() {
        for idx in mentions.get(&v).cloned().unwrap_or_default() {
            let Some(f) = slots[idx].take() else { continue };
            file(Cow::Owned(f), &mut slots, &mut mentions, known, &mut learned)?;
        }
    }
    let mut out: Vec<BoolExpr> = slots.into_iter().flatten().collect();
    // When substituting `v = c` into an inequality with remaining variables would overflow
    // `i64` (`d + k * c`), `substitute_ints` leaves `l` untouched so the solver (whose LRA and
    // Z3 backends use wide/arbitrary-precision arithmetic) decides it. Because `v <= c` and
    // `v >= c` simplified to `True` and were dropped above, re-assert `v == c` for any pinned
    // integer that still appears in `out` so `v` is never left unconstrained.
    if !known.ints.is_empty() {
        let mut retained = Vec::new();
        for f in &out {
            let mut vars = Vec::new();
            vars_of(f, &mut vars);
            for var in vars {
                if let Var::Int(v) = var {
                    if known.ints.contains_key(&v) && !retained.contains(&v) {
                        retained.push(v);
                    }
                }
            }
        }
        for v in retained {
            let value = known.ints[&v];
            let x = LinExpr::var(v);
            let upper = if value == i64::MIN {
                BoolExpr::lt(&x, &LinExpr::constant(i64::MIN + 1))
            } else {
                BoolExpr::le(&x, &LinExpr::constant(value))
            };
            let lower = BoolExpr::ge(&x, &LinExpr::constant(value));
            out.push(upper);
            out.push(lower);
        }
    }
    Some(out)
}

/// The largest number of clauses one formula may expand to in `clauses_of`; beyond that it
/// is handed to the solver as it is (whose encoding adds one variable per subformula).
const MAX_CLAUSES_PER_FORMULA: usize = 16;

/// `f` as clauses (disjunctions of literals and theory atoms) when that takes at most
/// `MAX_CLAUSES_PER_FORMULA` of them: negations pushed to the atoms, `a | (b & c)` distributed
/// into `(a | b) & (a | c)`. The solver's encoding gives every `and`/`or` below the top its
/// own variable, and its search then branches on those as well: an `ite` definition
/// `(!c | x == y) & (c | x == z)` costs four such variables, and a query with dozens of them
/// spends its budget on combinations of variables no constraint cares about.
fn clauses_of(f: &BoolExpr, negated: bool) -> Option<Vec<Vec<BoolExpr>>> {
    let clauses = match (f, negated) {
        (BoolExpr::True, false) | (BoolExpr::False, true) => Vec::new(),
        (BoolExpr::True, true) | (BoolExpr::False, false) => vec![Vec::new()],
        (BoolExpr::Var(_) | BoolExpr::LeZero(_), false) => vec![vec![f.clone()]],
        (BoolExpr::Var(_) | BoolExpr::LeZero(_), true) => vec![vec![BoolExpr::not(f.clone())]],
        (BoolExpr::Not(inner), _) => return clauses_of(inner, !negated),
        // A conjunction: the clauses of every item.
        (BoolExpr::And(items), false) | (BoolExpr::Or(items), true) => {
            let mut all = Vec::new();
            for item in items {
                all.extend(clauses_of(item, negated)?);
                if all.len() > MAX_CLAUSES_PER_FORMULA {
                    return None;
                }
            }
            all
        }
        // A disjunction: one clause per choice of a clause from every item.
        (BoolExpr::Or(items), false) | (BoolExpr::And(items), true) => {
            let mut product: Vec<Vec<BoolExpr>> = vec![Vec::new()];
            for item in items {
                let item_clauses = clauses_of(item, negated)?;
                if product.len() * item_clauses.len() > MAX_CLAUSES_PER_FORMULA {
                    return None;
                }
                let mut next = Vec::with_capacity(product.len() * item_clauses.len());
                for left in &product {
                    for right in &item_clauses {
                        next.push(left.iter().chain(right).cloned().collect());
                    }
                }
                product = next;
            }
            product
        }
    };
    Some(clauses)
}

/// `f` as a conjunction of flat clauses where that stays small (see `clauses_of`).
fn flatten_to_clauses(f: BoolExpr, out: &mut Vec<BoolExpr>) {
    match clauses_of(&f, false) {
        Some(clauses) => out.extend(clauses.into_iter().map(BoolExpr::or)),
        None => out.push(f),
    }
}

/// `flatten_and` without copying the formulas that need no change.
fn flatten_and_borrowed<'a>(f: &'a BoolExpr, out: &mut Vec<Cow<'a, BoolExpr>>) {
    match f {
        BoolExpr::And(items) => items.iter().for_each(|i| flatten_and_borrowed(i, out)),
        BoolExpr::Not(inner) if matches!(**inner, BoolExpr::Or(_)) => {
            let BoolExpr::Or(items) = &**inner else { unreachable!() };
            let mut owned = Vec::new();
            items.iter().for_each(|i| flatten_and(BoolExpr::not(i.clone()), &mut owned));
            out.extend(owned.into_iter().map(Cow::Owned));
        }
        BoolExpr::True => {}
        other => out.push(Cow::Borrowed(other)),
    }
}

/// Does `f` mention a variable `known` has a value for?
fn mentions_known(f: &BoolExpr, known: &Facts) -> bool {
    match f {
        BoolExpr::True | BoolExpr::False => false,
        BoolExpr::Var(v) => known.bools.contains_key(v),
        BoolExpr::LeZero(l) => !known.ints.is_empty() && l.terms.iter().any(|(v, _)| known.ints.contains_key(v)),
        BoolExpr::Not(inner) => mentions_known(inner, known),
        BoolExpr::And(items) | BoolExpr::Or(items) => items.iter().any(|i| mentions_known(i, known)),
    }
}

fn flatten_and(f: BoolExpr, out: &mut Vec<BoolExpr>) {
    match f {
        BoolExpr::And(items) => items.into_iter().for_each(|i| flatten_and(i, out)),
        // `!(a || b)` is `!a && !b`.
        BoolExpr::Not(inner) if matches!(*inner, BoolExpr::Or(_)) => {
            let BoolExpr::Or(items) = *inner else { unreachable!() };
            items.into_iter().for_each(|i| flatten_and(BoolExpr::not(i), out));
        }
        BoolExpr::True => {}
        other => out.push(other),
    }
}

fn literal(f: &BoolExpr) -> Option<(usize, bool)> {
    match f {
        BoolExpr::Var(v) => Some((*v, true)),
        BoolExpr::Not(inner) => match **inner {
            BoolExpr::Var(v) => Some((v, false)),
            _ => None,
        },
        _ => None,
    }
}

fn substitute(f: &BoolExpr, known: &Facts) -> BoolExpr {
    match f {
        BoolExpr::Var(v) => match known.bools.get(v) {
            Some(true) => BoolExpr::True,
            Some(false) => BoolExpr::False,
            None => f.clone(),
        },
        BoolExpr::Not(inner) => BoolExpr::not(substitute(inner, known)),
        BoolExpr::And(items) => BoolExpr::and(items.iter().map(|i| substitute(i, known)).collect()),
        BoolExpr::Or(items) => BoolExpr::or(items.iter().map(|i| substitute(i, known)).collect()),
        BoolExpr::LeZero(l) => substitute_ints(l, &known.ints),
        BoolExpr::True | BoolExpr::False => f.clone(),
    }
}

/// `l <= 0` with the known integers replaced by their values (decided in exact 256-bit signed
/// arithmetic when no unknown variable remains).
fn substitute_ints(l: &LinExpr, ints: &HashMap<usize, i64>) -> BoolExpr {
    if l.overflowed || !l.terms.iter().any(|(v, _)| ints.contains_key(v)) {
        return BoolExpr::LeZero(l.clone());
    }
    let mut constant = I256::from_i128(i128::from(l.constant));
    let mut terms = Vec::with_capacity(l.terms.len());
    for &(v, k) in &l.terms {
        match ints.get(&v) {
            Some(&value) => constant = constant.add(I256::from_i128(i128::from(k) * i128::from(value))),
            None => terms.push((v, k)),
        }
    }
    if terms.is_empty() {
        return if constant <= I256::ZERO { BoolExpr::True } else { BoolExpr::False };
    }
    // When other variables remain and the folded constant exceeds `i64`, keep the un-substituted
    // atom intact; `substitute_facts` keeps `v == value` alongside it for the solver.
    let Some(constant) = constant.try_to_i64() else { return BoolExpr::LeZero(l.clone()) };
    BoolExpr::LeZero(LinExpr { terms, constant, overflowed: false })
}

/// Groups the formulas into sets that share no variable.
fn connected_parts(formulas: Vec<BoolExpr>) -> Vec<Vec<BoolExpr>> {
    let mut index_of: HashMap<Var, usize> = HashMap::default();
    let mut parent: Vec<usize> = Vec::new();
    fn root(parent: &mut [usize], mut v: usize) -> usize {
        while parent[v] != v {
            parent[v] = parent[parent[v]];
            v = parent[v];
        }
        v
    }
    let mut first_var = Vec::with_capacity(formulas.len());
    for f in &formulas {
        let mut vars = Vec::new();
        vars_of(f, &mut vars);
        let ids: Vec<usize> = vars
            .into_iter()
            .map(|v| {
                let next = parent.len();
                let id = *index_of.entry(v).or_insert(next);
                if id == next {
                    parent.push(next);
                }
                id
            })
            .collect();
        if let Some(&first) = ids.first() {
            let r = root(&mut parent, first);
            for &other in &ids[1..] {
                let o = root(&mut parent, other);
                parent[o] = r;
            }
        }
        first_var.push(ids.first().copied());
    }
    let mut part_of_root: HashMap<usize, usize> = HashMap::default();
    let mut parts: Vec<Vec<BoolExpr>> = Vec::new();
    for (f, first) in formulas.into_iter().zip(first_var) {
        // A formula without variables is constant; one that is not `true` decides the query.
        let key = first.map_or(usize::MAX, |v| root(&mut parent, v));
        let idx = *part_of_root.entry(key).or_insert_with(|| {
            parts.push(Vec::new());
            parts.len() - 1
        });
        parts[idx].push(f);
    }
    parts
}

fn vars_of(e: &BoolExpr, out: &mut Vec<Var>) {
    match e {
        BoolExpr::True | BoolExpr::False => {}
        BoolExpr::Var(v) => out.push(Var::Bool(*v)),
        BoolExpr::LeZero(l) => out.extend(l.terms.iter().map(|&(v, _)| Var::Int(v))),
        BoolExpr::Not(inner) => vars_of(inner, out),
        BoolExpr::And(items) | BoolExpr::Or(items) => items.iter().for_each(|i| vars_of(i, out)),
    }
}

/// Solves one part with its variables renumbered densely (the solver sizes its search state
/// by the number of variables, and a long flow allocates thousands).
fn solve_part(part: Vec<BoolExpr>, preferred: &[(usize, i64)], placed: &mut [bool], work_budget: usize) -> (SatResult, Renaming) {
    let mut renaming = Renaming::default();
    let formulas: Vec<BoolExpr> = part.iter().map(|f| renaming.bool_expr(f)).collect();
    let mut solver = Solver::new();
    for (&(v, value), placed) in preferred.iter().zip(placed) {
        if let Some(&new) = renaming.new_index.get(&Var::Int(v)) {
            solver.prefer_value(new, value);
            *placed = true;
        }
    }
    for _ in 0..renaming.bools.len() {
        solver.fresh_bool();
    }
    for _ in 0..renaming.ints.len() {
        solver.fresh_int();
    }
    for f in formulas {
        solver.assert(f);
    }
    (solver.check_sat_preferring_within(work_budget), renaming)
}

#[derive(Default)]
struct Renaming {
    /// Original index per new index.
    bools: Vec<usize>,
    ints: Vec<usize>,
    new_index: HashMap<Var, usize>,
}

impl Renaming {
    fn var(&mut self, v: Var) -> usize {
        if let Some(&idx) = self.new_index.get(&v) {
            return idx;
        }
        let idx = match v {
            Var::Bool(b) => {
                self.bools.push(b);
                self.bools.len() - 1
            }
            Var::Int(i) => {
                self.ints.push(i);
                self.ints.len() - 1
            }
        };
        self.new_index.insert(v, idx);
        idx
    }

    fn lin_expr(&mut self, l: &LinExpr) -> LinExpr {
        let terms = l.terms.iter().map(|&(v, k)| (self.var(Var::Int(v)), k)).collect();
        LinExpr { terms, constant: l.constant, overflowed: l.overflowed }.normalize()
    }

    fn bool_expr(&mut self, e: &BoolExpr) -> BoolExpr {
        match e {
            BoolExpr::True => BoolExpr::True,
            BoolExpr::False => BoolExpr::False,
            BoolExpr::Var(v) => BoolExpr::Var(self.var(Var::Bool(*v))),
            BoolExpr::LeZero(l) => BoolExpr::LeZero(self.lin_expr(l)),
            BoolExpr::Not(inner) => BoolExpr::Not(Box::new(self.bool_expr(inner))),
            BoolExpr::And(items) => BoolExpr::And(items.iter().map(|i| self.bool_expr(i)).collect()),
            BoolExpr::Or(items) => BoolExpr::Or(items.iter().map(|i| self.bool_expr(i)).collect()),
        }
    }

    /// Copies a part's model into the full model (original numbering).
    fn copy_into(&self, part: &Model, full: &mut Model) {
        // A model sized smaller than the variables (see `solve`) keeps only what fits.
        for (new, &old) in self.bools.iter().enumerate() {
            if let Some(slot) = full.bools.get_mut(old) {
                *slot = part.bools.get(new).copied().unwrap_or(false);
            }
        }
        for (new, &old) in self.ints.iter().enumerate() {
            if let Some(slot) = full.ints.get_mut(old) {
                *slot = part.ints.get(new).copied().unwrap_or(0);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_int_overflow_in_multi_var_atom_keeps_equality_constraint() {
        // `v0 == 5e18`, `v1 >= 0`, and `v0 + v1 <= -5e18` (`v0 + v1 + 5e18 <= 0`).
        // Substituting `v0 = 5e18` into `v0 + v1 + 5e18` overflows `i64`, so `v0 == 5e18`
        // must remain constrained rather than letting `v0` float free to `-5e18`.
        let big = 5_000_000_000_000_000_000_i64;
        let v0 = LinExpr::var(0);
        let v1 = LinExpr::var(1);
        let formulas = [
            BoolExpr::eq_lin(&v0, &LinExpr::constant(big)),
            BoolExpr::ge(&v1, &LinExpr::constant(0)),
            BoolExpr::le(&v0.add(&v1), &LinExpr::constant(-big)),
        ];
        assert!(matches!(solve(formulas.iter().collect(), 0, 2), SatResult::Unsat));
    }

    #[test]
    fn pinned_ints_with_no_remaining_vars_decide_without_i64_overflow() {
        let big = 5_000_000_000_000_000_000_i64;
        let v0 = LinExpr::var(0);
        let v1 = LinExpr::var(1);
        let unsat = [
            BoolExpr::eq_lin(&v0, &LinExpr::constant(big)),
            BoolExpr::eq_lin(&v1, &LinExpr::constant(big)),
            BoolExpr::le(&v0.add(&v1), &LinExpr::constant(-big)),
        ];
        assert!(matches!(solve(unsat.iter().collect(), 0, 2), SatResult::Unsat));

        // `-v0 + v1 - 5e18 <= 0` with `v0 = 5e18` and `v1 = 0`: `0 - 10e18 <= 0` is SAT.
        let sat = [
            BoolExpr::eq_lin(&v0, &LinExpr::constant(big)),
            BoolExpr::ge(&v1, &LinExpr::constant(0)),
            BoolExpr::le(&v1, &LinExpr::constant(10)),
            BoolExpr::LeZero(v1.sub(&v0).add_constant(-big)),
        ];
        let SatResult::Sat(m) = solve(sat.iter().collect(), 0, 2) else { panic!("expected SAT") };
        assert_eq!(m.ints[0], big);
        assert!((0..=10).contains(&m.ints[1]));
    }
}
