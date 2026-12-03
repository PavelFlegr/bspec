//! Hands a set of formulas to the SMT solver in independent pieces.
//!
//! A query often mixes unrelated parts: `assume`s about other rows, the aliasing choices of
//! handles the question does not involve, the goal itself. Once the boolean facts the formulas
//! fix outright are substituted (a hint that every handle is a row of its own, a path that is
//! known to run), these parts no longer share variables. The DPLL search is exponential in the
//! number of decisions it combines, so solving each connected part on its own is much cheaper
//! than solving their conjunction, and gives the same answer: the conjunction is satisfiable
//! exactly when every part is, and the parts' models combine into one.

use std::collections::HashMap;

use crate::smt::{BoolExpr, LinExpr, Model, SatResult, Solver};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

/// Is the conjunction of `formulas` satisfiable? Variables are numbered as in the caller's
/// store (`bools` and `ints` of them); a model covers all of them (unused ones are 0/false).
pub(super) fn solve(formulas: Vec<BoolExpr>, bools: usize, ints: usize) -> SatResult {
    let mut known: HashMap<usize, bool> = HashMap::new();
    let Some(formulas) = substitute_facts(formulas, &mut known) else { return SatResult::Unsat };
    let mut model = Model { bools: vec![false; bools], ints: vec![0; ints] };
    for (&v, &value) in &known {
        model.bools[v] = value;
    }
    for part in connected_parts(formulas) {
        match solve_part(part) {
            (SatResult::Sat(part_model), renaming) => renaming.copy_into(&part_model, &mut model),
            (SatResult::Unsat, _) => return SatResult::Unsat,
            (SatResult::Unknown, _) => return SatResult::Unknown,
        }
    }
    SatResult::Sat(model)
}

/// Splits top-level conjunctions, records the boolean literals the formulas assert and
/// substitutes them into the formulas mentioning them, until no new literal appears. `None`
/// when a formula becomes `false`.
fn substitute_facts(formulas: Vec<BoolExpr>, known: &mut HashMap<usize, bool>) -> Option<Vec<BoolExpr>> {
    let mut flat = Vec::with_capacity(formulas.len());
    for f in formulas {
        flatten_and(f, &mut flat);
    }
    let mut slots: Vec<Option<BoolExpr>> = Vec::with_capacity(flat.len());
    let mut mentions: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut learned: Vec<usize> = Vec::new();
    // Files a formula with the facts known so far substituted: literals become facts, the
    // rest waits for its variables (a fact learned later is substituted when it is learned).
    fn file(
        f: BoolExpr,
        slots: &mut Vec<Option<BoolExpr>>,
        mentions: &mut HashMap<usize, Vec<usize>>,
        known: &mut HashMap<usize, bool>,
        learned: &mut Vec<usize>,
    ) -> Option<()> {
        let mut parts = Vec::new();
        flatten_and(substitute(&f, known), &mut parts);
        for part in parts {
            match part {
                BoolExpr::False => return None,
                part => match literal(&part) {
                    Some((v, value)) => match known.insert(v, value) {
                        Some(old) if old != value => return None,
                        Some(_) => {}
                        None => learned.push(v),
                    },
                    None => {
                        let idx = slots.len();
                        let mut vars = Vec::new();
                        vars_of(&part, &mut vars);
                        for v in vars {
                            if let Var::Bool(b) = v {
                                mentions.entry(b).or_default().push(idx);
                            }
                        }
                        slots.push(Some(part));
                    }
                },
            }
        }
        Some(())
    }
    for f in flat {
        file(f, &mut slots, &mut mentions, known, &mut learned)?;
    }
    while let Some(v) = learned.pop() {
        for idx in mentions.get(&v).cloned().unwrap_or_default() {
            let Some(f) = slots[idx].take() else { continue };
            file(f, &mut slots, &mut mentions, known, &mut learned)?;
        }
    }
    Some(slots.into_iter().flatten().collect())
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

fn substitute(f: &BoolExpr, known: &HashMap<usize, bool>) -> BoolExpr {
    match f {
        BoolExpr::Var(v) => match known.get(v) {
            Some(true) => BoolExpr::True,
            Some(false) => BoolExpr::False,
            None => f.clone(),
        },
        BoolExpr::Not(inner) => BoolExpr::not(substitute(inner, known)),
        BoolExpr::And(items) => BoolExpr::and(items.iter().map(|i| substitute(i, known)).collect()),
        BoolExpr::Or(items) => BoolExpr::or(items.iter().map(|i| substitute(i, known)).collect()),
        BoolExpr::True | BoolExpr::False | BoolExpr::LeZero(_) => f.clone(),
    }
}

/// Groups the formulas into sets that share no variable.
fn connected_parts(formulas: Vec<BoolExpr>) -> Vec<Vec<BoolExpr>> {
    let mut index_of: HashMap<Var, usize> = HashMap::new();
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
    let mut part_of_root: HashMap<usize, usize> = HashMap::new();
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
fn solve_part(part: Vec<BoolExpr>) -> (SatResult, Renaming) {
    let mut renaming = Renaming::default();
    let formulas: Vec<BoolExpr> = part.iter().map(|f| renaming.bool_expr(f)).collect();
    let mut solver = Solver::new();
    for _ in 0..renaming.bools.len() {
        solver.fresh_bool();
    }
    for _ in 0..renaming.ints.len() {
        solver.fresh_int();
    }
    for f in formulas {
        solver.assert(f);
    }
    (solver.check_sat(), renaming)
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
        for (new, &old) in self.bools.iter().enumerate() {
            full.bools[old] = part.bools.get(new).copied().unwrap_or(false);
        }
        for (new, &old) in self.ints.iter().enumerate() {
            full.ints[old] = part.ints.get(new).copied().unwrap_or(0);
        }
    }
}
