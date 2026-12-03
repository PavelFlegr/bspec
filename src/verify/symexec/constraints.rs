//! The formulas symbolic execution builds, split into *definitions* and *constraints*, and
//! queries that only hand the solver the part relevant to the question.
//!
//! A definition introduces fresh variables and fixes them as a function of others (an `ite`
//! merge, a named guard, a read through a handle that may be several rows). Whatever values its
//! inputs take, some value of its outputs satisfies it, so a query may drop every definition
//! whose outputs it never mentions, directly or through other kept formulas, without changing
//! the answer. Constraints (rule assumptions, domains, aliasing choices) restrict free values
//! and are kept whenever they are connected to the query through shared variables. A
//! constraint not connected to the query is dropped as well: on its own it is satisfiable,
//! since it only restates the rules (whose consistency `RULE_CONTRADICTION` checks) or picks
//! among aliasings.
//! Flow `assume`s are never dropped (the caller passes them with the query).
//!
//! Without this, every query re-solved the whole flow (every write of every branch), which made
//! long `if`/`else` chains take minutes.

use std::collections::HashMap;

use super::super::Val;
use crate::smt::{BoolExpr, LinExpr, SatResult, Solver};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

struct Item {
    /// Variables this formula defines; empty for a constraint.
    defines: Vec<Var>,
    formula: BoolExpr,
}

/// Rollback point (see `ConstraintStore::mark`).
#[derive(Clone, Copy)]
pub(in crate::verify) struct StoreMark(usize);

#[derive(Default)]
pub(in crate::verify) struct ConstraintStore {
    bools: usize,
    ints: usize,
    items: Vec<Item>,
}

impl ConstraintStore {
    pub fn fresh_bool(&mut self) -> BoolExpr {
        self.bools += 1;
        BoolExpr::Var(self.bools - 1)
    }

    pub fn fresh_int(&mut self) -> LinExpr {
        self.ints += 1;
        LinExpr::var(self.ints - 1)
    }

    pub fn fresh_like(&mut self, like: &Val) -> Val {
        match like {
            Val::Bool(_) => Val::Bool(self.fresh_bool()),
            Val::Int(_) => Val::Int(self.fresh_int()),
        }
    }

    /// A fresh integer in `0..count`.
    pub fn fresh_in_range(&mut self, count: usize) -> LinExpr {
        let v = self.fresh_int();
        self.constrain(BoolExpr::ge(&v, &LinExpr::constant(0)));
        self.constrain(BoolExpr::le(&v, &LinExpr::constant(count as i64 - 1)));
        v
    }

    pub fn constrain(&mut self, formula: BoolExpr) {
        if !matches!(formula, BoolExpr::True) {
            self.items.push(Item { defines: Vec::new(), formula });
        }
    }

    /// `formula` defines the fresh variables in `outputs` (see the module doc).
    pub fn define(&mut self, outputs: &[&Val], formula: BoolExpr) {
        let mut defines = Vec::new();
        for out in outputs {
            let mut vars = Vec::new();
            match out {
                Val::Bool(b) => bool_vars(b, &mut vars),
                Val::Int(l) => lin_vars(l, &mut vars),
            }
            defines.extend(vars);
        }
        self.items.push(Item { defines, formula });
    }

    /// A variable equivalent to `e`, so formulas repeating it stay small.
    pub fn named(&mut self, e: BoolExpr) -> BoolExpr {
        match e {
            BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) => e,
            BoolExpr::Not(ref inner) if matches!(**inner, BoolExpr::Var(_)) => e,
            _ => {
                let var = self.fresh_bool();
                self.define(&[&Val::Bool(var.clone())], iff(var.clone(), e));
                var
            }
        }
    }

    /// `cond ? then_val : else_val`. When the two integers differ by a constant (a guarded
    /// `x = x + k`), the result's bounds are stated as well: the solver then proves facts like
    /// "a chain of guarded increments never decreases" without splitting on every guard.
    pub fn ite(&mut self, cond: &BoolExpr, then_val: Val, else_val: Val) -> Val {
        match cond {
            BoolExpr::True => return then_val,
            BoolExpr::False => return else_val,
            _ => {}
        }
        match (then_val, else_val) {
            (Val::Int(a), Val::Int(b)) => {
                if a == b {
                    return Val::Int(a);
                }
                let out = self.fresh_int();
                let mut parts = vec![
                    BoolExpr::implies(cond.clone(), BoolExpr::eq_lin(&out, &a)),
                    BoolExpr::implies(BoolExpr::not(cond.clone()), BoolExpr::eq_lin(&out, &b)),
                ];
                let delta = a.sub(&b);
                if delta.terms.is_empty() && !delta.overflowed {
                    let (low, high) = (delta.constant.min(0), delta.constant.max(0));
                    parts.push(BoolExpr::ge(&out, &b.add_constant(low)));
                    parts.push(BoolExpr::le(&out, &b.add_constant(high)));
                }
                let out = Val::Int(out);
                self.define(&[&out], BoolExpr::and(parts));
                out
            }
            (a, b) => {
                let (a, b) = (a.into_bool(), b.into_bool());
                if same_bool(&a, &b) {
                    return Val::Bool(a);
                }
                let out = self.fresh_bool();
                let formula = BoolExpr::and(vec![
                    BoolExpr::implies(cond.clone(), iff(out.clone(), a)),
                    BoolExpr::implies(BoolExpr::not(cond.clone()), iff(out.clone(), b)),
                ]);
                let out = Val::Bool(out);
                self.define(&[&out], formula);
                out
            }
        }
    }

    pub fn mark(&self) -> StoreMark {
        StoreMark(self.items.len())
    }

    /// Drops every formula added since `mark` (variables are not reused, so none can clash).
    pub fn rollback(&mut self, mark: StoreMark) {
        self.items.truncate(mark.0);
    }

    /// Is `assumptions && goals` satisfiable together with the relevant stored formulas?
    pub fn query(&self, assumptions: &[BoolExpr], goals: &[BoolExpr]) -> SatResult {
        let mandatory: Vec<&BoolExpr> = assumptions.iter().chain(goals).collect();
        let keep = self.relevant_items(&mandatory);
        let mut solver = Solver::new();
        for _ in 0..self.bools {
            solver.fresh_bool();
        }
        for _ in 0..self.ints {
            solver.fresh_int();
        }
        for (item, kept) in self.items.iter().zip(keep) {
            if kept {
                solver.assert(item.formula.clone());
            }
        }
        for f in mandatory {
            solver.assert(f.clone());
        }
        solver.check_sat()
    }

    /// The items a query needs. Constraints: those connected to the mandatory formulas through
    /// shared variables (following definitions in both directions, since constraining a
    /// defined variable constrains its inputs). Definitions: those whose outputs some kept
    /// formula mentions.
    fn relevant_items(&self, mandatory: &[&BoolExpr]) -> Vec<bool> {
        let mut components = VarComponents::default();
        let mut item_vars: Vec<Vec<usize>> = Vec::with_capacity(self.items.len());
        let mut definition_of: HashMap<usize, usize> = HashMap::new();
        for (idx, item) in self.items.iter().enumerate() {
            let mut vars = Vec::new();
            bool_vars(&item.formula, &mut vars);
            let vars: Vec<usize> = vars.into_iter().map(|v| components.index(v)).collect();
            components.connect(&vars);
            for &v in &item.defines {
                let v = components.index(v);
                definition_of.insert(v, idx);
            }
            item_vars.push(vars);
        }
        let mut needed: Vec<usize> = Vec::new();
        for f in mandatory {
            let mut vars = Vec::new();
            bool_vars(f, &mut vars);
            needed.extend(vars.into_iter().map(|v| components.index(v)));
        }
        let query_roots: std::collections::HashSet<usize> = needed.iter().map(|&v| components.root(v)).collect();

        let mut keep = vec![false; self.items.len()];
        for (idx, item) in self.items.iter().enumerate() {
            let connected = item_vars[idx].first().is_some_and(|&v| query_roots.contains(&components.root(v)));
            if item.defines.is_empty() && connected {
                keep[idx] = true;
                needed.extend(item_vars[idx].iter().copied());
            }
        }
        let mut seen = vec![false; components.len()];
        while let Some(v) = needed.pop() {
            if std::mem::replace(&mut seen[v], true) {
                continue;
            }
            if let Some(&idx) = definition_of.get(&v) {
                if !keep[idx] {
                    keep[idx] = true;
                    needed.extend(item_vars[idx].iter().copied());
                }
            }
        }
        keep
    }
}

/// Union-find over the variables of the stored formulas.
#[derive(Default)]
struct VarComponents {
    index_of: HashMap<Var, usize>,
    parent: Vec<usize>,
}

impl VarComponents {
    fn index(&mut self, v: Var) -> usize {
        let next = self.parent.len();
        let idx = *self.index_of.entry(v).or_insert(next);
        if idx == next {
            self.parent.push(next);
        }
        idx
    }

    fn len(&self) -> usize {
        self.parent.len()
    }

    fn root(&mut self, mut v: usize) -> usize {
        while self.parent[v] != v {
            self.parent[v] = self.parent[self.parent[v]];
            v = self.parent[v];
        }
        v
    }

    fn connect(&mut self, vars: &[usize]) {
        let Some(&first) = vars.first() else { return };
        let root = self.root(first);
        for &v in &vars[1..] {
            let r = self.root(v);
            self.parent[r] = root;
        }
    }
}

fn bool_vars(e: &BoolExpr, out: &mut Vec<Var>) {
    match e {
        BoolExpr::True | BoolExpr::False => {}
        BoolExpr::Var(v) => out.push(Var::Bool(*v)),
        BoolExpr::LeZero(l) => lin_vars(l, out),
        BoolExpr::Not(inner) => bool_vars(inner, out),
        BoolExpr::And(items) | BoolExpr::Or(items) => items.iter().for_each(|i| bool_vars(i, out)),
    }
}

fn lin_vars(l: &LinExpr, out: &mut Vec<Var>) {
    out.extend(l.terms.iter().map(|&(v, _)| Var::Int(v)));
}

pub(in crate::verify) fn iff(a: BoolExpr, b: BoolExpr) -> BoolExpr {
    BoolExpr::and(vec![BoolExpr::implies(a.clone(), b.clone()), BoolExpr::implies(b, a)])
}

/// Structural equality (`BoolExpr` has no `PartialEq`); false negatives only cost an `ite`.
pub(in crate::verify) fn same_bool(a: &BoolExpr, b: &BoolExpr) -> bool {
    match (a, b) {
        (BoolExpr::True, BoolExpr::True) | (BoolExpr::False, BoolExpr::False) => true,
        (BoolExpr::Var(x), BoolExpr::Var(y)) => x == y,
        (BoolExpr::LeZero(x), BoolExpr::LeZero(y)) => x == y,
        (BoolExpr::Not(x), BoolExpr::Not(y)) => same_bool(x, y),
        (BoolExpr::And(xs), BoolExpr::And(ys)) | (BoolExpr::Or(xs), BoolExpr::Or(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_bool(x, y))
        }
        _ => false,
    }
}

pub(in crate::verify) fn same_val(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => x == y,
        (Val::Bool(x), Val::Bool(y)) => same_bool(x, y),
        _ => false,
    }
}
