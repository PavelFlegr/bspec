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
use super::solving;
use crate::smt::{BoolExpr, LinExpr, SatResult};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

impl Var {
    /// Dense index shared by both kinds (for vectors indexed by variable).
    fn index(self) -> usize {
        match self {
            Var::Bool(b) => 2 * b,
            Var::Int(i) => 2 * i + 1,
        }
    }
}

struct Item {
    /// Variables this formula defines; empty for a constraint.
    defines: Vec<Var>,
    formula: BoolExpr,
    /// `Var::index` of every variable the formula mentions.
    vars: Vec<usize>,
}

/// Rollback point (see `ConstraintStore::mark`).
#[derive(Clone, Copy)]
pub(in crate::verify) struct StoreMark {
    items: usize,
    unions: usize,
}

#[derive(Default)]
pub(in crate::verify) struct ConstraintStore {
    bools: usize,
    ints: usize,
    items: Vec<Item>,
    /// Per `ite` output variable `v`: `(base, lo, hi)` with `base + lo <= v <= base + hi`,
    /// as stated by its definition (see `ite`).
    offsets: HashMap<usize, (LinExpr, i64, i64)>,
    /// Per `Var::index`, the item defining it (`usize::MAX`: none). Entries of rolled-back
    /// items are left behind; their variables are never mentioned again.
    definition_of: Vec<usize>,
    /// Which variables the stored formulas connect, maintained as items are added.
    components: VarComponents,
}

/// How many `ite`s deep `offset_range` follows recorded offsets.
const MAX_OFFSET_DEPTH: usize = 4;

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
            self.push_item(Vec::new(), formula);
        }
    }

    fn push_item(&mut self, defines: Vec<Var>, formula: BoolExpr) {
        let mut vars = Vec::new();
        bool_vars(&formula, &mut vars);
        let vars: Vec<usize> = vars.into_iter().map(Var::index).collect();
        self.components.connect(&vars);
        for v in &defines {
            let v = v.index();
            if self.definition_of.len() <= v {
                self.definition_of.resize(v + 1, usize::MAX);
            }
            self.definition_of[v] = self.items.len();
        }
        self.items.push(Item { defines, formula, vars });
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
        self.push_item(defines, formula);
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

    /// `cond ? then_val : else_val`. When the two integers differ by a bounded amount (a guarded
    /// `x = x + k`, or an `if` arm that ran such writes), the result's bounds relative to
    /// `else_val` are stated as well: the solver then proves facts like "a chain of guarded
    /// increments never decreases" without splitting on every guard.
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
                if let Some((lo, hi)) = self.offset_range(&a, &b, MAX_OFFSET_DEPTH) {
                    let (low, high) = (lo.min(0), hi.max(0));
                    parts.push(BoolExpr::ge(&out, &b.add_constant(low)));
                    parts.push(BoolExpr::le(&out, &b.add_constant(high)));
                    if let [(v, 1)] = out.terms[..] {
                        self.offsets.insert(v, (b.clone(), low, high));
                    }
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

    /// Bounds `(lo, hi)` on `e - base` implied by the definitions: `e - base` is constant, or
    /// `e` is `v + k` for an `ite` output `v` whose recorded base is in turn bounded relative to
    /// `base`.
    fn offset_range(&self, e: &LinExpr, base: &LinExpr, depth: usize) -> Option<(i64, i64)> {
        let delta = e.sub(base);
        if delta.overflowed {
            return None;
        }
        if delta.terms.is_empty() {
            return Some((delta.constant, delta.constant));
        }
        let [(v, 1)] = e.terms[..] else { return None };
        let (inner_base, lo, hi) = self.offsets.get(&v)?;
        let (base_lo, base_hi) = self.offset_range(inner_base, base, depth.checked_sub(1)?)?;
        let shift = |bound: i64, base_bound: i64| bound.checked_add(base_bound)?.checked_add(e.constant);
        Some((shift(*lo, base_lo)?, shift(*hi, base_hi)?))
    }

    pub fn mark(&self) -> StoreMark {
        StoreMark { items: self.items.len(), unions: self.components.undo_log.len() }
    }

    /// Drops every formula added since `mark` (variables are not reused, so none can clash).
    pub fn rollback(&mut self, mark: StoreMark) {
        self.items.truncate(mark.items);
        self.components.undo(mark.unions);
    }

    /// Is `assumptions && goals` satisfiable together with the relevant stored formulas?
    pub fn query(&self, assumptions: &[BoolExpr], goals: &[BoolExpr]) -> SatResult {
        self.query_mentioning(assumptions, goals, &[])
    }

    /// Like `query`, but a model also gives meaningful values to `mentioned` (the definitions
    /// they depend on are kept even if the question does not need them; for counterexamples).
    pub fn query_mentioning(&self, assumptions: &[BoolExpr], goals: &[BoolExpr], mentioned: &[&Val]) -> SatResult {
        self.solve(assumptions, goals, mentioned, Slice::Connected)
    }

    /// Is `assumptions && goals` unsatisfiable even with only the definitions of the boolean
    /// variables they use (path conditions), every integer value left unknown? A much smaller
    /// problem than `query`'s: `true` proves `query` UNSAT too (it only drops formulas),
    /// `false` proves nothing.
    pub fn refuted_by_conditions(&self, assumptions: &[BoolExpr], goals: &[BoolExpr]) -> bool {
        matches!(self.solve(assumptions, goals, &[], Slice::Conditions), SatResult::Unsat)
    }

    /// Is the conjunction of `formulas` satisfiable on its own (no stored formula)?
    /// Only the answer counts: a model has no values (sizing one to the whole store would
    /// make every call as expensive as the store is large).
    pub fn solve_alone(&self, formulas: Vec<BoolExpr>) -> SatResult {
        solving::solve(formulas, 0, 0)
    }

    fn solve(&self, assumptions: &[BoolExpr], goals: &[BoolExpr], mentioned: &[&Val], slice: Slice) -> SatResult {
        let mandatory: Vec<&BoolExpr> = assumptions.iter().chain(goals).collect();
        let mut seeds = Vec::new();
        for f in &mandatory {
            bool_vars(f, &mut seeds);
        }
        for v in mentioned {
            val_vars(v, &mut seeds);
        }
        let keep = self.relevant_items(&seeds, slice);
        let kept_formulas = self.items.iter().zip(&keep).filter(|(_, &k)| k).map(|(item, _)| &item.formula);
        let formulas: Vec<BoolExpr> = kept_formulas.chain(mandatory.iter().copied()).cloned().collect();
        solving::solve(formulas, self.bools, self.ints)
    }

    /// The items a query needs. Constraints: those connected to the mandatory formulas through
    /// shared variables (following definitions in both directions, since constraining a
    /// defined variable constrains its inputs). Definitions: those whose outputs some kept
    /// formula mentions.
    fn relevant_items(&self, seeds: &[Var], slice: Slice) -> Vec<bool> {
        let mut needed: Vec<usize> = seeds.iter().map(|v| v.index()).collect();
        let mut keep = vec![false; self.items.len()];
        if slice == Slice::Connected {
            let mut query_roots: Vec<usize> = needed.iter().map(|&v| self.components.root(v)).collect();
            query_roots.sort_unstable();
            query_roots.dedup();
            for (idx, item) in self.items.iter().enumerate() {
                let connected =
                    item.vars.first().is_some_and(|&v| query_roots.binary_search(&self.components.root(v)).is_ok());
                if item.defines.is_empty() && connected {
                    keep[idx] = true;
                    needed.extend(item.vars.iter().copied());
                }
            }
        }
        let mut seen = std::collections::HashSet::new();
        while let Some(v) = needed.pop() {
            if !seen.insert(v) {
                continue;
            }
            // `Var::index` of a boolean is even.
            if slice == Slice::Conditions && v % 2 == 1 {
                continue;
            }
            let idx = self.definition_of.get(v).copied().unwrap_or(usize::MAX);
            if idx < self.items.len() && !keep[idx] {
                keep[idx] = true;
                needed.extend(self.items[idx].vars.iter().copied());
            }
        }
        keep
    }
}

/// Which stored formulas a query keeps.
#[derive(Clone, Copy, PartialEq)]
enum Slice {
    /// Definitions the question uses and every constraint connected to it: the exact answer.
    Connected,
    /// Only the definitions of the boolean variables the question uses, transitively.
    Conditions,
}

/// Union-find over `Var::index`es that can undo unions (union by size, no path
/// compression, so `root` is logarithmic and an undo only resets one link).
#[derive(Default)]
struct VarComponents {
    parent: Vec<usize>,
    size: Vec<usize>,
    /// `(attached root, root it was attached to)` per union, in order.
    undo_log: Vec<(usize, usize)>,
}

impl VarComponents {
    fn ensure(&mut self, v: usize) {
        while self.parent.len() <= v {
            self.parent.push(self.parent.len());
            self.size.push(1);
        }
    }

    fn root(&self, mut v: usize) -> usize {
        if v >= self.parent.len() {
            return v;
        }
        while self.parent[v] != v {
            v = self.parent[v];
        }
        v
    }

    fn connect(&mut self, vars: &[usize]) {
        let Some(&first) = vars.first() else { return };
        for &v in vars {
            self.ensure(v);
        }
        for &v in &vars[1..] {
            let (a, b) = (self.root(first), self.root(v));
            if a == b {
                continue;
            }
            let (small, large) = if self.size[a] < self.size[b] { (a, b) } else { (b, a) };
            self.parent[small] = large;
            self.size[large] += self.size[small];
            self.undo_log.push((small, large));
        }
    }

    fn undo(&mut self, len: usize) {
        while self.undo_log.len() > len {
            let (small, large) = self.undo_log.pop().expect("longer than len");
            self.parent[small] = small;
            self.size[large] -= self.size[small];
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

fn val_vars(v: &Val, out: &mut Vec<Var>) {
    match v {
        Val::Bool(b) => bool_vars(b, out),
        Val::Int(l) => lin_vars(l, out),
    }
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
