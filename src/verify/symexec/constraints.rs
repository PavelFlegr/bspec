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
//! *Links* `same_id -> a == b` are constraints a query leaves out until a model breaks them:
//! "two rows with equal ids hold equal values", for every pair of reference rows (quadratic in
//! their number, and most pairs are distinct rows in the models the solver finds). Leaving a
//! constraint out only adds models, so an UNSAT answer stands. A model is only returned once
//! every link touching the query's variables holds. Links connect their variables like
//! constraints do, so every constraint on a linked value is kept with the query (otherwise a
//! dropped constraint could pin the other row's value, and the model break the link
//! unnoticed). The query is also widened to the dropped variables of such links that are
//! defined by others (an id that is an `ite` of reference values); a link over kept variables
//! is added when a model breaks it, and the other links can be made to hold by choosing dropped
//! variables, which no kept constraint mentions (a distinct id, an equal value). A link
//! touching no kept variable is part of what the query dropped, satisfiable on its own.
//!
//! Without this, every query re-solved the whole flow (every write of every branch), which made
//! long `if`/`else` chains take minutes.

use std::collections::{HashMap, HashSet};

use super::super::{Val, Verifier};
use super::solving;
use crate::smt::{BoolExpr, LinExpr, SatResult};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

/// `same_id -> a == b` (see `ConstraintStore::link`).
struct Link {
    same_id: BoolExpr,
    formula: BoolExpr,
    /// `Var::index` of the variables of the ids, and of the two values.
    id_vars: Vec<usize>,
    value_vars: Vec<usize>,
}

impl Var {
    fn from_index(index: usize) -> Self {
        if index % 2 == 0 {
            Var::Bool(index / 2)
        } else {
            Var::Int(index / 2)
        }
    }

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
    links: usize,
}

#[derive(Default)]
pub(in crate::verify) struct ConstraintStore {
    bools: usize,
    ints: usize,
    items: Vec<Item>,
    /// Constraints added to a query only when its model needs them (see the module doc).
    links: Vec<Link>,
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

    /// `ids[0] == ids[1] -> a == b`, included in a query only once a model needs it (see the
    /// module doc).
    pub fn link(&mut self, ids: &[LinExpr; 2], a: &Val, b: &Val) {
        let same_id = BoolExpr::eq_lin(&ids[0], &ids[1]);
        if matches!(same_id, BoolExpr::False) || same_val(a, b) {
            return;
        }
        let indices = |vars: Vec<Var>| vars.into_iter().map(Var::index).collect::<Vec<usize>>();
        let mut id_vars = Vec::new();
        bool_vars(&same_id, &mut id_vars);
        let mut value_vars = Vec::new();
        val_vars(a, &mut value_vars);
        val_vars(b, &mut value_vars);
        let equal = match (a, b) {
            (Val::Int(x), Val::Int(y)) => BoolExpr::eq_lin(x, y),
            (x, y) => iff(x.clone().into_bool(), y.clone().into_bool()),
        };
        let formula = BoolExpr::implies(same_id.clone(), equal);
        let (id_vars, value_vars) = (indices(id_vars), indices(value_vars));
        // A link relates its variables like any constraint: a query about one of the values
        // keeps the constraints on the other (which may pin it), so a model can only break
        // the link where the link's pair really may differ (see the module doc).
        let all_vars: Vec<usize> = id_vars.iter().chain(&value_vars).copied().collect();
        self.components.connect(&all_vars);
        self.links.push(Link { same_id, formula, id_vars, value_vars });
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
        StoreMark { items: self.items.len(), unions: self.components.undo_log.len(), links: self.links.len() }
    }

    /// Drops every formula added since `mark` (variables are not reused, so none can clash).
    pub fn rollback(&mut self, mark: StoreMark) {
        self.items.truncate(mark.items);
        self.components.undo(mark.unions);
        self.links.truncate(mark.links);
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
        matches!(self.solve(assumptions, goals, &[], Slice::Conditions { value_depth: 0 }), SatResult::Unsat)
    }

    /// Like `refuted_by_conditions`, also keeping the definitions of the integers the formulas
    /// use, up to `value_depth` definitions deep (`x2 = ite(c, x1 + 5, x1)`, then `x1`'s
    /// definition, ...). Still a subset of `query`'s formulas, so `true` proves it UNSAT.
    pub fn refuted_with_recent_values(&self, assumptions: &[BoolExpr], goals: &[BoolExpr], value_depth: usize) -> bool {
        matches!(self.solve(assumptions, goals, &[], Slice::Conditions { value_depth }), SatResult::Unsat)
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
        let (keep, kept_vars) = self.relevant_items_with_links(seeds, slice);
        let kept_formulas = self.items.iter().zip(&keep).filter(|(_, &k)| k).map(|(item, _)| &item.formula);
        let mut formulas: Vec<BoolExpr> = kept_formulas.chain(mandatory.iter().copied()).cloned().collect();
        // Links over kept variables only (see `relevant_items_with_links`), added as models
        // break them.
        let mut open_links: Vec<&Link> = self
            .links
            .iter()
            .filter(|link| link.id_vars.iter().chain(&link.value_vars).all(|v| kept_vars.contains(v)))
            .collect();
        loop {
            let model = match solving::solve(formulas.clone(), self.bools, self.ints) {
                // `Conditions` slices only ever prove UNSAT, which needs no link.
                SatResult::Sat(model) if matches!(slice, Slice::Connected) => model,
                other => return other,
            };
            // A broken link's pair of rows is the same row in this model: all of that pair's
            // links are added at once (one round per cell would re-solve once per cell).
            let broken_ids: Vec<&BoolExpr> = open_links
                .iter()
                .filter(|link| !Verifier::eval_model_bool(&model, &link.formula))
                .map(|link| &link.same_id)
                .collect();
            if broken_ids.is_empty() {
                return SatResult::Sat(model);
            }
            let (broken, holding): (Vec<&Link>, Vec<&Link>) =
                open_links.into_iter().partition(|link| broken_ids.iter().any(|ids| same_bool(ids, &link.same_id)));
            formulas.extend(broken.into_iter().map(|link| link.formula.clone()));
            open_links = holding;
        }
    }

    /// `relevant_items`, widened until no link touching the kept variables mentions a dropped
    /// variable that other variables define (an id that is an `ite` of reference values): such
    /// a variable is not free to make the link hold. The remaining links either lie entirely
    /// within the kept variables or can be made to hold by choosing dropped free variables (a
    /// distinct id, an equal value), like any dropped constraint.
    fn relevant_items_with_links(&self, mut seeds: Vec<Var>, slice: Slice) -> (Vec<bool>, HashSet<usize>) {
        loop {
            let (keep, kept_vars) = self.relevant_items(&seeds, slice);
            if let Slice::Conditions { .. } = slice {
                return (keep, kept_vars);
            }
            let before = seeds.len();
            let mut reaches_kept = HashMap::new();
            for link in &self.links {
                let vars = || link.id_vars.iter().chain(&link.value_vars).copied();
                if vars().any(|v| kept_vars.contains(&v)) {
                    let bound = vars().filter(|&v| !kept_vars.contains(&v) && self.defined_by_kept(v, &kept_vars, &mut reaches_kept));
                    seeds.extend(bound.map(Var::from_index).collect::<Vec<_>>());
                }
            }
            if seeds.len() == before {
                return (keep, kept_vars);
            }
        }
    }

    /// Does the definition of dropped variable `var` depend, through other definitions, on a
    /// kept variable? Otherwise it is free, or a function of dropped free variables only, which
    /// can be chosen to give it any value a link needs. `memo` caches the answers of one query.
    /// Iterative: definition chains can be thousands deep (one `ite` per write).
    fn defined_by_kept(&self, var: usize, kept_vars: &HashSet<usize>, memo: &mut HashMap<usize, bool>) -> bool {
        let inputs = |v: usize| -> &[usize] {
            match self.definition_of.get(v) {
                Some(&item) if item < self.items.len() => &self.items[item].vars,
                _ => &[],
            }
        };
        // Depth-first, post-order: a variable is decided once all its inputs are.
        let mut stack = vec![(var, false)];
        while let Some((v, inputs_done)) = stack.pop() {
            if memo.contains_key(&v) {
                continue;
            }
            if inputs_done {
                let reaches = inputs(v).iter().any(|&i| i != v && (kept_vars.contains(&i) || memo.get(&i) == Some(&true)));
                memo.insert(v, reaches);
                continue;
            }
            stack.push((v, true));
            for &input in inputs(v) {
                if input != v && !kept_vars.contains(&input) && !memo.contains_key(&input) {
                    stack.push((input, false));
                }
            }
        }
        memo[&var]
    }

    /// The items a query needs. Constraints: those connected to the mandatory formulas through
    /// shared variables (following definitions in both directions, since constraining a
    /// defined variable constrains its inputs). Definitions: those whose outputs some kept
    /// formula mentions. Returns them with every variable they mention.
    fn relevant_items(&self, seeds: &[Var], slice: Slice) -> (Vec<bool>, HashSet<usize>) {
        // Per variable to visit, how many integer definitions were followed to reach it.
        let mut needed: Vec<(usize, usize)> = seeds.iter().map(|v| (v.index(), 0)).collect();
        let mut keep = vec![false; self.items.len()];
        if slice == Slice::Connected {
            let mut query_roots: Vec<usize> = needed.iter().map(|&(v, _)| self.components.root(v)).collect();
            query_roots.sort_unstable();
            query_roots.dedup();
            for (idx, item) in self.items.iter().enumerate() {
                let connected =
                    item.vars.first().is_some_and(|&v| query_roots.binary_search(&self.components.root(v)).is_ok());
                if item.defines.is_empty() && connected {
                    keep[idx] = true;
                    needed.extend(item.vars.iter().map(|&v| (v, 0)));
                }
            }
        }
        let value_depth = match slice {
            Slice::Connected => usize::MAX,
            Slice::Conditions { value_depth } => value_depth,
        };
        // The fewest integer definitions followed to reach each visited variable: one reached
        // again more directly may now have its definition in range.
        let mut seen: HashMap<usize, usize> = HashMap::new();
        while let Some((v, depth)) = needed.pop() {
            if seen.get(&v).is_some_and(|&d| d <= depth) {
                continue;
            }
            seen.insert(v, depth);
            // `Var::index` of a boolean is even.
            let is_int = v % 2 == 1;
            if is_int && depth >= value_depth {
                continue;
            }
            let idx = self.definition_of.get(v).copied().unwrap_or(usize::MAX);
            if idx < self.items.len() {
                keep[idx] = true;
                let inner_depth = if is_int { depth.saturating_add(1) } else { depth };
                needed.extend(self.items[idx].vars.iter().map(|&input| (input, inner_depth)));
            }
        }
        (keep, seen.into_keys().collect())
    }
}

/// Which stored formulas a query keeps.
#[derive(Clone, Copy, PartialEq)]
enum Slice {
    /// Definitions the question uses and every constraint connected to it: the exact answer.
    Connected,
    /// Only the definitions of the boolean variables the question uses, transitively, and of
    /// the integers it uses up to `value_depth` definitions deep (0: integers stay unknown).
    Conditions { value_depth: usize },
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
