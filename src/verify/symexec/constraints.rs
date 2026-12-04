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

use std::cell::RefCell;

use super::super::{Val, Verifier};
use super::solving;
use crate::smt::{cancellation, BoolExpr, FastMap as HashMap, FastSet as HashSet, LinExpr, Model, SatResult};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Var {
    Bool(usize),
    Int(usize),
}

/// `same_id -> a == b` (see `ConstraintStore::link`).
struct Link {
    /// The ids of the two rows; `same_id` is `ids[0] == ids[1]`.
    ids: [LinExpr; 2],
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
    /// Per `Var::index`, the links mentioning it, in increasing order: a query only visits
    /// the links touching its variables, not all of them (quadratic in the reference rows).
    links_of_var: Vec<Vec<usize>>,
    /// Indices of the links some query needed (a model broke them), stated up front by later
    /// queries. Any link is a valid constraint, so an entry left over from rolled-back links
    /// costs at most time.
    needed_links: RefCell<HashSet<usize>>,
    /// Id variables some query needed unpinned (the pins contradicted its question, see
    /// `LinkedQuery`): later queries of the flow leave them free from the start. Pins only
    /// narrow a question, so an entry costs at most a round of links.
    unpinned_ids: RefCell<HashSet<usize>>,
    /// Exact solves that refuted their question while preferring the pins (`ask_exactly`).
    refuted_preferring: std::cell::Cell<usize>,
    /// Per `ite` output variable `v`: `(base, lo, hi)` with `base + lo <= v <= base + hi`,
    /// as stated by its definition (see `ite`).
    offsets: HashMap<usize, (LinExpr, i64, i64)>,
    /// Per `Var::index`, the item defining it (`usize::MAX`: none). Entries of rolled-back
    /// items are left behind; their variables are never mentioned again.
    definition_of: Vec<usize>,
    /// Which variables the stored formulas connect, maintained as items are added.
    components: VarComponents,
}

/// The fewest pins worth a substituted solve before the exact one (see `LinkedQuery`).
const MIN_SUBSTITUTED_PINS: usize = 10;

/// How many exact solves of a flow may refute their question while preferring the pinned
/// values before the flow's exact solves search unguided first (see `LinkedQuery::ask_exactly`).
const MAX_REFUTED_PREFERRING: usize = 8;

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
        let mut all_vars: Vec<usize> = id_vars.iter().chain(&value_vars).copied().collect();
        self.components.connect(&all_vars);
        all_vars.sort_unstable();
        all_vars.dedup();
        for &v in &all_vars {
            if self.links_of_var.len() <= v {
                self.links_of_var.resize(v + 1, Vec::new());
            }
            self.links_of_var[v].push(self.links.len());
        }
        self.links.push(Link { ids: ids.clone(), same_id, formula, id_vars, value_vars });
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
                    let b_low = b.add_constant(low);
                    if !b_low.overflowed {
                        let ge = BoolExpr::ge(&out, &b_low);
                        if !contains_overflow(&ge) {
                            parts.push(ge);
                        }
                    }
                    let b_high = b.add_constant(high);
                    if !b_high.overflowed {
                        let le = BoolExpr::le(&out, &b_high);
                        if !contains_overflow(&le) {
                            parts.push(le);
                        }
                    }
                    if !b_low.overflowed && !b_high.overflowed {
                        if let [(v, 1)] = out.terms[..] {
                            self.offsets.insert(v, (b.clone(), low, high));
                        }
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


    /// The variables a question over `formulas` and `vals` depends on through the stored
    /// formulas, links left out: every constraint sharing a variable with it and the definition
    /// of every variable it uses, transitively (`relevant_items`, without the shortcut of
    /// components, which links join). A row none of whose values is among them meets the
    /// question at most through links, as a possible copy of a row it does reach.
    pub fn reached_without_links(&self, formulas: &[&BoolExpr], vals: &[&Val]) -> HashSet<usize> {
        let mut seeds = Vec::new();
        formulas.iter().for_each(|f| bool_vars(f, &mut seeds));
        vals.iter().for_each(|v| val_vars(v, &mut seeds));
        let var_count = 2 * (self.bools + self.ints) + 2;
        let mut constraints_of: Vec<Vec<usize>> = vec![Vec::new(); var_count];
        for (idx, item) in self.items.iter().enumerate().filter(|(_, item)| item.defines.is_empty()) {
            for &v in &item.vars {
                constraints_of[v].push(idx);
            }
        }
        let mut reached: HashSet<usize> = HashSet::default();
        let mut item_taken = vec![false; self.items.len()];
        let mut todo: Vec<usize> = seeds.into_iter().map(Var::index).collect();
        while let Some(v) = todo.pop() {
            if !reached.insert(v) {
                continue;
            }
            let defining = self.definition_of.get(v).copied().filter(|&item| item < self.items.len());
            for item in defining.into_iter().chain(constraints_of[v].iter().copied()) {
                if !std::mem::replace(&mut item_taken[item], true) {
                    todo.extend(self.items[item].vars.iter().copied());
                }
            }
        }
        reached
    }

    /// Does `reached` (from `reached_without_links`) contain a variable of `vals`?
    pub fn mentions_any(reached: &HashSet<usize>, vals: &[&Val]) -> bool {
        let mut vars = Vec::new();
        vals.iter().for_each(|v| val_vars(v, &mut vars));
        vars.into_iter().any(|v| reached.contains(&v.index()))
    }

    pub fn mark(&self) -> StoreMark {
        StoreMark { items: self.items.len(), unions: self.components.undo_log.len(), links: self.links.len() }
    }

    /// Drops every formula added since `mark` (variables are not reused, so none can clash).
    pub fn rollback(&mut self, mark: StoreMark) {
        self.items.truncate(mark.items);
        self.components.undo(mark.unions);
        for link in self.links.drain(mark.links..) {
            for v in link.id_vars.iter().chain(&link.value_vars) {
                if let Some(of_var) = self.links_of_var.get_mut(*v) {
                    // Links were added in order: the dropped ones are at the end.
                    while of_var.last().is_some_and(|&idx| idx >= mark.links) {
                        of_var.pop();
                    }
                }
            }
        }
    }

    /// The indices of the links mentioning some variable of `vars`, each once, in order.
    fn links_touching(&self, vars: &HashSet<usize>) -> Vec<usize> {
        let mut touching: Vec<usize> =
            vars.iter().filter_map(|&v| self.links_of_var.get(v)).flatten().copied().collect();
        touching.sort_unstable();
        touching.dedup();
        touching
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
        solving::solve(formulas.iter().collect(), 0, 0)
    }

    fn solve(&self, assumptions: &[BoolExpr], goals: &[BoolExpr], mentioned: &[&Val], slice: Slice) -> SatResult {
        // A cancelled or timed-out job's queries would all answer `Unknown`: skip slicing them
        // too (linear in the store, per query), so the job ends promptly.
        if cancellation::should_stop() {
            return SatResult::Unknown;
        }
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
        let mut formulas: Vec<&BoolExpr> = kept_formulas.chain(mandatory.iter().copied()).collect();
        if slice != Slice::Connected {
            // `Conditions` slices only ever prove UNSAT, which needs no link.
            return solving::solve(formulas, self.bools, self.ints);
        }
        // Links over kept variables only (see `relevant_items_with_links`), added as models
        // break them.
        let open_links: Vec<(usize, &Link)> = self
            .links_touching(&kept_vars)
            .into_iter()
            .map(|idx| (idx, &self.links[idx]))
            .filter(|(_, link)| link.id_vars.iter().chain(&link.value_vars).all(|v| kept_vars.contains(v)))
            .collect();
        // Links an earlier query needed are likely needed again (the same rows can be the
        // same row): stated from the start, they save a round each.
        let (needed_before, open_links): (Vec<(usize, &Link)>, Vec<(usize, &Link)>) = {
            let needed = self.needed_links.borrow();
            open_links.into_iter().partition(|(idx, _)| needed.contains(idx))
        };
        formulas.extend(needed_before.into_iter().map(|(_, link)| &link.formula));
        let unpinned = self.unpinned_ids.borrow();
        let mut id_pins = self.distinct_id_pins(&open_links, &mandatory);
        id_pins.retain(|(v, _)| !unpinned.contains(v));
        drop(unpinned);
        LinkedQuery { store: self, formulas, open_links, id_pins, broke_before: Vec::new() }.solve()
    }

    /// Is integer variable `v` defined by other variables (an `ite`, a read)?
    fn is_defined(&self, v: usize) -> bool {
        self.definition_of.get(Var::Int(v).index()).is_some_and(|&item| item < self.items.len())
    }

    /// "The rows of the open links have distinct ids": distinct constants for their free id
    /// variables (see `LinkedQuery`). Ids are only compared for equality, so distinct ids may as
    /// well be these constants. Ids defined by other variables (an `ite` of two references) are
    /// left alone: pinning them could contradict their definition.
    fn distinct_id_pins(&self, open_links: &[(usize, &Link)], mandatory: &[&BoolExpr]) -> Vec<(usize, i64)> {
        /// Far above row labels (small counts), below system actors (negative), and apart from
        /// the ids a rule check pins itself (`distinct_rows_goals`).
        const DISTINCT_ID_BASE: i64 = 1 << 41;
        // Ids the question pins itself (a formula about that variable alone) are left to it.
        let mut asked = Vec::new();
        for f in mandatory {
            let mut vars = Vec::new();
            bool_vars(f, &mut vars);
            if let Some(&var @ Var::Int(_)) = vars.first() {
                if vars.iter().all(|&v| v == var) {
                    asked.push(var);
                }
            }
        }
        let mut pinned_vars: Vec<usize> = Vec::new();
        for (_, link) in open_links {
            for id in &link.ids {
                let ([(v, 1)], 0) = (&id.terms[..], id.constant) else { continue };
                if !self.is_defined(*v) && !asked.contains(&Var::Int(*v)) && !pinned_vars.contains(v) {
                    pinned_vars.push(*v);
                }
            }
        }
        pinned_vars
            .iter()
            .enumerate()
            .map(|(k, &v)| (v, DISTINCT_ID_BASE + k as i64))
            .collect()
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
            let mut reaches_kept = HashMap::default();
            for idx in self.links_touching(&kept_vars) {
                let link = &self.links[idx];
                let vars = link.id_vars.iter().chain(&link.value_vars).copied();
                let bound = vars.filter(|&v| !kept_vars.contains(&v) && self.defined_by_kept(v, &kept_vars, &mut reaches_kept));
                seeds.extend(bound.map(Var::from_index).collect::<Vec<_>>());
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
        // Zero-variable constraints (such as `BoolExpr::False`) share no variable component
        // with any seed, yet restrict every query. Exclude overflowed `LinExpr`s whose terms
        // were wiped by `LinExpr::overflow()`: otherwise one unrepresentable rule assumption
        // poisons unrelated rule checks into `Unknown`.
        for (idx, item) in self.items.iter().enumerate() {
            if item.defines.is_empty() && item.vars.is_empty() && !contains_overflow(&item.formula) {
                keep[idx] = true;
            }
        }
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
        let mut seen: HashMap<usize, usize> = HashMap::default();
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

/// One `Connected` query and the links it has not stated yet (see the module doc).
///
/// The solver picks values freely, and unconstrained integers tend to come out equal (0): left
/// alone, a model makes many pairs of reference rows the same row, each pair a further round of
/// solving. Most questions have a model where those rows are distinct, so the query is first
/// asked with the free ids of its links pinned to distinct constants (`id_pins`), which the
/// solver substitutes (a small problem). Where the question needs some rows to be one row, the
/// pins contradict it: then the question is asked without pins, the search trying the pinned
/// values first (`Solver::prefer_value`; see `ask_exactly`). That answer is exact, and its
/// model shows which pins the question allows: the others are dropped (for the later queries
/// of the flow too, see `ConstraintStore::unpinned_ids`) and the next round substitutes the
/// rest again. Any model is only returned once every open link holds in it, and an UNSAT
/// answer is only taken without pins: pins only narrow the question.
struct LinkedQuery<'s> {
    store: &'s ConstraintStore,
    formulas: Vec<&'s BoolExpr>,
    /// Links not stated yet, with their index in `ConstraintStore::links`.
    open_links: Vec<(usize, &'s Link)>,
    /// `(id variable, value)` substituted.
    id_pins: Vec<(usize, i64)>,
    /// Free unpinned ids that broke a link in an earlier round (see `state_broken_links`).
    broke_before: Vec<usize>,
}

impl LinkedQuery<'_> {
    fn solve(mut self) -> SatResult {
        loop {
            // With few pins the substituted question is hardly smaller, and an UNSAT one
            // would be asked twice.
            if self.id_pins.len() >= MIN_SUBSTITUTED_PINS {
                let pins: Vec<BoolExpr> =
                    self.id_pins.iter().map(|&(v, value)| BoolExpr::eq_lin(&LinExpr::var(v), &LinExpr::constant(value))).collect();
                let question: Vec<&BoolExpr> = self.formulas.iter().copied().chain(&pins).collect();
                if let SatResult::Sat(model) = solving::solve(question, self.store.bools, self.store.ints) {
                    if !self.state_broken_links(&model) {
                        return SatResult::Sat(model);
                    }
                    continue;
                }
            }
            let answer = match self.ask_exactly() {
                ExactAnswer::Final(answer) => return answer,
                ExactAnswer::Preferring(answer) => answer,
            };
            let SatResult::Sat(model) = answer else { return answer };
            let z3_selected = crate::smt::z3::is_selected();
            let mut unpinned = self.store.unpinned_ids.borrow_mut();
            self.id_pins.retain(|&(v, value)| {
                let kept = model.ints.get(v) == Some(&value);
                // Z3 ignores `Solver::prefer_value`, so its models naturally pick small integers
                // rather than `DISTINCT_ID_BASE + k`; drop unmatched pins for this query's next
                // round without poisoning `unpinned_ids` for later queries of the flow.
                if !kept && !z3_selected {
                    unpinned.insert(v);
                }
                kept
            });
            drop(unpinned);
            if !self.state_broken_links(&model) {
                return SatResult::Sat(model);
            }
        }
    }

    /// The question without pins substituted, the search trying the pinned values first (see
    /// `Solver::prefer_value`) for a model where most rows stay distinct. A flow whose
    /// questions keep contradicting the pins (`MAX_REFUTED_PREFERRING` of them refuted) asks
    /// an unguided search first from then on: refuting a question along 150 preferred values
    /// took seconds where the unguided search took milliseconds. Its refutation, or a model
    /// keeping every open link, is the answer; otherwise the preferring search runs, and if
    /// that gives up the unguided model is taken.
    fn ask_exactly(&self) -> ExactAnswer {
        let (bools, ints) = (self.store.bools, self.store.ints);
        // The Z3 backend does not use `prefer_value`, so `solve_preferring` and `solve` emit
        // identical SMT-LIB queries; run once instead of repeating the same Z3 call.
        if crate::smt::z3::is_selected() {
            return match solving::solve(self.formulas.clone(), bools, ints) {
                SatResult::Unsat => ExactAnswer::Final(SatResult::Unsat),
                SatResult::Sat(model) if self.links_hold(&model) => ExactAnswer::Final(SatResult::Sat(model)),
                other => ExactAnswer::Preferring(other),
            };
        }
        let preferring = || solving::solve_preferring(self.formulas.clone(), bools, ints, &self.id_pins, usize::MAX);
        let refuted = &self.store.refuted_preferring;
        if refuted.get() < MAX_REFUTED_PREFERRING {
            let answer = preferring();
            if matches!(answer, SatResult::Unsat) && !self.id_pins.is_empty() {
                refuted.set(refuted.get() + 1);
            }
            // An undecided answer stands: asking an unguided search instead gives a model that
            // breaks most pins (unpinned for the rest of the flow), and the flow's later queries
            // took minutes and lost findings (fz8/s477).
            return ExactAnswer::Preferring(answer);
        }
        let unguided_model = match solving::solve(self.formulas.clone(), bools, ints) {
            SatResult::Unsat => return ExactAnswer::Final(SatResult::Unsat),
            SatResult::Sat(model) if self.links_hold(&model) => return ExactAnswer::Final(SatResult::Sat(model)),
            SatResult::Sat(model) => Some(model),
            SatResult::Unknown => None,
        };
        match preferring() {
            SatResult::Unknown => ExactAnswer::Preferring(unguided_model.map_or(SatResult::Unknown, SatResult::Sat)),
            decided => ExactAnswer::Preferring(decided),
        }
    }

    fn links_hold(&self, model: &Model) -> bool {
        self.open_links
            .iter()
            .all(|(_, link)| Verifier::eval_model_bool_checked(model, &link.formula) == Some(true))
    }

    /// States the links `model` breaks; false if it breaks none. A broken link's pair of rows
    /// is the same row in this model: all of that pair's links are stated at once (one round
    /// per cell would re-solve once per cell). Pinned ids are distinct, so one of the two is
    /// not pinned. A free unpinned id may be any of the rows (a query's row): once it broke
    /// links with a second row, the links of every pair with that id are stated, instead of a
    /// round per row it can be. Only the directly broken ones are remembered as needed by
    /// later queries.
    fn state_broken_links(&mut self, model: &Model) -> bool {
        let broken: Vec<&Link> = self
            .open_links
            .iter()
            .filter(|(_, link)| Verifier::eval_model_bool_checked(model, &link.formula) != Some(true))
            .map(|(_, link)| *link)
            .collect();
        if broken.is_empty() {
            return false;
        }
        let direct: Vec<BoolExpr> = broken.iter().map(|link| link.same_id.clone()).collect();
        let mut wandering = Vec::new();
        for link in &broken {
            for id in &link.ids {
                let ([(v, 1)], 0) = (&id.terms[..], id.constant) else { continue };
                if self.id_pins.iter().any(|&(p, _)| p == *v) || self.store.is_defined(*v) {
                    continue;
                }
                if self.broke_before.contains(v) {
                    wandering.push(*v);
                } else {
                    self.broke_before.push(*v);
                }
            }
        }
        let with_wandering_id = |link: &Link| link.ids.iter().any(|id| matches!((&id.terms[..], id.constant), ([(v, 1)], 0) if wandering.contains(v)));
        let (stated, holding): (Vec<(usize, &Link)>, Vec<(usize, &Link)>) = std::mem::take(&mut self.open_links)
            .into_iter()
            .partition(|(_, link)| direct.iter().any(|ids| same_bool(ids, &link.same_id)) || with_wandering_id(link));
        let mut needed = self.store.needed_links.borrow_mut();
        needed.extend(stated.iter().filter(|(_, link)| direct.iter().any(|ids| same_bool(ids, &link.same_id))).map(|(idx, _)| *idx));
        drop(needed);
        self.formulas.extend(stated.into_iter().map(|(_, link)| &link.formula));
        self.open_links = holding;
        true
    }
}

/// See `LinkedQuery::ask_exactly`.
enum ExactAnswer {
    /// The query's answer: UNSAT, or a model keeping every open link.
    Final(SatResult),
    /// An answer whose model shows which pins the question allows, and may break links.
    Preferring(SatResult),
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

fn contains_overflow(e: &BoolExpr) -> bool {
    match e {
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) => false,
        BoolExpr::LeZero(l) => l.overflowed,
        BoolExpr::Not(inner) => contains_overflow(inner),
        BoolExpr::And(items) | BoolExpr::Or(items) => items.iter().any(contains_overflow),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_var_contradiction_makes_unrelated_queries_unsat_until_rolled_back() {
        let mut store = ConstraintStore::default();
        let x = store.fresh_int();
        store.constrain(BoolExpr::ge(&x, &LinExpr::constant(0)));
        assert!(matches!(store.query(&[], &[BoolExpr::le(&x, &LinExpr::constant(5))]), SatResult::Sat(_)));

        let mark = store.mark();
        store.constrain(BoolExpr::False);
        assert!(matches!(store.query(&[], &[BoolExpr::le(&x, &LinExpr::constant(5))]), SatResult::Unsat));
        assert!(store.refuted_by_conditions(&[], &[BoolExpr::True]));

        store.rollback(mark);
        assert!(matches!(store.query(&[], &[BoolExpr::le(&x, &LinExpr::constant(5))]), SatResult::Sat(_)));
    }
}
