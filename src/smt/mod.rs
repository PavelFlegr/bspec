pub mod rat;
pub mod simplex;

use std::collections::HashMap;
use simplex::LinConstraint;

/// Linear expression over integer variables: `sum(coeff_i * x_i) + constant`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinExpr {
    pub terms: Vec<(usize, i64)>,
    pub constant: i64,
}

impl LinExpr {
    pub fn constant(c: i64) -> Self {
        Self {
            terms: Vec::new(),
            constant: c,
        }
    }

    pub fn var(v: usize) -> Self {
        Self {
            terms: vec![(v, 1)],
            constant: 0,
        }
    }

    pub fn normalize(mut self) -> Self {
        self.terms.sort_unstable_by_key(|&(v, _)| v);
        let mut merged: Vec<(usize, i64)> = Vec::with_capacity(self.terms.len());
        for (v, c) in self.terms {
            if let Some(last) = merged.last_mut() {
                if last.0 == v {
                    last.1 += c;
                    continue;
                }
            }
            merged.push((v, c));
        }
        merged.retain(|&(_, c)| c != 0);
        self.terms = merged;
        self
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&other.terms);
        Self {
            terms,
            constant: self.constant + other.constant,
        }
        .normalize()
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn neg(&self) -> Self {
        Self {
            terms: self.terms.iter().map(|&(v, c)| (v, -c)).collect(),
            constant: -self.constant,
        }
    }

    pub fn scale(&self, k: i64) -> Self {
        if k == 0 {
            return Self::constant(0);
        }
        Self {
            terms: self.terms.iter().map(|&(v, c)| (v, c * k)).collect(),
            constant: self.constant * k,
        }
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
                let mut neg = lin.neg();
                neg.constant += 1;
                BoolExpr::LeZero(neg)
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
        let mut diff = lhs.sub(rhs);
        diff.constant += 1;
        BoolExpr::LeZero(diff)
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

    pub fn check_sat(&self) -> Option<Model> {
        let mut cnf = CnfBuilder::new(self.num_bool_vars, self.num_int_vars);
        for a in &self.assertions {
            let lit = cnf.encode(a);
            cnf.add_clause(vec![lit]);
        }
        cnf.solve()
    }
}

/* ---- Tseitin CNF + DPLL(T) ---- */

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
                // Check if the exact negation `-norm + 1 <= 0` already has a literal!
                let mut neg = norm.neg();
                neg.constant += 1;
                if let Some(&neg_lit) = self.lin_to_lit.get(&neg) {
                    return -neg_lit;
                }

                let v = self.fresh_sat_var();
                let pos_c = LinConstraint {
                    terms: norm.terms.clone(),
                    rhs: -norm.constant,
                };
                let neg_c = LinConstraint {
                    terms: neg.terms.clone(),
                    rhs: -neg.constant,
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

    fn solve(&mut self) -> Option<Model> {
        let mut assign: Vec<Option<bool>> = vec![None; self.num_sat_vars + 1];
        let mut level: Vec<usize> = vec![0; self.num_sat_vars + 1];
        let mut trail: Vec<i32> = Vec::with_capacity(self.num_sat_vars);
        // Each entry: (constraint, activating SAT literal, decision level)
        let mut active_lin: Vec<(LinConstraint, i32, usize)> = Vec::new();
        match self.dpll(0, &mut assign, &mut level, &mut trail, &mut active_lin) {
            DpllResult::Sat(m) => Some(m),
            DpllResult::Unsat(_) => None,
        }
    }

    fn assign_lit(
        &self,
        lit: i32,
        cur_level: usize,
        assign: &mut [Option<bool>],
        level: &mut [usize],
        trail: &mut Vec<i32>,
        active_lin: &mut Vec<(LinConstraint, i32, usize)>,
    ) -> bool {
        let var = lit.unsigned_abs() as usize;
        let val = lit > 0;
        if let Some(existing) = assign[var] {
            return existing == val;
        }
        assign[var] = Some(val);
        level[var] = cur_level;
        trail.push(lit);
        if let Some((ref pos_c, ref neg_c)) = self.theory[var] {
            active_lin.push((
                if val { pos_c.clone() } else { neg_c.clone() },
                lit,
                cur_level,
            ));
        }
        true
    }

    fn undo_to(
        &self,
        saved_trail: usize,
        saved_lin: usize,
        assign: &mut [Option<bool>],
        trail: &mut Vec<i32>,
        active_lin: &mut Vec<(LinConstraint, i32, usize)>,
    ) {
        while trail.len() > saved_trail {
            let lit = trail.pop().unwrap();
            assign[lit.unsigned_abs() as usize] = None;
        }
        active_lin.truncate(saved_lin);
    }

    fn propagate(
        &self,
        cur_level: usize,
        assign: &mut [Option<bool>],
        level: &mut [usize],
        trail: &mut Vec<i32>,
        active_lin: &mut Vec<(LinConstraint, i32, usize)>,
    ) -> Result<(), usize> {
        loop {
            let mut changed = false;
            for cl in &self.clauses {
                let mut satisfied = false;
                let mut unassigned_lit = 0i32;
                let mut unassigned_count = 0usize;
                let mut max_conflict_lvl = 0usize;
                for &lit in cl {
                    let var = lit.unsigned_abs() as usize;
                    match assign[var] {
                        Some(v) if v == (lit > 0) => {
                            satisfied = true;
                            break;
                        }
                        Some(_) => {
                            max_conflict_lvl = max_conflict_lvl.max(level[var]);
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
                    if !self.assign_lit(unassigned_lit, cur_level, assign, level, trail, active_lin) {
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

    /// Shrinks an UNSAT set of active linear constraints to a minimal UNSAT core,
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
            if simplex::check_lra(self.num_int_vars, &subset) {
                keep[i] = true; // Needed for UNSAT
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

    fn dpll(
        &mut self,
        cur_level: usize,
        assign: &mut [Option<bool>],
        level: &mut [usize],
        trail: &mut Vec<i32>,
        active_lin: &mut Vec<(LinConstraint, i32, usize)>,
    ) -> DpllResult {
        let lin_before = active_lin.len();
        if let Err(conflict_lvl) = self.propagate(cur_level, assign, level, trail, active_lin) {
            return DpllResult::Unsat(conflict_lvl);
        }

        // Early LRA theory pruning with minimal UNSAT core learning + backjumping.
        if active_lin.len() > lin_before {
            let cs: Vec<LinConstraint> = active_lin.iter().map(|(c, _, _)| c.clone()).collect();
            if !simplex::check_lra(self.num_int_vars, &cs) {
                let backjump_lvl = self.learn_theory_conflict(active_lin);
                return DpllResult::Unsat(backjump_lvl);
            }
        }

        // Pick an unassigned literal from the smallest unsatisfied clause.
        let mut branch_lit: Option<i32> = None;
        let mut best_len = usize::MAX;
        for cl in &self.clauses {
            let mut sat = false;
            let mut first_unassigned = None;
            let mut count = 0;
            for &lit in cl {
                let var = lit.unsigned_abs() as usize;
                match assign[var] {
                    Some(v) if v == (lit > 0) => {
                        sat = true;
                        break;
                    }
                    Some(_) => {}
                    None => {
                        if first_unassigned.is_none() {
                            first_unassigned = Some(lit);
                        }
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

        let Some(lit) = branch_lit else {
            let cs: Vec<LinConstraint> = active_lin.iter().map(|(c, _, _)| c.clone()).collect();
            if let Some(ints) = simplex::check_lia(self.num_int_vars, &cs) {
                let mut bools = vec![false; self.num_orig_bools];
                for i in 0..self.num_orig_bools {
                    bools[i] = assign[self.bool_to_sat[i] as usize].unwrap_or(false);
                }
                return DpllResult::Sat(Model { bools, ints });
            }
            let max_lvl = active_lin.iter().map(|&(_, _, l)| l).max().unwrap_or(0);
            return DpllResult::Unsat(max_lvl);
        };

        let next_lvl = cur_level + 1;
        let saved_trail = trail.len();
        let saved_lin = active_lin.len();

        // Try `lit` true
        let left_backjump = if self.assign_lit(lit, next_lvl, assign, level, trail, active_lin) {
            match self.dpll(next_lvl, assign, level, trail, active_lin) {
                DpllResult::Sat(m) => return DpllResult::Sat(m),
                DpllResult::Unsat(lvl) => lvl,
            }
        } else {
            next_lvl
        };
        self.undo_to(saved_trail, saved_lin, assign, trail, active_lin);

        // If the conflict did not depend on this decision, backjump immediately!
        if left_backjump < next_lvl {
            return DpllResult::Unsat(left_backjump);
        }

        // Try `lit` false
        let right_backjump = if self.assign_lit(-lit, next_lvl, assign, level, trail, active_lin) {
            match self.dpll(next_lvl, assign, level, trail, active_lin) {
                DpllResult::Sat(m) => return DpllResult::Sat(m),
                DpllResult::Unsat(lvl) => lvl,
            }
        } else {
            next_lvl
        };
        self.undo_to(saved_trail, saved_lin, assign, trail, active_lin);

        DpllResult::Unsat(left_backjump.max(right_backjump).min(cur_level))
    }
}

enum DpllResult {
    Sat(Model),
    Unsat(usize),
}
