use std::collections::HashMap;

use super::rat::Rat;

/// Linear inequality: `sum(coeff_i * x_i) <= rhs`.
#[derive(Debug, Clone)]
pub struct LinConstraint {
    pub terms: Vec<(usize, i64)>,
    pub rhs: i64,
}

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
    fn from_constraints(num_vars: usize, constraints: &[LinConstraint]) -> Option<Self> {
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
                    return None; // Trivially UNSAT: 0 <= negative
                }
                continue;
            }
            if c.terms.len() == 1 {
                let (var, coeff) = c.terms[0];
                if coeff > 0 {
                    let bound = Rat::new(c.rhs as i128, coeff as i128);
                    upper[var] = Some(match upper[var] {
                        Some(old) => old.min(bound),
                        None => bound,
                    });
                } else {
                    // coeff < 0: coeff * x <= rhs  <=>  x >= rhs / coeff
                    let bound = Rat::new(c.rhs as i128, coeff as i128);
                    lower[var] = Some(match lower[var] {
                        Some(old) => old.max(bound),
                        None => bound,
                    });
                }
                if let (Some(lo), Some(hi)) = (lower[var], upper[var]) {
                    if lo > hi {
                        return None;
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
                let bound = Rat::from_int(-(c.rhs as i128));
                slack_lower[s_idx] = Some(match slack_lower[s_idx] {
                    Some(old) => old.max(bound),
                    None => bound,
                });
            } else {
                let bound = Rat::from_int(c.rhs as i128);
                slack_upper[s_idx] = Some(match slack_upper[s_idx] {
                    Some(old) => old.min(bound),
                    None => bound,
                });
            }
            if let (Some(lo), Some(hi)) = (slack_lower[s_idx], slack_upper[s_idx]) {
                if lo > hi {
                    return None;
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
                if x < lo {
                    x = lo;
                }
            }
            if let Some(hi) = upper[v] {
                if x > hi {
                    x = hi;
                }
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
                let rk = Rat::from_int(k as i128);
                sum = sum + rk * val[v];
                row.push((v, rk));
            }
            rows[b] = row;
            val[b] = sum;
        }

        Some(Self {
            num_orig_vars: num_vars,
            total_vars,
            is_basic,
            rows,
            val,
            lower,
            upper,
        })
    }

    /// Dutertre–de Moura Simplex with Bland's rule (guaranteed termination, no cycling).
    fn check_lra(&mut self) -> bool {
        let max_pivots = 4096;
        for _ in 0..max_pivots {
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
                return true; // All bounds satisfied!
            };

            // Bland's rule: find smallest-index non-basic variable in row `b` that can move `b` toward `target`.
            let mut chosen: Option<(usize, Rat)> = None;
            for &(n, coeff) in &self.rows[b] {
                let can_move = if below_lower {
                    (coeff.is_pos() && self.upper[n].map_or(true, |hi| self.val[n] < hi))
                        || (coeff.is_neg() && self.lower[n].map_or(true, |lo| self.val[n] > lo))
                } else {
                    (coeff.is_neg() && self.upper[n].map_or(true, |hi| self.val[n] < hi))
                        || (coeff.is_pos() && self.lower[n].map_or(true, |lo| self.val[n] > lo))
                };
                if can_move {
                    if chosen.map_or(true, |(best_n, _)| n < best_n) {
                        chosen = Some((n, coeff));
                    }
                }
            }

            let Some((n, coeff)) = chosen else {
                return false; // UNSAT
            };

            self.pivot_and_update(b, n, coeff, target);
        }
        false
    }

    fn pivot_and_update(&mut self, b: usize, n: usize, a_bn: Rat, target_b: Rat) {
        let theta = (target_b - self.val[b]) / a_bn;
        self.val[b] = target_b;
        self.val[n] = self.val[n] + theta;

        // Solve row `b` for `n`: n = (1/a_bn) * b + sum_{j != n} (-a_bj / a_bn) * j
        let inv = Rat::ONE / a_bn;
        let old_row_b = std::mem::take(&mut self.rows[b]);
        let mut new_row_n = Vec::with_capacity(old_row_b.len());
        new_row_n.push((b, inv));
        for &(j, c) in &old_row_b {
            if j != n {
                new_row_n.push((j, -(c * inv)));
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
            self.val[r] = self.val[r] + a_rn * theta;

            // Remove `n` from row `r`, then add `a_rn * new_row_n`.
            self.rows[r].swap_remove(pos);
            for &(j, c_nj) in &new_row_n {
                let delta = a_rn * c_nj;
                if let Some(entry) = self.rows[r].iter_mut().find(|(v, _)| *v == j) {
                    entry.1 = entry.1 + delta;
                } else {
                    self.rows[r].push((j, delta));
                }
            }
            self.rows[r].retain(|&(_, c)| !c.is_zero());
        }

        self.is_basic[b] = false;
        self.is_basic[n] = true;
        self.rows[n] = new_row_n;
    }

    fn tighten_upper(&mut self, var: usize, hi: Rat) -> bool {
        self.upper[var] = Some(match self.upper[var] {
            Some(old) => old.min(hi),
            None => hi,
        });
        if let (Some(l), Some(u)) = (self.lower[var], self.upper[var]) {
            if l > u {
                return false;
            }
        }
        if !self.is_basic[var] && self.val[var] > hi {
            self.update_non_basic(var, hi);
        }
        true
    }

    fn tighten_lower(&mut self, var: usize, lo: Rat) -> bool {
        self.lower[var] = Some(match self.lower[var] {
            Some(old) => old.max(lo),
            None => lo,
        });
        if let (Some(l), Some(u)) = (self.lower[var], self.upper[var]) {
            if l > u {
                return false;
            }
        }
        if !self.is_basic[var] && self.val[var] < lo {
            self.update_non_basic(var, lo);
        }
        true
    }

    fn update_non_basic(&mut self, n: usize, new_val: Rat) {
        let delta = new_val - self.val[n];
        self.val[n] = new_val;
        for r in 0..self.total_vars {
            if !self.is_basic[r] {
                continue;
            }
            if let Some(&(_, coeff)) = self.rows[r].iter().find(|&&(v, _)| v == n) {
                self.val[r] = self.val[r] + coeff * delta;
            }
        }
    }

    /// Branch-and-bound over original integer variables.
    fn check_lia(&mut self, budget: &mut usize) -> Option<Vec<i64>> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;

        if !self.check_lra() {
            return None;
        }

        // Find first fractional original variable.
        let mut frac_var: Option<(usize, i128)> = None;
        for v in 0..self.num_orig_vars {
            if !self.val[v].is_int() {
                frac_var = Some((v, self.val[v].floor()));
                break;
            }
        }

        let Some((v, fl)) = frac_var else {
            return Some(
                (0..self.num_orig_vars)
                    .map(|i| self.val[i].num as i64)
                    .collect(),
            );
        };

        // Branch 1: x_v <= floor
        let mut left = self.clone();
        if left.tighten_upper(v, Rat::from_int(fl)) {
            if let Some(model) = left.check_lia(budget) {
                return Some(model);
            }
        }

        // Branch 2: x_v >= floor + 1
        let mut right = self.clone();
        if right.tighten_lower(v, Rat::from_int(fl + 1)) {
            if let Some(model) = right.check_lia(budget) {
                return Some(model);
            }
        }

        None
    }
}

/// Fast rational feasibility check (used for pruning partial boolean assignments).
pub fn check_lra(num_vars: usize, constraints: &[LinConstraint]) -> bool {
    let Some(mut tab) = Tableau::from_constraints(num_vars, constraints) else {
        return false;
    };
    tab.check_lra()
}

/// Exact integer feasibility check returning a concrete integer assignment.
pub fn check_lia(num_vars: usize, constraints: &[LinConstraint]) -> Option<Vec<i64>> {
    let mut tab = Tableau::from_constraints(num_vars, constraints)?;
    let mut budget = 1024;
    tab.check_lia(&mut budget)
}
