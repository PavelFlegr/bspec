//! Implication checks between old and new rule/permission bodies for `diff`.
//!
//! A change is safe when every situation the old spec accepted is still accepted by the new
//! one, i.e. `old => new`. We check `old && !new` for satisfiability over a *per-row*
//! encoding: each top-level `forall r: R => body` is instantiated on one arbitrary symbolic row
//! of `R`, fields become free solver variables keyed by name (so old and new specs share them
//! even when declaration order changed), relations become uninterpreted booleans; group membership
//! is a per-group free boolean (a user's direct membership) lifted through each spec's group
//! hierarchy. Every simplification only adds models, so `Unsat` proves the implication; anything
//! the encoding cannot express yields `Unproven` and the caller reports the change as breaking.

use std::collections::HashMap;

use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, SatResult, Solver};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Implication {
    /// `old => new` holds: the change cannot reject anything that was accepted.
    Proven,
    /// Some old-accepted situation is rejected by the new spec.
    Refuted,
    /// The encoding or the solver could not decide.
    Unproven,
}

/// Do the old rules (conjunction) imply the new `goal` rule over existing data?
pub fn rules_imply(old: &Spec, new: &Spec, goal: &Expr) -> Implication {
    let mut world = RowWorld::new(old, new);
    // Old rules are hypotheses: dropping one the encoding cannot express only weakens them.
    let hypotheses: Vec<BoolExpr> = old
        .rules
        .iter()
        .filter_map(|r| world.encode_rule(old, &r.body, true).ok())
        .collect();
    let Ok(goal) = world.encode_rule(new, goal, false) else {
        return Implication::Unproven;
    };
    world.check_violation(BoolExpr::and(hypotheses), goal)
}

/// Does `old_perms` (any permission of `action`) imply `new_perms` for every call? An action
/// without permissions is open to every caller. Parameters are matched by position, so the
/// action signature must be unchanged.
pub fn permissions_imply(
    old: &Spec,
    new: &Spec,
    action: &ActionDecl,
    old_perms: &[&PermissionDecl],
    new_perms: &[&PermissionDecl],
) -> Implication {
    let mut world = RowWorld::new(old, new);
    let mut params = vec![Sym::Int(world.int_var("actor".to_string()))];
    for (i, p) in action.params.iter().enumerate() {
        let key = format!("param{i}");
        params.push(match p.ty {
            ValueType::Bool => Sym::Bool(world.bool_var(key)),
            ValueType::Resource { .. } => Sym::Row(key),
            _ => Sym::Int(world.int_var(key)),
        });
    }
    let mut encode_any = |spec: &Spec, perms: &[&PermissionDecl]| -> Result<BoolExpr, Unsupported> {
        if perms.is_empty() {
            return Ok(BoolExpr::True);
        }
        let mut allowed = Vec::with_capacity(perms.len());
        for perm in perms {
            let mut env: Vec<(String, Sym)> = perm.param_names.iter().cloned().zip(params.iter().cloned()).collect();
            allowed.push(world.encode_bool(spec, &mut env, &perm.body)?);
        }
        Ok(BoolExpr::or(allowed))
    };
    // Unlike rules, an unencodable old permission cannot be dropped: it is a disjunct.
    let (Ok(old_allowed), Ok(new_allowed)) = (encode_any(old, old_perms), encode_any(new, new_perms)) else {
        return Implication::Unproven;
    };
    world.check_violation(old_allowed, new_allowed)
}

/// The expression uses something the per-row encoding does not model (nested quantifiers,
/// non-linear arithmetic, layered state projections, ...).
struct Unsupported;

/// A symbolic value: a solver term, or a row identified by a stable key (its fields are the
/// variables `"<key>.<field>"`).
#[derive(Clone)]
enum Sym {
    Bool(BoolExpr),
    Int(LinExpr),
    Row(String),
}

/// Solver plus name-keyed variables shared between the old and new encodings.
struct RowWorld<'old> {
    old: &'old Spec,
    solver: Solver,
    int_vars: HashMap<String, usize>,
    bool_vars: HashMap<String, usize>,
    /// Distinct integer ids for named constants (states, system actors).
    constants: HashMap<String, i64>,
    /// Systems declared in the old or the new spec.
    system_names: Vec<String>,
}

impl<'old> RowWorld<'old> {
    fn new(old: &'old Spec, new: &Spec) -> Self {
        let mut system_names: Vec<String> = old.systems.iter().map(|s| s.name.clone()).collect();
        for system in &new.systems {
            if !system_names.contains(&system.name) {
                system_names.push(system.name.clone());
            }
        }
        let mut world = Self {
            system_names,
            old,
            solver: Solver::new(),
            int_vars: HashMap::new(),
            bool_vars: HashMap::new(),
            constants: HashMap::new(),
        };
        // If an old resource `A` had a `ref B` field, any existing `A` row references an
        // existing `B` row, so `nonempty:A -> nonempty:B`.
        for or in &old.resources {
            for f in &or.fields {
                if let ValueType::Resource { name: target_res, .. } = &f.ty {
                    if target_res != &or.name && old.resources.iter().any(|r| &r.name == target_res) {
                        let imp = BoolExpr::implies(world.nonempty(&or.name), world.nonempty(target_res));
                        world.solver.assert(imp);
                    }
                }
            }
        }
        world
    }

    /// Is `hypothesis && !goal` unsatisfiable?
    fn check_violation(mut self, hypothesis: BoolExpr, goal: BoolExpr) -> Implication {
        self.solver.assert(hypothesis);
        self.solver.assert(BoolExpr::not(goal));
        match self.solver.check_sat() {
            SatResult::Unsat => Implication::Proven,
            SatResult::Sat(_) => Implication::Refuted,
            SatResult::Unknown => Implication::Unproven,
        }
    }

    fn int_var(&mut self, key: String) -> LinExpr {
        let next = &mut self.solver;
        LinExpr::var(*self.int_vars.entry(key).or_insert_with(|| next.fresh_int()))
    }

    fn bool_var(&mut self, key: String) -> BoolExpr {
        let next = &mut self.solver;
        BoolExpr::Var(*self.bool_vars.entry(key).or_insert_with(|| next.fresh_bool()))
    }

    fn constant(&mut self, key: String) -> LinExpr {
        let next_id = self.constants.len() as i64;
        LinExpr::constant(*self.constants.entry(key).or_insert(next_id))
    }

    fn state_constant(&mut self, res_name: &str, state: &str) -> LinExpr {
        self.constant(format!("state:{res_name}:{state}"))
    }

    fn nonempty(&mut self, res_name: &str) -> BoolExpr {
        self.bool_var(format!("nonempty:{res_name}"))
    }

    /// Encodes a rule: top-level conjunctions of quantifier-free formulas and `forall` over one
    /// arbitrary row. Guarding each universal quantification over `R` by `nonempty:R` ensures
    /// contradictory or vacuous universal rules on an uninhabited resource `Card` (`forall c:
    /// Card => false`) only force `nonempty:Card = false` instead of making all hypotheses
    /// globally UNSAT and vacuously proving breaking rules on unrelated resources.
    fn encode_rule(&mut self, spec: &Spec, body: &Expr, is_hypothesis: bool) -> Result<BoolExpr, Unsupported> {
        match &body.kind {
            ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => Ok(BoolExpr::and(vec![
                self.encode_rule(spec, lhs, is_hypothesis)?,
                self.encode_rule(spec, rhs, is_hypothesis)?,
            ])),
            ExprKind::Quant { is_forall: true, var_name, res_name, body, .. } => {
                // A resource that did not exist before has no rows that a new rule could reject.
                if !self.old.resources.iter().any(|r| &r.name == res_name) {
                    return Ok(BoolExpr::True);
                }
                let mut clauses = Vec::new();
                let mut env = vec![(var_name.clone(), Sym::Row(format!("row:{res_name}")))];
                let primary = self.encode_bool(spec, &mut env, body)?;
                let nonempty_res = self.nonempty(res_name);
                clauses.push(BoolExpr::implies(nonempty_res, primary));

                // In hypotheses, also instantiate on direct `ref` targets of old resources so
                // `forall c: Card => c.n >= 0` implies `forall a: Account => a.card.n >= 0`.
                if is_hypothesis {
                    let old_refs: Vec<(String, String)> = self
                        .old
                        .resources
                        .iter()
                        .flat_map(|or| {
                            or.fields.iter().filter_map(move |f| match &f.ty {
                                ValueType::Resource { name: t, .. } if t == res_name => {
                                    Some((or.name.clone(), f.name.clone()))
                                }
                                _ => None,
                            })
                        })
                        .collect();
                    for (owner_res, field_name) in old_refs {
                        let mut ref_env = vec![(var_name.clone(), Sym::Row(format!("row:{owner_res}.{field_name}")))];
                        if let Ok(inst) = self.encode_bool(spec, &mut ref_env, body) {
                            let nonempty_owner = self.nonempty(&owner_res);
                            clauses.push(BoolExpr::implies(nonempty_owner, inst));
                        }
                    }
                }
                Ok(BoolExpr::and(clauses))
            }
            _ => self.encode_bool(spec, &mut Vec::new(), body),
        }
    }

    fn encode_bool(&mut self, spec: &Spec, env: &mut Vec<(String, Sym)>, e: &Expr) -> Result<BoolExpr, Unsupported> {
        match self.encode(spec, env, e)? {
            Sym::Bool(b) => Ok(b),
            _ => Err(Unsupported),
        }
    }

    fn encode_int(&mut self, spec: &Spec, env: &mut Vec<(String, Sym)>, e: &Expr) -> Result<LinExpr, Unsupported> {
        match self.encode(spec, env, e)? {
            Sym::Int(i) => Ok(i),
            // Rows compare by identity.
            Sym::Row(key) => Ok(self.int_var(format!("id:{key}"))),
            Sym::Bool(_) => Err(Unsupported),
        }
    }

    fn encode(&mut self, spec: &Spec, env: &mut Vec<(String, Sym)>, e: &Expr) -> Result<Sym, Unsupported> {
        Ok(match &e.kind {
            ExprKind::IntLit(n) => Sym::Int(LinExpr::constant(*n)),
            ExprKind::BoolLit(b) => Sym::Bool(if *b { BoolExpr::True } else { BoolExpr::False }),
            ExprKind::Ident { name, state_res_idx: Some(ridx), state_val_idx: Some(_), .. } => {
                Sym::Int(self.state_constant(&spec.resources[*ridx].name, name))
            }
            ExprKind::Ident { name, system_idx: Some(_), .. } => Sym::Int(self.constant(format!("system:{name}"))),
            ExprKind::Ident { name, .. } => {
                env.iter().rev().find(|(n, _)| n == name).map(|(_, v)| v.clone()).ok_or(Unsupported)?
            }
            ExprKind::Field { target, field, res_idx, field_idx } => {
                let Sym::Row(row) = self.encode(spec, env, target)? else {
                    return Err(Unsupported);
                };
                let res = &spec.resources[res_idx.ok_or(Unsupported)?];
                match field_idx {
                    None => Sym::Int(self.state_of(res, &row)?),
                    Some(_) => {
                        let key = format!("{row}.{field}");
                        match e.ty {
                            ValueType::Bool => Sym::Bool(self.bool_var(key)),
                            ValueType::Resource { .. } => Sym::Row(key),
                            _ => Sym::Int(self.int_var(key)),
                        }
                    }
                }
            }
            ExprKind::RelCall { name, arg0, arg1, .. } => {
                let (a, b) = (self.encode_int(spec, env, arg0)?, self.encode_int(spec, env, arg1)?);
                Sym::Bool(self.bool_var(format!("rel:{name}:{a:?}:{b:?}")))
            }
            ExprKind::InGroup { actor, group_name, .. } => {
                let a = self.encode_int(spec, env, actor)?;
                Sym::Bool(self.group_membership(spec, &a, group_name))
            }
            ExprKind::Unary { op: UnaryOp::Not, operand } => Sym::Bool(BoolExpr::not(self.encode_bool(spec, env, operand)?)),
            ExprKind::Unary { op: UnaryOp::Neg, operand } => Sym::Int(self.encode_int(spec, env, operand)?.neg()),
            ExprKind::Binary { op, lhs, rhs } => self.encode_binary(spec, env, *op, lhs, rhs)?,
            ExprKind::Quant { .. } => return Err(Unsupported),
        })
    }

    fn encode_binary(&mut self, spec: &Spec, env: &mut Vec<(String, Sym)>, op: BinaryOp, lhs: &Expr, rhs: &Expr) -> Result<Sym, Unsupported> {
        use BinaryOp::*;
        if matches!(op, And | Or | Implies) {
            let (l, r) = (self.encode_bool(spec, env, lhs)?, self.encode_bool(spec, env, rhs)?);
            return Ok(Sym::Bool(match op {
                And => BoolExpr::and(vec![l, r]),
                Or => BoolExpr::or(vec![l, r]),
                _ => BoolExpr::implies(l, r),
            }));
        }
        if matches!(op, Eq | Neq) {
            if let Some(matches_state) = self.encode_projected_state_eq(spec, env, lhs, rhs)? {
                return Ok(Sym::Bool(if op == Eq { matches_state } else { BoolExpr::not(matches_state) }));
            }
        }
        if matches!(op, Eq | Neq) && lhs.ty == ValueType::Bool {
            let (l, r) = (self.encode_bool(spec, env, lhs)?, self.encode_bool(spec, env, rhs)?);
            let same = BoolExpr::and(vec![BoolExpr::implies(l.clone(), r.clone()), BoolExpr::implies(r, l)]);
            return Ok(Sym::Bool(if op == Eq { same } else { BoolExpr::not(same) }));
        }
        let (l, r) = (self.encode_int(spec, env, lhs)?, self.encode_int(spec, env, rhs)?);
        Ok(match op {
            Add => Sym::Int(l.add(&r)),
            Sub => Sym::Int(l.sub(&r)),
            Mul if l.terms.is_empty() => Sym::Int(r.scale_by_constant(&l)),
            Mul if r.terms.is_empty() => Sym::Int(l.scale_by_constant(&r)),
            Mul => return Err(Unsupported),
            Eq => Sym::Bool(BoolExpr::eq_lin(&l, &r)),
            Neq => Sym::Bool(BoolExpr::neq_lin(&l, &r)),
            Lt => Sym::Bool(BoolExpr::lt(&l, &r)),
            Le => Sym::Bool(BoolExpr::le(&l, &r)),
            Gt => Sym::Bool(BoolExpr::gt(&l, &r)),
            Ge => Sym::Bool(BoolExpr::ge(&l, &r)),
            And | Or | Implies => unreachable!("handled above"),
        })
    }

    /// `x.state == S` (or `S == x.state`) under refinement maps, as the verifier reads it: it
    /// also matches every state of a strictly lower layer than the one the comparison was
    /// written in that maps (transitively) to `S`. `None` when the comparison is not against a
    /// state constant; the plain encoding applies then. Every state is its own constant, so a
    /// child state is distinct from its parent everywhere else (`x.state == Child`).
    fn encode_projected_state_eq(
        &mut self,
        spec: &Spec,
        env: &mut Vec<(String, Sym)>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<Option<BoolExpr>, Unsupported> {
        let state_constant = |e: &Expr| match &e.kind {
            ExprKind::Ident { state_res_idx: Some(r), state_val_idx: Some(s), .. } => Some((*r, *s)),
            _ => None,
        };
        let ((ridx, target), row_state, written_in) = match (state_constant(lhs), state_constant(rhs)) {
            (None, Some(constant)) => (constant, lhs, rhs.origin_layer),
            (Some(constant), None) => (constant, rhs, lhs.origin_layer),
            _ => return Ok(None),
        };
        let matching = states_matched_by(spec, ridx, target, written_in);
        if matching.len() == 1 {
            return Ok(None);
        }
        let state = self.encode_int(spec, env, row_state)?;
        let res = &spec.resources[ridx];
        Ok(Some(BoolExpr::or(
            matching.into_iter().map(|s| BoolExpr::eq_lin(&state, &self.state_constant(&res.name, &res.states[s]))).collect(),
        )))
    }

    /// The state of `row`, constrained to the states the resource had in the old spec (rows of
    /// existing data cannot be in a state that did not exist yet). A resource that had no
    /// states in the old spec (stateless, or new behind a new `ref` field) gives no such
    /// constraint: an empty disjunction would be `false` and make every implication vacuous.
    /// Refinement maps only change what comparisons mean (`encode_projected_state_eq`).
    fn state_of(&mut self, res: &ResourceDecl, row: &str) -> Result<LinExpr, Unsupported> {
        let key = format!("{row}.state");
        let is_new = !self.int_vars.contains_key(&key);
        let state = self.int_var(key);
        if is_new {
            let old_states = self.old.resources.iter().find(|r| r.name == res.name).map(|r| r.states.clone()).unwrap_or_default();
            if !old_states.is_empty() {
                let in_old_state = old_states
                    .iter()
                    .map(|s| BoolExpr::eq_lin(&state, &self.state_constant(&res.name, s)))
                    .collect();
                self.solver.assert(BoolExpr::or(in_old_state));
            }
        }
        Ok(state)
    }

    /// `actor in group` under `spec`'s hierarchy. Users' direct memberships are shared free
    /// booleans (data), but which groups include them is decided by `spec.group_closure`, and
    /// named systems have the fixed memberships `spec` declares (none if `spec` lacks the
    /// system). Systems are matched by identity against every system of either spec, so a
    /// system actor can never fall back to the free "user" memberships.
    fn group_membership(&mut self, spec: &Spec, actor: &LinExpr, group_name: &str) -> BoolExpr {
        let Some(group) = spec.groups.iter().position(|g| g.name == group_name) else {
            return BoolExpr::False;
        };
        let mut is_some_system = Vec::new();
        let mut member_as_system = Vec::new();
        for system_name in self.system_names.clone() {
            let is_this_system = BoolExpr::eq_lin(actor, &self.constant(format!("system:{system_name}")));
            let declared = spec.systems.iter().find(|s| s.name == system_name);
            if declared.is_some_and(|s| s.group_idxs.iter().any(|&g| spec.group_closure[g][group])) {
                member_as_system.push(is_this_system.clone());
            }
            is_some_system.push(is_this_system);
        }
        let member_via_direct_group = (0..spec.groups.len())
            .filter(|&direct| spec.group_closure[direct][group])
            .map(|direct| self.bool_var(format!("group:{}:{actor:?}", spec.groups[direct].name)))
            .collect();
        let as_user = BoolExpr::and(vec![
            BoolExpr::not(BoolExpr::or(is_some_system)),
            BoolExpr::or(member_via_direct_group),
        ]);
        member_as_system.push(as_user);
        BoolExpr::or(member_as_system)
    }
}

/// The states (indices into resource `ridx`) that `x.state == target` matches when the
/// comparison is written in layer `written_in`: `target` itself, and every state of a strictly
/// lower layer that maps (transitively) to it. This is the verifier's reading (see
/// `eval_projected_state_eq`), so the same text means a different predicate when either the
/// comparison or a child state moves to another layer.
pub(super) fn states_matched_by(spec: &Spec, ridx: usize, target: usize, written_in: usize) -> Vec<usize> {
    let res = &spec.resources[ridx];
    (0..res.states.len())
        .filter(|&s| {
            s == target
                || (state_maps_to(res, s, target)
                    && is_strict_descendant_layer(spec, res.state_layer.get(s).copied(), written_in))
        })
        .collect()
}

/// Does state `st` map (through one or more `map Child -> Parent` steps) to `target`?
fn state_maps_to(res: &ResourceDecl, mut st: usize, target: usize) -> bool {
    // Bounded: a malformed map must not loop forever.
    for _ in 0..res.states.len() {
        match res.state_parent_map.get(st).copied().flatten() {
            Some(parent) if parent == target => return true,
            Some(parent) => st = parent,
            None => return false,
        }
    }
    false
}

/// Is `layer` a strict descendant of `ancestor` in `spec`'s layer tree?
fn is_strict_descendant_layer(spec: &Spec, layer: Option<usize>, ancestor: usize) -> bool {
    let mut current = layer;
    for _ in 0..spec.layers.len() {
        match current.and_then(|l| spec.layers.get(l)).and_then(|l| l.parent_idx) {
            Some(parent) if parent == ancestor => return true,
            parent => current = parent,
        }
        if current.is_none() {
            return false;
        }
    }
    false
}
