//! Expression evaluation, uninterpreted static relations/groups/quantifiers, and counterexample
//! value formatting for symbolic flow execution.

use super::constraints::{iff, same_val};
use super::replay::collect_read_cells;
use super::{Binding, Cell, RowValues, StaticApplication, StaticFn, SymExec};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, Model};
use crate::verify::{json_escape_str, Val, Verifier};

impl SymExec<'_, '_> {
    pub(super) fn eval(&mut self, e: &Expr) -> Val {
        match &e.kind {
            ExprKind::IntLit(n) => Val::Int(LinExpr::constant(*n)),
            ExprKind::BoolLit(b) => Val::Bool(if *b { BoolExpr::True } else { BoolExpr::False }),
            ExprKind::Ident { name, state_val_idx, system_idx, .. } => {
                if let Some(s) = state_val_idx {
                    return Val::Int(LinExpr::constant(*s as i64));
                }
                if let Some(sys) = system_idx {
                    return Val::Int(LinExpr::constant(system_actor_value(*sys)));
                }
                match self.lookup(name).cloned() {
                    Some(Binding::Row(h)) => Val::Int(self.handle_id(h)),
                    Some(Binding::Scalar(v)) => v,
                    None => self.fresh_value(&e.ty),
                }
            }
            ExprKind::Field { target, field_idx, res_idx, .. } => {
                let Some(handle) = self.target_handle(target, *res_idx) else { return self.fresh_value(&e.ty) };
                self.read_cell(handle, Cell::of_field(*field_idx)).unwrap_or_else(|| self.fresh_value(&e.ty))
            }
            ExprKind::RelCall { arg0, arg1, rel_idx: Some(rel), .. } => {
                let args = vec![self.eval(arg0).into_int(), self.eval(arg1).into_int()];
                Val::Bool(self.static_application(StaticFn::Relation(*rel), args))
            }
            ExprKind::InGroup { actor, group_idx: Some(group), .. } => {
                let args = vec![self.eval(actor).into_int()];
                Val::Bool(self.static_application(StaticFn::Group(*group), args))
            }
            ExprKind::RelCall { .. } | ExprKind::InGroup { .. } => Val::Bool(self.store.fresh_bool()),
            ExprKind::Quant { .. } => Val::Bool(self.quantifier_value(e)),
            ExprKind::Unary { op, operand } => {
                let v = self.eval(operand);
                match op {
                    UnaryOp::Not => Val::Bool(BoolExpr::not(v.into_bool())),
                    UnaryOp::Neg => Val::Int(v.into_int().neg()),
                }
            }
            ExprKind::Binary { op: op @ (BinaryOp::Eq | BinaryOp::Neq), lhs, rhs } if self.row_pair(lhs, rhs).is_some() => {
                let (a, b) = self.row_pair(lhs, rhs).expect("checked");
                let same = self.same_row(a, b);
                Val::Bool(if *op == BinaryOp::Eq { same } else { BoolExpr::not(same) })
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.eval(lhs);
                let r = self.eval(rhs);
                self.eval_binary(e, *op, lhs, rhs, l, r)
            }
        }
    }

    /// `a == b` on two row names compares the rows, not their (label) ids.
    fn row_pair(&self, lhs: &Expr, rhs: &Expr) -> Option<(usize, usize)> {
        let row = |e: &Expr| match &e.kind {
            ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => self.lookup_row(name),
            _ => None,
        };
        let (a, b) = (row(lhs)?, row(rhs)?);
        (self.handles[a].ridx == self.handles[b].ridx).then_some((a, b))
    }

    /// The handle a field access reads: a bound row, or the row a reference value points to.
    fn target_handle(&mut self, target: &Expr, res_idx: Option<usize>) -> Option<usize> {
        if let ExprKind::Ident { name, .. } = &target.kind {
            if let Some(handle) = self.lookup_row(name) {
                return Some(handle);
            }
        }
        let ridx = res_idx?;
        let id = self.eval(target).into_int();
        Some(self.bind_reference(ridx, id))
    }

    /// A relation, group membership, or primary-key match: unknown, but the same for equal arguments.
    pub(super) fn static_application(&mut self, function: StaticFn, args: Vec<LinExpr>) -> BoolExpr {
        if let Some(app) = self.static_applications.iter().find(|a| a.function == function && a.args == args) {
            return app.holds.clone();
        }
        let holds = match (function, args.as_slice()) {
            (StaticFn::Group(group), [actor]) => self.known_system_membership(group, actor),
            _ => None,
        }
        .unwrap_or_else(|| self.store.fresh_bool());
        let mut consistency = Vec::new();
        for app in self.static_applications.iter().filter(|a| a.function == function) {
            let same_args = BoolExpr::and(args.iter().zip(&app.args).map(|(x, y)| BoolExpr::eq_lin(x, y)).collect());
            consistency.push(BoolExpr::implies(same_args, iff(holds.clone(), app.holds.clone())));
        }
        for c in consistency {
            self.store.constrain(c);
        }
        self.static_applications.push(StaticApplication { function, args, holds: holds.clone() });
        holds
    }

    /// Named systems have fixed group memberships.
    fn known_system_membership(&self, group: usize, actor: &LinExpr) -> Option<BoolExpr> {
        if !actor.terms.is_empty() {
            return None;
        }
        let spec = self.verifier.spec;
        let system = usize::try_from(-1 - actor.constant).ok().filter(|&s| s < spec.systems.len())?;
        let member = spec.systems[system].group_idxs.iter().any(|&g| spec.group_closure[g][group]);
        Some(if member { BoolExpr::True } else { BoolExpr::False })
    }

    /// Quantifiers in flow conditions are not expanded, but one quantifier evaluated again with
    /// the same free values, while no cell it reads (and no row of a type it ranges over)
    /// changed, has the same (unknown) truth value.
    fn quantifier_value(&mut self, e: &Expr) -> BoolExpr {
        let mut read_cells = Vec::new();
        collect_read_cells(e, &mut read_cells);
        let mut free_names = Vec::new();
        collect_idents(e, &mut free_names);
        let mut key = format!("{}:{}:{}|g{}", e.loc.file, e.loc.line, e.loc.col, self.generation);
        for (t, cell) in read_cells {
            let epoch = self.cell_epochs.get(&(t, cell)).copied().unwrap_or(0);
            key.push_str(&format!("|{}.{:?}@{}", t, cell, epoch));
        }
        for name in free_names {
            match self.lookup(&name) {
                Some(Binding::Row(h)) => key.push_str(&format!("|{}=row{}", name, h)),
                Some(Binding::Scalar(Val::Int(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                Some(Binding::Scalar(Val::Bool(v))) => key.push_str(&format!("|{}={:?}", name, v)),
                None => {}
            }
        }
        if let Some((_, value)) = self.quantifier_values.iter().find(|(k, _)| *k == key) {
            return value.clone();
        }
        let value = self.store.fresh_bool();
        self.quantifier_values.push((key, value.clone()));
        value
    }

    fn eval_binary(&mut self, e: &Expr, op: BinaryOp, lhs: &Expr, rhs: &Expr, l: Val, r: Val) -> Val {
        match op {
            BinaryOp::Add => Val::Int(l.into_int().add(&r.into_int())),
            BinaryOp::Sub => Val::Int(l.into_int().sub(&r.into_int())),
            BinaryOp::Mul => {
                let (li, ri) = (l.into_int(), r.into_int());
                if li.terms.is_empty() {
                    Val::Int(ri.scale(li.constant))
                } else if ri.terms.is_empty() {
                    Val::Int(li.scale(ri.constant))
                } else {
                    // Non-linear (rejected by sema): over-approximate with an unknown value.
                    self.saw_nonlinear = true;
                    Val::Int(self.store.fresh_int())
                }
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let equal = match (l, r) {
                    (Val::Int(a), Val::Int(b)) => self
                        .verifier
                        .eval_projected_state_eq(e.origin_layer, lhs, rhs, &a, &b)
                        .unwrap_or_else(|| BoolExpr::eq_lin(&a, &b)),
                    (a, b) => iff(a.into_bool(), b.into_bool()),
                };
                Val::Bool(if op == BinaryOp::Eq { equal } else { BoolExpr::not(equal) })
            }
            BinaryOp::Lt => Val::Bool(BoolExpr::lt(&l.into_int(), &r.into_int())),
            BinaryOp::Le => Val::Bool(BoolExpr::le(&l.into_int(), &r.into_int())),
            BinaryOp::Gt => Val::Bool(BoolExpr::gt(&l.into_int(), &r.into_int())),
            BinaryOp::Ge => Val::Bool(BoolExpr::ge(&l.into_int(), &r.into_int())),
            BinaryOp::And => Val::Bool(BoolExpr::and(vec![l.into_bool(), r.into_bool()])),
            BinaryOp::Or => Val::Bool(BoolExpr::or(vec![l.into_bool(), r.into_bool()])),
            BinaryOp::Implies => Val::Bool(BoolExpr::implies(l.into_bool(), r.into_bool())),
        }
    }
}

/// Plain variable names in `e` (not state values or systems).
fn collect_idents(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Ident { name, state_val_idx: None, system_idx: None, .. } => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        ExprKind::Field { target, .. } => collect_idents(target, out),
        ExprKind::Quant { body, .. } => collect_idents(body, out),
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_idents(arg0, out);
            collect_idents(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => collect_idents(actor, out),
        ExprKind::Unary { operand, .. } => collect_idents(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_idents(lhs, out);
            collect_idents(rhs, out);
        }
        _ => {}
    }
}

/// Named systems as actor values; generic actors are unconstrained integers.
pub(super) fn system_actor_value(system_idx: usize) -> i64 {
    -1 - system_idx as i64
}

pub(in crate::verify) fn val_equal(a: &Val, b: &Val) -> BoolExpr {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => BoolExpr::eq_lin(x, y),
        (x, y) => iff(x.clone().into_bool(), y.clone().into_bool()),
    }
}

pub(super) fn row_values_equal(a: &RowValues, b: &RowValues) -> BoolExpr {
    let mut eqs = Vec::new();
    for cell in a.cells() {
        if let (Some(va), Some(vb)) = (a.get(cell), b.get(cell)) {
            if !same_val(&va, &vb) {
                eqs.push(val_equal(&va, &vb));
            }
        }
    }
    BoolExpr::and(eqs)
}

/// JSON snapshot `{"state":..., field: value, ...}` of a row under a model.
pub(in crate::verify) fn fmt_row_snapshot(m: &Model, res: &ResourceDecl, row: &RowValues) -> String {
    let mut parts = Vec::new();
    if let Some(st) = &row.state {
        parts.push(format!("\"state\":{}", json_escape_str(&state_name(m, res, st))));
    }
    for (f, val) in res.fields.iter().zip(&row.fields) {
        parts.push(format!("{}:{}", json_escape_str(&f.name), fmt_value(m, val)));
    }
    format!("{{{}}}", parts.join(","))
}

pub(in crate::verify) fn fmt_value(m: &Model, val: &Val) -> String {
    match val {
        Val::Int(l) => Verifier::eval_model_lin(m, l).to_string(),
        Val::Bool(b) => Verifier::eval_model_bool(m, b).to_string(),
    }
}

pub(in crate::verify) fn state_name(m: &Model, res: &ResourceDecl, st: &LinExpr) -> String {
    let idx = Verifier::eval_model_lin(m, st);
    usize::try_from(idx)
        .ok()
        .and_then(|i| res.states.get(i))
        .cloned()
        .unwrap_or_else(|| "?".to_string())
}
