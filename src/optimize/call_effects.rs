//! What a `call` may read and write, transitively, for the flow rewrites.
//!
//! The rewrites move statements across calls (hoisting) and copy conditions past them
//! (re-check under lock), so they must know which row cells a callee touches. This is the
//! read/write counterpart of `verify::symexec::effects` (which only tracks writes, by cell
//! index, after sema): it works on names, so it also runs on specs that were only parsed.
//!
//! A cell is `(row type, field)`; the type is `None` when unknown (a computed row such as
//! `a.link`), which callers must treat as "may be any row". `state` is a field, and
//! [`DELETED`] stands for "the row may be deleted".

use std::collections::{HashMap, HashSet};

use crate::ast::*;

/// Pseudo-field written when a row may be deleted.
pub const DELETED: &str = "*";

/// `(row type, field)`; `None` type = unknown row.
pub type TypedCell = (Option<String>, String);

/// The cells an action touches, kept per parameter so a caller can tell whether a row it
/// passes is read or written.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct CallSummary {
    /// Fields read through each parameter (indexed like the action's params).
    pub param_reads: Vec<HashSet<String>>,
    /// Fields written through each parameter ([`DELETED`] for a delete).
    pub param_writes: Vec<HashSet<String>>,
    /// Cells read on rows the action finds itself (query, loop, quantifier, call result).
    pub found_reads: HashSet<TypedCell>,
    /// Cells written on rows the action finds itself (including upserts and `delete by`).
    pub found_writes: HashSet<TypedCell>,
}

/// Action name -> summary.
pub type CallSummaries = HashMap<String, CallSummary>;

/// Which row a name in the scanned body denotes.
#[derive(Clone, Debug)]
enum Origin {
    Param(usize),
    /// A row the body found itself, of this type (`None` if unknown).
    Found(Option<String>),
}

/// Summaries of every action, computed as a fixpoint so (mutually) recursive calls converge.
pub fn call_summaries(spec: &Spec) -> CallSummaries {
    let returned: HashMap<&str, String> = spec
        .actions
        .iter()
        .filter_map(|a| match &a.return_type {
            Some(ValueType::Resource { name, .. }) => Some((a.name.as_str(), name.clone())),
            _ => None,
        })
        .collect();
    let param_types = action_param_types(spec);
    let mut summaries: CallSummaries = spec
        .actions
        .iter()
        .map(|a| {
            let n = a.params.len();
            (a.name.clone(), CallSummary { param_reads: vec![HashSet::new(); n], param_writes: vec![HashSet::new(); n], ..Default::default() })
        })
        .collect();
    loop {
        let mut changed = false;
        for action in &spec.actions {
            let mut scanner = Scanner {
                summaries: &summaries,
                returned: &returned,
                param_types: &param_types,
                scope: action.params.iter().enumerate().map(|(i, p)| (p._name.clone(), Origin::Param(i))).collect(),
                out: summaries[&action.name].clone(),
            };
            for br in &action.branches {
                scanner.scan_block(&br.body);
            }
            let updated = scanner.out;
            if updated != summaries[&action.name] {
                summaries.insert(action.name.clone(), updated);
                changed = true;
            }
        }
        if !changed {
            return summaries;
        }
    }
}

/// The resource type of a parameter or return type, if it is a row.
pub fn row_type_of(ty: &ValueType) -> Option<String> {
    match ty {
        ValueType::Resource { name, .. } => Some(name.clone()),
        _ => None,
    }
}

struct Scanner<'s> {
    summaries: &'s CallSummaries,
    returned: &'s HashMap<&'s str, String>,
    param_types: &'s HashMap<String, Vec<Option<String>>>,
    /// Innermost binding last.
    scope: Vec<(String, Origin)>,
    out: CallSummary,
}

impl Scanner<'_> {
    fn origin(&self, name: &str) -> Origin {
        self.scope.iter().rev().find(|(n, _)| n == name).map_or(Origin::Found(None), |(_, o)| o.clone())
    }

    fn bind(&mut self, name: &str, origin: Origin) {
        self.scope.push((name.to_string(), origin));
    }

    fn read(&mut self, origin: Origin, field: &str) {
        match origin {
            Origin::Param(p) => self.out.param_reads[p].insert(field.to_string()),
            Origin::Found(ty) => self.out.found_reads.insert((ty, field.to_string())),
        };
    }

    fn write(&mut self, origin: Origin, field: &str) {
        match origin {
            Origin::Param(p) => self.out.param_writes[p].insert(field.to_string()),
            Origin::Found(ty) => self.out.found_writes.insert((ty, field.to_string())),
        };
    }

    /// Nested scopes (`if`, `for`) drop their bindings afterwards; `tx` is not a scope.
    fn scan_scoped(&mut self, body: &[Stmt]) {
        let depth = self.scope.len();
        self.scan_block(body);
        self.scope.truncate(depth);
    }

    fn scan_block(&mut self, stmts: &[Stmt]) {
        for st in stmts {
            self.scan_stmt(st);
        }
    }

    fn scan_stmt(&mut self, st: &Stmt) {
        match &st.kind {
            StmtKind::Call { callee, args, .. } => self.scan_call(callee, args),
            StmtKind::LetCall { var_name, callee, args, .. } => {
                self.scan_call(callee, args);
                let origin = Origin::Found(self.returned.get(callee.as_str()).cloned());
                self.bind(var_name, origin);
            }
            StmtKind::Spawn { args, .. } => args.iter().for_each(|a| self.scan_expr(a)),
            StmtKind::Assign { target_name, field_name, value } => {
                self.scan_expr(value);
                self.write(self.origin(target_name), field_name);
            }
            StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                fields.iter().for_each(|(_, v)| self.scan_expr(v));
                let ty = Some(res_name.clone());
                if matches!(st.kind, StmtKind::Upsert { .. }) {
                    // An upsert may update (or revive) an existing row of the type.
                    for field in fields.iter().map(|(f, _)| f.as_str()).chain(["state", DELETED]) {
                        self.write(Origin::Found(ty.clone()), field);
                    }
                }
                if let Some(v) = var_name {
                    self.bind(v, Origin::Found(ty));
                }
            }
            StmtKind::Delete { target_name, by_key: None } => self.write(self.origin(target_name), DELETED),
            StmtKind::Delete { target_name, by_key: Some(key) } => {
                self.scan_expr(key);
                self.write(Origin::Found(Some(target_name.clone())), DELETED);
            }
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                self.scan_filter(res_name, filter_cols, filter_values);
                if let Some(v) = var_name {
                    self.bind(v, Origin::Found(Some(res_name.clone())));
                }
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                self.scan_filter(res_name, filter_cols, filter_values);
                let depth = self.scope.len();
                self.bind(var_name, Origin::Found(Some(res_name.clone())));
                self.scan_block(body);
                self.scope.truncate(depth);
            }
            StmtKind::Return { value } => self.scan_expr(value),
            StmtKind::Assume { cond } => self.scan_expr(cond),
            StmtKind::If { cond, then_body, else_body } => {
                self.scan_expr(cond);
                self.scan_scoped(then_body);
                self.scan_scoped(else_body);
            }
            StmtKind::Tx { body, .. } => self.scan_block(body),
        }
    }

    /// A query filter reads its columns on rows of the type, and its compared values.
    fn scan_filter(&mut self, res_name: &str, cols: &[String], values: &[Option<Expr>]) {
        for col in cols {
            self.read(Origin::Found(Some(res_name.to_string())), col);
        }
        values.iter().flatten().for_each(|v| self.scan_expr(v));
    }

    fn scan_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Field { target, field, .. } => {
                let origin = match &target.kind {
                    ExprKind::Ident { name, .. } => self.origin(name),
                    // A computed row (`a.link.f`): which row it is is unknown.
                    _ => Origin::Found(None),
                };
                self.read(origin, field);
                self.scan_expr(target);
            }
            ExprKind::RelCall { arg0, arg1, .. } => {
                self.scan_expr(arg0);
                self.scan_expr(arg1);
            }
            ExprKind::InGroup { actor, .. } => self.scan_expr(actor),
            ExprKind::Unary { operand, .. } => self.scan_expr(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.scan_expr(lhs);
                self.scan_expr(rhs);
            }
            ExprKind::Quant { var_name, res_name, body, .. } => {
                let depth = self.scope.len();
                self.bind(var_name, Origin::Found(Some(res_name.clone())));
                self.scan_expr(body);
                self.scope.truncate(depth);
            }
            ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
        }
    }

    /// Maps the callee's summary onto this body: cells touched through a callee parameter
    /// land on the argument's row when it is a plain row name, otherwise on any row of the
    /// parameter's type.
    fn scan_call(&mut self, callee: &str, args: &[Expr]) {
        args.iter().for_each(|a| self.scan_expr(a));
        let Some(summary) = self.summaries.get(callee) else { return };
        let callee_param_types = &self.param_types[callee];
        for (p, (reads, writes)) in summary.param_reads.iter().zip(&summary.param_writes).enumerate() {
            let origin = match args.get(p).map(|a| &a.kind) {
                Some(ExprKind::Ident { name, .. }) => self.origin(name),
                _ => Origin::Found(callee_param_types[p].clone()),
            };
            reads.iter().for_each(|f| self.read(origin.clone(), f));
            writes.iter().for_each(|f| self.write(origin.clone(), f));
        }
        for (ty, f) in &summary.found_reads {
            self.read(Origin::Found(ty.clone()), f);
        }
        for (ty, f) in &summary.found_writes {
            self.write(Origin::Found(ty.clone()), f);
        }
    }
}

/// The cells a call may touch, in the caller's terms.
#[derive(Clone, Debug, Default)]
pub struct CallAccess {
    /// Cells it may write.
    pub writes: Vec<TypedCell>,
    /// Cells it may read or write.
    pub touches: Vec<TypedCell>,
}

impl CallAccess {
    /// What calling `callee` may touch. Cells reached through a parameter are on rows of the
    /// parameter's type (sema makes every argument a row of that type, and the caller compares
    /// cells by type because rows of one type may alias). An unknown callee touches everything.
    pub fn of(summaries: &CallSummaries, spec_params: &HashMap<String, Vec<Option<String>>>, callee: &str) -> Self {
        let (Some(summary), Some(param_types)) = (summaries.get(callee), spec_params.get(callee)) else {
            let everything = vec![(None, DELETED.to_string())];
            return CallAccess { writes: everything.clone(), touches: everything };
        };
        let mut access = CallAccess::default();
        for (p, (reads, writes)) in summary.param_reads.iter().zip(&summary.param_writes).enumerate() {
            let ty = param_types.get(p).cloned().flatten();
            access.writes.extend(writes.iter().map(|f| (ty.clone(), f.clone())));
            access.touches.extend(reads.iter().chain(writes).map(|f| (ty.clone(), f.clone())));
        }
        access.writes.extend(summary.found_writes.iter().cloned());
        access.touches.extend(summary.found_writes.iter().chain(&summary.found_reads).cloned());
        access
    }

    /// True if the call may touch a row of one of `row_types` (`None` = any type).
    pub fn touches_any_of(&self, row_types: &dyn Fn(Option<&String>) -> bool) -> bool {
        self.touches.iter().any(|(ty, _)| row_types(ty.as_ref()))
    }
}

/// Parameter row types of every action, by name (`None` for scalars).
pub fn action_param_types(spec: &Spec) -> HashMap<String, Vec<Option<String>>> {
    spec.actions.iter().map(|a| (a.name.clone(), a.params.iter().map(|p| row_type_of(&p.ty)).collect())).collect()
}
