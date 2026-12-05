//! Static (syntactic) analysis of the cells a body may change, used where symbolic execution
//! does not run the body itself: a `call`ed action (its summary) and the earlier iterations of a
//! `for` loop. Over-approximating is sound: a cell listed here is only havocked.

use std::collections::HashSet;

use super::super::summary::SpecSummary;
use crate::ast::*;

/// One cell of a row.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(in crate::verify) enum Cell {
    State,
    Field(usize),
    /// Whether the row exists.
    Alive,
}

impl Cell {
    pub fn of_field(field: Option<usize>) -> Self {
        field.map_or(Cell::State, Cell::Field)
    }
}

/// Which rows a name in the analysed body denotes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Origin {
    /// The row passed as the body's `i`-th parameter.
    Param(usize),
    /// Some row of the type the body found itself (query, loop, upsert, call result): it may be
    /// any row of the type, including rows the caller holds.
    AnyOf(usize),
}

/// The cells a body may write and the types it may add rows to.
#[derive(Clone, Default, Debug)]
pub(in crate::verify) struct BodyEffects {
    /// Cells written through the body's resource parameters.
    pub param_cells: Vec<(usize, Cell)>,
    /// Cells written on rows the body found itself, as `(type, cell)`.
    pub type_cells: Vec<(usize, Cell)>,
    /// Types the body creates rows of (new rows are valid, but rules over the type may change).
    pub created_types: Vec<usize>,
    /// Everything listed above, for constant-time duplicate checks (summaries of long call
    /// chains list hundreds of cells).
    listed: HashSet<(Origin, Cell)>,
}

impl BodyEffects {
    fn add(&mut self, origin: Origin, cell: Cell) {
        if !self.listed.insert((origin, cell)) {
            return;
        }
        match origin {
            Origin::Param(p) => self.param_cells.push((p, cell)),
            Origin::AnyOf(t) => self.type_cells.push((t, cell)),
        }
    }

    fn add_created(&mut self, ridx: usize) {
        if !self.created_types.contains(&ridx) {
            self.created_types.push(ridx);
        }
    }

    /// How many effects are listed. Summaries only grow during the fixpoint, so an unchanged
    /// count means an unchanged summary.
    fn size(&self) -> usize {
        self.listed.len() + self.created_types.len()
    }
}

/// Summaries of every action (indexed like `spec.actions`): what a `call` may change, with the
/// cells written through each parameter kept apart so a call only havocs the caller's argument
/// rows in those cells. Computed as a fixpoint, so (mutually) recursive calls are covered: an
/// action is scanned again only when the summary of an action it calls grew (a worklist; a
/// chain of n calls takes O(n) scans, not n rounds over every action).
///
/// Branches are scanned as they run (`flows`): header `calls X` / `spawns X` included.
pub(super) fn action_summaries(spec: &Spec, flows: &SpecSummary) -> Vec<BodyEffects> {
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); spec.actions.len()];
    for idx in 0..spec.actions.len() {
        let mut callees = Vec::new();
        for stmts in flows.branch_stmts(idx) {
            collect_callees(spec, stmts, &mut callees);
        }
        for callee in callees {
            if !callers[callee].contains(&idx) {
                callers[callee].push(idx);
            }
        }
    }
    let mut summaries = vec![BodyEffects::default(); spec.actions.len()];
    // Callees declared after their callers are common: scan from the end first.
    let mut worklist: Vec<usize> = (0..spec.actions.len()).collect();
    let mut queued = vec![true; spec.actions.len()];
    while let Some(idx) = worklist.pop() {
        queued[idx] = false;
        let effects = scan_action(spec, flows, &summaries, idx);
        if effects.size() != summaries[idx].size() {
            summaries[idx] = effects;
            for &caller in &callers[idx] {
                if !queued[caller] {
                    queued[caller] = true;
                    worklist.push(caller);
                }
            }
        }
    }
    summaries
}

/// One action's effects, given the current summaries of the actions it calls.
fn scan_action(spec: &Spec, flows: &SpecSummary, summaries: &[BodyEffects], idx: usize) -> BodyEffects {
    let action = &spec.actions[idx];
    let mut scope: Vec<(String, Origin)> = Vec::new();
    for (i, p) in action.params.iter().enumerate() {
        if resource_type(&p.ty).is_some() {
            scope.push((p.name.clone(), Origin::Param(i)));
        }
    }
    let mut effects = BodyEffects::default();
    let param_types = action.params.iter().map(|p| resource_type(&p.ty)).collect();
    let mut scanner = EffectScanner { spec, param_types, summaries, scope, out: &mut effects };
    for stmts in flows.branch_stmts(idx) {
        scanner.scan(stmts);
    }
    effects
}

/// The actions `stmts` call (by index), nested blocks included.
fn collect_callees(spec: &Spec, stmts: &[Stmt], out: &mut Vec<usize>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                if let Some(cidx) = spec.actions.iter().position(|a| a.name == *callee) {
                    out.push(cidx);
                }
            }
            StmtKind::If { then_body, else_body, .. } => {
                collect_callees(spec, then_body, out);
                collect_callees(spec, else_body, out);
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => collect_callees(spec, body, out),
            _ => {}
        }
    }
}

/// The effects of a loop body, with the rows bound outside it given by `outer`: every row is
/// reported by type, since earlier iterations may have written any row of that type.
pub(super) fn loop_body_effects(
    spec: &Spec,
    summaries: &[BodyEffects],
    outer: Vec<(String, usize)>,
    body: &[Stmt],
) -> BodyEffects {
    let scope = outer.into_iter().map(|(name, t)| (name, Origin::AnyOf(t))).collect();
    let mut effects = BodyEffects::default();
    EffectScanner { spec, param_types: Vec::new(), summaries, scope, out: &mut effects }.scan(body);
    effects
}

/// Like `loop_body_effects`, keeping writes through `loop_var` itself in `param_cells` (`Param(0)`)
/// so `type_cells` and `created_types` list only writes to *other* rows and created rows.
pub(super) fn loop_body_effects_separating_var(
    spec: &Spec,
    summaries: &[BodyEffects],
    outer: Vec<(String, usize)>,
    loop_var: (&str, usize),
    body: &[Stmt],
) -> BodyEffects {
    let mut scope: Vec<(String, Origin)> = outer.into_iter().map(|(name, t)| (name, Origin::AnyOf(t))).collect();
    scope.push((loop_var.0.to_string(), Origin::Param(0)));
    let mut effects = BodyEffects::default();
    EffectScanner { spec, param_types: vec![Some(loop_var.1)], summaries, scope, out: &mut effects }.scan(body);
    effects
}

struct EffectScanner<'s> {
    spec: &'s Spec,
    /// Resource type of each parameter of the scanned action (`None` for scalars).
    param_types: Vec<Option<usize>>,
    summaries: &'s [BodyEffects],
    scope: Vec<(String, Origin)>,
    out: &'s mut BodyEffects,
}

impl EffectScanner<'_> {
    fn origin(&self, name: &str) -> Option<Origin> {
        self.scope.iter().rev().find(|(n, _)| n == name).map(|(_, o)| *o)
    }

    fn resource_idx(&self, name: &str) -> Option<usize> {
        self.spec.resources.iter().position(|r| r.name == name)
    }

    fn field_cell(&self, origin: Origin, field_name: &str) -> Option<Cell> {
        let ridx = match origin {
            Origin::AnyOf(t) => t,
            Origin::Param(p) => (*self.param_types.get(p)?)?,
        };
        field_cell_of(self.spec, ridx, field_name)
    }

    fn bind(&mut self, name: &str, origin: Origin) {
        self.scope.push((name.to_string(), origin));
    }

    fn scan(&mut self, stmts: &[Stmt]) {
        for st in stmts {
            match &st.kind {
                StmtKind::Assign { target_name, field_name, .. } => {
                    if let Some(origin) = self.origin(target_name) {
                        if let Some(cell) = self.field_cell(origin, field_name) {
                            self.out.add(origin, cell);
                        }
                    }
                }
                StmtKind::Delete { target_name, by_key: None } => {
                    if let Some(origin) = self.origin(target_name) {
                        self.out.add(origin, Cell::Alive);
                    }
                }
                StmtKind::Delete { target_name, by_key: Some(_) } => {
                    if let Some(t) = self.resource_idx(target_name) {
                        self.out.add(Origin::AnyOf(t), Cell::Alive);
                    }
                }
                StmtKind::Create { var_name, res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.out.add_created(t);
                        if let Some(v) = var_name {
                            self.bind(v, Origin::AnyOf(t));
                        }
                    }
                }
                StmtKind::Upsert { var_name, res_name, fields } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        let origin = Origin::AnyOf(t);
                        self.out.add_created(t);
                        self.out.add(origin, Cell::State);
                        self.out.add(origin, Cell::Alive);
                        for (fname, _) in fields {
                            if let Some(cell) = field_cell_of(self.spec, t, fname) {
                                self.out.add(origin, cell);
                            }
                        }
                        if let Some(v) = var_name {
                            self.bind(v, origin);
                        }
                    }
                }
                StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.bind(v, Origin::AnyOf(t));
                    }
                }
                StmtKind::Call { callee, args, .. } => self.scan_call(callee, args),
                StmtKind::LetCall { var_name, callee, args, .. } => {
                    self.scan_call(callee, args);
                    let action = self.spec.actions.iter().find(|a| a.name == *callee);
                    if let Some(ValueType::Resource { res_idx: Some(t), .. }) = action.and_then(|a| a.return_type.as_ref()) {
                        self.bind(var_name, Origin::AnyOf(*t));
                    }
                }
                StmtKind::ForQuery { var_name, res_name, body, .. } => {
                    if let Some(t) = self.resource_idx(res_name) {
                        self.bind(var_name, Origin::AnyOf(t));
                    }
                    self.scan(body);
                }
                StmtKind::If { then_body, else_body, .. } => {
                    self.scan(then_body);
                    self.scan(else_body);
                }
                StmtKind::Tx { body, .. } => self.scan(body),
                StmtKind::Query { var_name: None, .. }
                | StmtKind::Spawn { .. }
                | StmtKind::Return { .. }
                | StmtKind::ReturnQuery { .. }
                | StmtKind::FnCall { .. }
                | StmtKind::Assume { .. } => {}
            }
        }
    }

    /// Maps the callee's summary onto this body: cells written through a callee parameter land
    /// on the argument's row, or on any row of the parameter's type when the argument is not a
    /// plain row name (or missing, for the bare `call X`).
    fn scan_call(&mut self, callee: &str, args: &[Expr]) {
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == callee) else { return };
        let summaries = self.summaries;
        let summary = &summaries[cidx];
        let callee_params = &self.spec.actions[cidx].params;
        for &(p, cell) in &summary.param_cells {
            let arg_origin = args.get(p).and_then(|arg| match &arg.kind {
                ExprKind::Ident { name, .. } => self.origin(name),
                _ => None,
            });
            let origin = match (arg_origin, resource_type(&callee_params[p].ty)) {
                (Some(origin), _) => origin,
                (None, Some(t)) => Origin::AnyOf(t),
                (None, None) => continue,
            };
            self.out.add(origin, cell);
        }
        for &(t, cell) in &summary.type_cells {
            self.out.add(Origin::AnyOf(t), cell);
        }
        for &t in &summary.created_types {
            self.out.add_created(t);
        }
    }
}

/// The cell `field_name` names on a row of type `ridx` (`state` is the state cell).
pub(super) fn field_cell_of(spec: &Spec, ridx: usize, field_name: &str) -> Option<Cell> {
    if field_name == "state" {
        return Some(Cell::State);
    }
    spec.resources[ridx].fields.iter().position(|f| f.name == field_name).map(Cell::Field)
}

pub(super) fn resource_type(ty: &ValueType) -> Option<usize> {
    match ty {
        ValueType::Resource { res_idx: Some(t), .. } => Some(*t),
        _ => None,
    }
}
