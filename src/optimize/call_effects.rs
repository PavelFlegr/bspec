//! What a `call` may read and write, transitively, for the flow rewrites.
//!
//! The rewrites move statements across calls (hoisting) and copy conditions past them
//! (re-check under lock), so they must know which row cells a callee touches. This is the
//! read/write counterpart of `verify::symexec::effects` (which only tracks writes, by cell
//! index, after sema): it works on names and layer visibility, so it also runs accurately on
//! multi-layer specs that were only parsed (`web/optimization.rs`).
//!
//! A cell is `(row type, field)`; the type is `None` when unknown (a computed row such as
//! `a.link`), which callers must treat as "may be any row". `state` is a field, and
//! [`DELETED`] stands for "the row may be deleted".

use std::collections::HashSet;

use crate::ast::*;
use crate::layers::MemberReferences;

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

/// Which row a name in the scanned body denotes.
#[derive(Clone, Debug)]
enum Origin {
    Param(usize),
    /// A row the body found itself, of this type (`None` if unknown).
    Found(Option<String>),
}

/// Layer- and qualifier-aware action/event lookup that works on both resolved single-view
/// specs and unresolved multi-layer specs.
pub struct ActionResolver {
    refs: MemberReferences,
    layer_count: usize,
    pub action_canon_names: Vec<String>,
    pub action_layers: Vec<usize>,
    pub action_owners: Vec<Option<String>>,
    pub returned_resource: Vec<Option<String>>,
    pub param_types: Vec<Vec<Option<String>>>,
}

impl ActionResolver {
    pub fn of(spec: &Spec) -> Self {
        let layers = linked_layers(spec);
        let layer_count = layers.len();
        let action_canon_names: Vec<String> = spec
            .actions
            .iter()
            .map(|a| canonical_member_name(&a.name, a.system_idx, &spec.systems))
            .collect();
        let event_canon_names: Vec<String> = spec
            .events
            .iter()
            .map(|e| canonical_member_name(&e.name, e.system_idx, &spec.systems))
            .collect();
        let clamp_layer = |l: usize| if l < layer_count { l } else { 0 };
        let refs = MemberReferences::new(
            &layers,
            spec.actions
                .iter()
                .zip(&action_canon_names)
                .map(|(a, name)| (clamp_layer(a.layer_idx), name.as_str())),
            spec.events
                .iter()
                .zip(&event_canon_names)
                .map(|(e, name)| (clamp_layer(e.layer_idx), name.as_str())),
        );
        let action_layers = spec.actions.iter().map(|a| clamp_layer(a.layer_idx)).collect();
        let action_owners = spec
            .actions
            .iter()
            .map(|a| owner_system_name(&a.name, a.system_idx, &spec.systems))
            .collect();
        let returned_resource = spec
            .actions
            .iter()
            .map(|a| a.return_type.as_ref().and_then(row_type_of))
            .collect();
        let param_types = spec
            .actions
            .iter()
            .map(|a| a.params.iter().map(|p| row_type_of(&p.ty)).collect())
            .collect();
        Self {
            refs,
            layer_count,
            action_canon_names,
            action_layers,
            action_owners,
            returned_resource,
            param_types,
        }
    }

    pub fn clamp_layer(&self, l: usize) -> usize {
        if l < self.layer_count { l } else { 0 }
    }

    pub fn sees(&self, viewer: usize, declared_in: usize) -> bool {
        self.refs.sees(self.clamp_layer(viewer), self.clamp_layer(declared_in))
    }

    /// Resolves `name` written in `viewer_layer` (inside `referrer_sys`) to its index in
    /// `spec.actions`.
    pub fn resolve_action(&self, viewer_layer: usize, referrer_sys: Option<&str>, name: &str) -> Option<usize> {
        let vl = self.clamp_layer(viewer_layer);
        let canon = self.refs.action(vl, referrer_sys, name)?;
        (0..self.action_canon_names.len())
            .find(|&i| self.action_canon_names[i] == canon && self.refs.sees(vl, self.action_layers[i]))
    }

    pub fn resolve_action_canon(&self, viewer_layer: usize, referrer_sys: Option<&str>, name: &str) -> String {
        self.refs
            .action(self.clamp_layer(viewer_layer), referrer_sys, name)
            .unwrap_or_else(|| name.to_string())
    }

    pub fn resolve_event_canon(&self, viewer_layer: usize, referrer_sys: Option<&str>, name: &str) -> String {
        self.refs
            .event(self.clamp_layer(viewer_layer), referrer_sys, name)
            .unwrap_or_else(|| name.to_string())
    }
}

/// Owner system name of an action or event: a qualified `Sys.Name` always belongs to `Sys`,
/// regardless of any preceding `system` line (`system_idx`).
pub fn owner_system_name(decl_name: &str, system_idx: Option<usize>, systems: &[SystemDecl]) -> Option<String> {
    if let Some((sys, _)) = decl_name.split_once('.') {
        Some(sys.to_string())
    } else {
        system_idx.and_then(|i| systems.get(i)).map(|s| s.name.clone())
    }
}

/// Canonical `Sys.Name` (or unowned `Name`) of an action or event declaration.
pub fn canonical_member_name(decl_name: &str, system_idx: Option<usize>, systems: &[SystemDecl]) -> String {
    if decl_name.contains('.') {
        decl_name.to_string()
    } else if let Some(sys) = system_idx.and_then(|i| systems.get(i)) {
        format!("{}.{}", sys.name, decl_name)
    } else {
        decl_name.to_string()
    }
}

/// Builds a cycle-free copy of `spec.layers` with `parent_idx` populated from `parent_name`
/// so `MemberReferences` works even before `layers::resolve_layers` has run.
fn linked_layers(spec: &Spec) -> Vec<LayerDecl> {
    if spec.layers.is_empty() {
        return vec![LayerDecl {
            name: "default".to_string(),
            parent_name: None,
            parent_idx: None,
            loc: SrcLoc { line: 1, col: 1, file: 0 },
            is_implicit: true,
        }];
    }
    let mut layers = spec.layers.clone();
    for i in 0..layers.len() {
        if layers[i].parent_idx.is_none() {
            if let Some(ref pname) = layers[i].parent_name {
                layers[i].parent_idx = layers.iter().position(|l| &l.name == pname);
            }
        }
    }
    // Break any cycle so DFS entry/exit numbering in `MemberReferences` terminates cleanly.
    let n = layers.len();
    for i in 0..n {
        let mut visited = vec![false; n];
        visited[i] = true;
        let mut cur = i;
        while let Some(p) = layers[cur].parent_idx {
            if p >= n || visited[p] {
                layers[cur].parent_idx = None;
                break;
            }
            visited[p] = true;
            cur = p;
        }
    }
    layers
}

/// Summaries of every action in `spec.actions`, computed as a fixpoint so (mutually) recursive
/// calls converge. Includes action-level header `calls` (bare 0-arg calls on any rows of the
/// callee's parameter types when not made in a branch body) and any `refine action` blocks
/// targeting the action in unresolved multi-layer specs.
pub fn call_summaries(spec: &Spec, resolver: &ActionResolver) -> Vec<CallSummary> {
    let mut summaries: Vec<CallSummary> = spec
        .actions
        .iter()
        .map(|a| {
            let n = a.params.len();
            CallSummary {
                param_reads: vec![HashSet::new(); n],
                param_writes: vec![HashSet::new(); n],
                ..Default::default()
            }
        })
        .collect();

    let refinements_for: Vec<Vec<usize>> = (0..spec.actions.len())
        .map(|aidx| {
            spec.refine_actions
                .iter()
                .enumerate()
                .filter_map(|(ra_idx, ra)| {
                    (resolver.resolve_action(ra.layer_idx, None, &ra.name) == Some(aidx)).then_some(ra_idx)
                })
                .collect()
        })
        .collect();

    loop {
        let mut changed = false;
        for (aidx, action) in spec.actions.iter().enumerate() {
            let owner_sys = resolver.action_owners[aidx].as_deref();
            let base_scope: Vec<(String, Origin)> = action
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.clone(), Origin::Param(i)))
                .collect();
            let mut out = summaries[aidx].clone();

            // 1. Scan all branches of the action declaration, tracking callees made in bodies.
            let mut body_callees: Vec<String> = Vec::new();
            for br in &action.branches {
                collect_body_canon_callees(&br.body, br.layer_idx, owner_sys, resolver, &mut body_callees);
                let mut scanner = Scanner {
                    resolver,
                    summaries: &summaries,
                    layer_idx: br.layer_idx,
                    owner_sys,
                    scope: base_scope.clone(),
                    out,
                };
                scanner.scan_block(&br.body);
                out = scanner.out;
            }

            // 2. Action-level header `calls` not made by any branch body run as bare `call X`
            //    (touching any rows of the callee's parameter types).
            for c in &action.calls {
                let canon = resolver.resolve_action_canon(action.layer_idx, owner_sys, c);
                if !body_callees.contains(&canon) {
                    let mut scanner = Scanner {
                        resolver,
                        summaries: &summaries,
                        layer_idx: action.layer_idx,
                        owner_sys,
                        scope: base_scope.clone(),
                        out,
                    };
                    scanner.scan_call(c, &[]);
                    out = scanner.out;
                }
            }

            // 3. In unresolved multi-layer specs, fold in any `refine action` targeting `aidx`.
            for &ra_idx in &refinements_for[aidx] {
                let ra = &spec.refine_actions[ra_idx];
                let mut ra_body_callees = body_callees.clone();
                for br in &ra.branches {
                    collect_body_canon_callees(&br.body, br.layer_idx, owner_sys, resolver, &mut ra_body_callees);
                    let mut scanner = Scanner {
                        resolver,
                        summaries: &summaries,
                        layer_idx: br.layer_idx,
                        owner_sys,
                        scope: base_scope.clone(),
                        out,
                    };
                    scanner.scan_block(&br.body);
                    out = scanner.out;
                }
                for c in &ra.calls {
                    let canon = resolver.resolve_action_canon(ra.layer_idx, owner_sys, c);
                    if !ra_body_callees.contains(&canon) {
                        let mut scanner = Scanner {
                            resolver,
                            summaries: &summaries,
                            layer_idx: ra.layer_idx,
                            owner_sys,
                            scope: base_scope.clone(),
                            out,
                        };
                        scanner.scan_call(c, &[]);
                        out = scanner.out;
                    }
                }
            }

            if out != summaries[aidx] {
                summaries[aidx] = out;
                changed = true;
            }
        }
        if !changed {
            return summaries;
        }
    }
}

fn collect_body_canon_callees(
    stmts: &[Stmt],
    layer_idx: usize,
    owner_sys: Option<&str>,
    resolver: &ActionResolver,
    out: &mut Vec<String>,
) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => {
                let canon = resolver.resolve_action_canon(layer_idx, owner_sys, callee);
                if !out.contains(&canon) {
                    out.push(canon);
                }
            }
            StmtKind::If { then_body, else_body, .. } => {
                collect_body_canon_callees(then_body, layer_idx, owner_sys, resolver, out);
                collect_body_canon_callees(else_body, layer_idx, owner_sys, resolver, out);
            }
            StmtKind::ForQuery { body, .. } | StmtKind::Tx { body, .. } => {
                collect_body_canon_callees(body, layer_idx, owner_sys, resolver, out);
            }
            _ => {}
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
    resolver: &'s ActionResolver,
    summaries: &'s [CallSummary],
    layer_idx: usize,
    owner_sys: Option<&'s str>,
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
                let ret_res = self
                    .resolver
                    .resolve_action(self.layer_idx, self.owner_sys, callee)
                    .and_then(|idx| self.resolver.returned_resource[idx].clone());
                self.bind(var_name, Origin::Found(ret_res));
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
            StmtKind::FnCall { args, .. } => args.iter().for_each(|a| self.scan_expr(a)),
            StmtKind::ReturnQuery { res_name, filter_cols, filter_values } => {
                self.scan_filter(res_name, filter_cols, filter_values);
            }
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
    /// parameter's type. An unknown callee conservatively touches everything.
    fn scan_call(&mut self, callee: &str, args: &[Expr]) {
        args.iter().for_each(|a| self.scan_expr(a));
        let Some(callee_idx) = self.resolver.resolve_action(self.layer_idx, self.owner_sys, callee) else {
            self.write(Origin::Found(None), DELETED);
            return;
        };
        let summary = &self.summaries[callee_idx];
        let callee_param_types = &self.resolver.param_types[callee_idx];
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
    /// What calling `callee_idx` may touch. Cells reached through a parameter are on rows of
    /// the parameter's type (sema makes every argument a row of that type, and the caller
    /// compares cells by type because rows of one type may alias). `None` (unknown callee)
    /// touches everything.
    pub fn of(summaries: &[CallSummary], resolver: &ActionResolver, callee_idx: Option<usize>) -> Self {
        let Some(idx) = callee_idx else {
            let everything = vec![(None, DELETED.to_string())];
            return CallAccess { writes: everything.clone(), touches: everything };
        };
        let summary = &summaries[idx];
        let param_types = &resolver.param_types[idx];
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
