//! Output of `bspec-rs check`: one report per verified layer view, as text or JSON.
//!
//! A multi-leaf spec is verified once per leaf view, and every view contains the shared
//! ancestor layers, so a finding an ancestor causes is found by every view. Each distinct
//! finding (same kind, source location, subject and message, caused by the same source
//! declarations: see `finding_context`) is printed and counted once, in the first view that
//! finds it.

use crate::ast::{
    ActionDecl, BinaryOp, Branch, DelegateItem, EventDecl, Expr, ExprKind, ParamDecl,
    RefineActionDecl, Spec, SrcLoc, Stmt, StmtKind, UnaryOp, ValueType,
};
use crate::verify::{json_escape_str, permission_dead_under, rules_satisfiable_at_scope, VerifyFinding};
use std::collections::{HashMap, HashSet};
use std::cell::Cell;
use std::fmt::Write as _;
use std::io::Write as _;

/// The verification result of one layer view.
pub struct ViewResult<'a> {
    /// The `--layer` (or leaf layer) this view was resolved for; `None` for the single view
    /// of a spec with at most one leaf.
    pub layer: Option<&'a str>,
    /// The entry file with the view annotation, e.g. `spec.bspec [layer=ops]`.
    pub display_name: &'a str,
    pub spec: &'a Spec,
    pub findings: Vec<VerifyFinding>,
}

/// A view's findings split into those first reported by this view and the number already
/// reported by an earlier view.
struct DedupedView<'v, 'a> {
    view: &'v ViewResult<'a>,
    new_findings: Vec<&'v VerifyFinding>,
    already_reported: usize,
}

/// Path of the file a location belongs to (the entry file or an imported one).
fn source_path<'s>(spec: &'s Spec, loc: SrcLoc) -> &'s str {
    spec.source_files.get(loc.file).map_or("", String::as_str)
}

/// Where a declaration is: (file path, line, column).
type DeclId<'s> = (&'s str, usize, usize);

/// What makes two views' findings the same finding: the same text at the same place, about
/// the same source declarations. A view composes its declarations from several layers, so the
/// same message about `F` in two leaf views may be caused by two different `refine action F`
/// blocks (fixed by two different edits); `context` tells those apart.
#[derive(PartialEq, Eq, Hash)]
struct FindingKey<'s> {
    kind: &'s str,
    file: &'s str,
    line: usize,
    col: usize,
    subject: &'s str,
    branch: Option<&'s str>,
    message: &'s str,
    /// Sorted and without repeats, so equal sets compare equal whatever order they were found in.
    context: Vec<DeclId<'s>>,
}

fn decl_id<'s>(spec: &'s Spec, loc: SrcLoc) -> DeclId<'s> {
    (source_path(spec, loc), loc.line, loc.col)
}

/// Names quoted as `rule '<name>'` in a finding message.
fn rule_names_in_message(message: &str) -> impl Iterator<Item = &str> {
    message.split("rule '").skip(1).filter_map(|rest| rest.split('\'').next())
}

/// Name lookups into one view's declarations, built once per view so that computing the
/// context of each of many findings costs hash lookups, not scans of the whole spec.
struct ViewIndex<'s> {
    spec: &'s Spec,
    actions: HashMap<&'s str, usize>,
    events: HashMap<&'s str, usize>,
    resources: HashMap<&'s str, usize>,
    liveness: HashMap<&'s str, usize>,
    rules: HashMap<&'s str, Vec<usize>>,
    relations: HashMap<&'s str, Vec<SrcLoc>>,
    groups: HashMap<&'s str, Vec<SrcLoc>>,
    permissions_by_action: HashMap<&'s str, Vec<usize>>,
    /// Per action index, the resources its branches touch rows of (see `FlowRows::touched`).
    action_resources: Vec<Vec<usize>>,
    /// Per event index, the resources its handlers touch rows of.
    event_resources: Vec<Vec<usize>>,
    /// Per (resource, field) cell, the flows (actions and events, with their refinements) that
    /// may write it. `(R, "state")` lists the flows that may change the state of `R` rows:
    /// they decide which states are reachable for liveness and which checks can go stale.
    cell_writers: HashMap<(usize, &'s str), Vec<SrcLoc>>,
    /// Per resource, the resources touched by the flows that may change its rows' state: their
    /// guards decide which state transitions are possible (liveness).
    state_writer_resources: HashMap<usize, Vec<usize>>,
    /// Per rule index, the resources its body reads rows of.
    rule_resources: Vec<Vec<usize>>,
}

impl<'s> ViewIndex<'s> {
    fn new(spec: &'s Spec) -> Self {
        // The first declaration of a name wins, like the verifier's own lookups.
        fn first_by_name<'s, T>(items: &'s [T], name: impl Fn(&'s T) -> &'s str) -> HashMap<&'s str, usize> {
            let mut map = HashMap::new();
            for (i, item) in items.iter().enumerate() {
                map.entry(name(item)).or_insert(i);
            }
            map
        }
        fn all_by_name<'s, T, V>(items: &'s [T], key: impl Fn(&'s T) -> &'s str, value: impl Fn(usize, &'s T) -> V) -> HashMap<&'s str, Vec<V>> {
            let mut map: HashMap<&str, Vec<V>> = HashMap::new();
            for (i, item) in items.iter().enumerate() {
                map.entry(key(item)).or_default().push(value(i, item));
            }
            map
        }
        let actions = first_by_name(&spec.actions, |a| a.name.as_str());
        let mut cell_writers: HashMap<(usize, &'s str), Vec<SrcLoc>> = HashMap::new();
        let mut state_writer_resources: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut note_state_writes = |rows: &FlowRows| {
            for &(r, field) in &rows.written_cells {
                if field == "state" {
                    state_writer_resources.entry(r).or_default().extend(&rows.touched);
                }
            }
        };
        let mut action_resources = Vec::with_capacity(spec.actions.len());
        for act in &spec.actions {
            let bodies: Vec<&[Stmt]> = act.branches.iter().map(|b| b.body.as_slice()).collect();
            let rows = FlowRows::of(spec, &actions, &act.params, &bodies);
            note_state_writes(&rows);
            for cell in rows.written_cells {
                let entry = cell_writers.entry(cell).or_default();
                entry.push(act.loc);
                entry.extend(&act.refined_at);
            }
            action_resources.push(rows.touched);
        }
        let mut event_resources = Vec::with_capacity(spec.events.len());
        for ev in &spec.events {
            let bodies: Vec<&[Stmt]> = ev.handlers.iter().map(|h| h.body.as_slice()).collect();
            let mut rows = FlowRows::of(spec, &actions, &ev.params, &bodies);
            // A handler is dispatched on (and moves) its event's primary row, the first resource parameter.
            if let Some(r) = ev.params.iter().find_map(|p| match p.ty {
                ValueType::Resource { res_idx: Some(r), .. } => Some(r),
                _ => None,
            }) {
                rows.written_cells.push((r, "state"));
            }
            rows.written_cells.sort_unstable();
            rows.written_cells.dedup();
            note_state_writes(&rows);
            for cell in rows.written_cells {
                cell_writers.entry(cell).or_default().push(ev.loc);
            }
            event_resources.push(rows.touched);
        }
        ViewIndex {
            spec,
            actions,
            events: first_by_name(&spec.events, |e| &e.name),
            resources: first_by_name(&spec.resources, |r| &r.name),
            liveness: first_by_name(&spec.liveness, |l| &l.name),
            rules: all_by_name(&spec.rules, |r| &r.name, |i, _| i),
            relations: all_by_name(&spec.relations, |r| &r.name, |_, r| r.loc),
            groups: all_by_name(&spec.groups, |g| &g.name, |_, g| g.loc),
            permissions_by_action: all_by_name(&spec.permissions, |p| &p.action_name, |i, _| i),
            action_resources,
            event_resources,
            cell_writers,
            state_writer_resources,
            rule_resources: spec
                .rules
                .iter()
                .map(|rule| {
                    let mut read = Vec::new();
                    resources_read_by(&rule.body, &mut read);
                    read
                })
                .collect(),
        }
    }

    fn decl_id(&self, loc: SrcLoc) -> DeclId<'s> {
        decl_id(self.spec, loc)
    }

    /// Where the flows that may write `field` of `res_idx` rows are declared and refined.
    fn writers_of<'f>(&'f self, res_idx: usize, field: &'f str) -> &'f [SrcLoc] {
        self.cell_writers.get(&(res_idx, field)).map_or(&[], Vec::as_slice)
    }
}

/// What one flow (an action's branches or an event's handlers) does with rows. Rows are told
/// apart by binding name, which is unique within a flow.
struct FlowRows<'s> {
    /// The resources the flow binds, selects, creates, upserts or deletes rows of. A leaf's
    /// `refine resource` of one of them (a new `pii` mark, a new `ref` field) can change the
    /// flow's findings in that leaf only.
    touched: Vec<usize>,
    /// The (resource, field) cells the flow assigns or sets in a `create` / `upsert`.
    written_cells: Vec<(usize, &'s str)>,
}

impl<'s> FlowRows<'s> {
    fn of(spec: &'s Spec, actions: &HashMap<&str, usize>, params: &'s [ParamDecl], bodies: &[&'s [Stmt]]) -> Self {
        let resource_named = |name: &str| spec.resources.iter().position(|r| r.name == name);
        let mut row_types: HashMap<&'s str, usize> = HashMap::new();
        for p in params {
            if let ValueType::Resource { res_idx: Some(r), .. } = p.ty {
                row_types.insert(&p.name, r);
            }
        }
        let mut touched: Vec<usize> = Vec::new();
        let mut written_cells: Vec<(usize, &'s str)> = Vec::new();
        for body in bodies {
            for_each_stmt(body, &mut |stmt| match &stmt.kind {
                StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                    if let Some(r) = resource_named(res_name) {
                        if let Some(v) = var_name {
                            row_types.insert(v, r);
                        }
                        touched.push(r);
                        written_cells.extend(fields.iter().map(|(f, _)| (r, f.as_str())));
                    }
                }
                StmtKind::Query { var_name, res_name, .. } => {
                    if let Some(r) = resource_named(res_name) {
                        if let Some(v) = var_name {
                            row_types.insert(v, r);
                        }
                        touched.push(r);
                    }
                }
                StmtKind::ForQuery { var_name, res_name, .. } => {
                    if let Some(r) = resource_named(res_name) {
                        row_types.insert(var_name, r);
                        touched.push(r);
                    }
                }
                // `delete R by(key)` names the resource; `delete x` a bound row.
                StmtKind::Delete { target_name, by_key: Some(_) } => touched.extend(resource_named(target_name)),
                StmtKind::LetCall { var_name, callee, .. } => {
                    let returned = actions.get(callee.as_str()).and_then(|&a| match spec.actions[a].return_type {
                        Some(ValueType::Resource { res_idx, .. }) => res_idx,
                        _ => None,
                    });
                    if let Some(r) = returned {
                        row_types.insert(var_name, r);
                    }
                }
                _ => {}
            });
        }
        // Every binding is known now, also those made after a write in walk order.
        for body in bodies {
            for_each_stmt(body, &mut |stmt| {
                if let StmtKind::Assign { target_name, field_name, .. } = &stmt.kind {
                    if let Some(&r) = row_types.get(target_name.as_str()) {
                        written_cells.push((r, field_name));
                    }
                }
            });
        }
        touched.extend(row_types.values());
        touched.sort_unstable();
        touched.dedup();
        written_cells.sort_unstable();
        written_cells.dedup();
        FlowRows { touched, written_cells }
    }
}

/// Calls `f` on every statement of `body`, including those nested in `if`, `tx` and `for`.
fn for_each_stmt<'b>(body: &'b [Stmt], f: &mut dyn FnMut(&'b Stmt)) {
    for stmt in body {
        f(stmt);
        match &stmt.kind {
            StmtKind::If { then_body, else_body, .. } => {
                for_each_stmt(then_body, f);
                for_each_stmt(else_body, f);
            }
            StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => for_each_stmt(body, f),
            StmtKind::Call { handlers, .. } | StmtKind::LetCall { handlers, .. } => {
                for h in handlers {
                    for_each_stmt(&h.body, f);
                }
            }
            _ => {}
        }
    }
}

/// The resources an expression reads rows of: quantifier ranges and the rows fields are read
/// from (also through `ref` fields).
fn resources_read_by(expr: &Expr, out: &mut Vec<usize>) {
    match &expr.kind {
        ExprKind::Quant { res_idx, body, .. } => {
            out.extend(*res_idx);
            resources_read_by(body, out);
        }
        ExprKind::Field { target, .. } => {
            if let ValueType::Resource { res_idx: Some(r), .. } = target.ty {
                out.push(r);
            }
            resources_read_by(target, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            resources_read_by(arg0, out);
            resources_read_by(arg1, out);
        }
        ExprKind::InGroup { actor, .. } => resources_read_by(actor, out),
        ExprKind::Unary { operand, .. } => resources_read_by(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            resources_read_by(lhs, out);
            resources_read_by(rhs, out);
        }
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

/// The relations and groups an expression (a rule or permission body) refers to.
fn relations_and_groups_in<'e>(expr: &'e Expr, out: &mut Vec<&'e str>) {
    match &expr.kind {
        ExprKind::RelCall { name, arg0, arg1, .. } => {
            out.push(name);
            relations_and_groups_in(arg0, out);
            relations_and_groups_in(arg1, out);
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            out.push(group_name);
            relations_and_groups_in(actor, out);
        }
        ExprKind::Field { target, .. } => relations_and_groups_in(target, out),
        ExprKind::Unary { operand, .. } => relations_and_groups_in(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            relations_and_groups_in(lhs, out);
            relations_and_groups_in(rhs, out);
        }
        ExprKind::Quant { body, .. } => relations_and_groups_in(body, out),
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::Ident { .. } => {}
    }
}

/// Declarations besides relations and groups that decide what a rule or permission body means
/// in a view: the `system` lines (with lower layers' lines adding the system to groups) of
/// the systems it names, for a group test `x in G` the lines of the systems inside `G` in
/// this view (`x in G` holds for such a system) with the groups that put them there, and
/// the declaration and refinements (`map`s) of the resources whose state literals it uses.
fn body_meaning_decls(spec: &Spec, expr: &Expr, out: &mut Vec<SrcLoc>) {
    fn system_lines(sys: &crate::ast::SystemDecl, out: &mut Vec<SrcLoc>) {
        out.push(sys.loc);
        out.extend(&sys.redeclared_at);
    }
    /// Lines of the systems inside group `tested` (directly or through parent groups) and
    /// the groups linking them to it. Other systems cannot satisfy `x in tested`, so a leaf
    /// adding an unrelated system must not make a base finding look leaf-specific.
    fn members_of_group(spec: &Spec, tested: usize, out: &mut Vec<SrcLoc>) {
        let inside = |g: usize, parent: usize| spec.group_closure.get(g).and_then(|row| row.get(parent)).copied().unwrap_or(false);
        for sys in &spec.systems {
            let mut reaches_tested = false;
            for &direct in &sys.group_idxs {
                for (between, decl) in spec.groups.iter().enumerate() {
                    if inside(direct, between) && inside(between, tested) {
                        reaches_tested = true;
                        out.push(decl.loc);
                    }
                }
            }
            if reaches_tested {
                system_lines(sys, out);
            }
        }
    }
    match &expr.kind {
        ExprKind::Ident { system_idx, state_res_idx, .. } => {
            if let Some(sys) = system_idx.and_then(|i| spec.systems.get(i)) {
                system_lines(sys, out);
            }
            if let Some(r) = state_res_idx.and_then(|r| spec.resources.get(r)) {
                out.push(r.loc);
                out.extend(&r.refined_at);
            }
        }
        ExprKind::InGroup { actor, group_idx, .. } => {
            match group_idx {
                Some(g) => members_of_group(spec, *g, out),
                // Unresolved group: stay conservative and depend on every system.
                None => spec.systems.iter().for_each(|sys| system_lines(sys, out)),
            }
            body_meaning_decls(spec, actor, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            body_meaning_decls(spec, arg0, out);
            body_meaning_decls(spec, arg1, out);
        }
        ExprKind::Field { target, .. } => body_meaning_decls(spec, target, out),
        ExprKind::Unary { operand, .. } => body_meaning_decls(spec, operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            body_meaning_decls(spec, lhs, out);
            body_meaning_decls(spec, rhs, out);
        }
        ExprKind::Quant { body, .. } => body_meaning_decls(spec, body, out),
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) => {}
    }
}

/// `body_meaning_decls` of every body, as declaration ids, sorted and without repeats.
fn meaning_decl_ids<'s>(spec: &'s Spec, bodies: impl Iterator<Item = &'s Expr>) -> Vec<DeclId<'s>> {
    let mut locs = Vec::new();
    bodies.for_each(|body| body_meaning_decls(spec, body, &mut locs));
    let mut ids: Vec<DeclId<'s>> = locs.into_iter().map(|loc| decl_id(spec, loc)).collect();
    ids.sort_unstable();
    ids.dedup();
    ids
}

/// The context of one finding, collected as declaration locations.
struct ContextBuilder<'i, 's> {
    index: &'i ViewIndex<'s>,
    context: Vec<DeclId<'s>>,
    /// The resources added so far (see `add_rules_reading_involved_resources`).
    resources: Vec<usize>,
}

impl<'s> ContextBuilder<'_, 's> {
    fn add(&mut self, loc: SrcLoc) {
        self.context.push(self.index.decl_id(loc));
    }

    /// A rule or permission body: also the relations and groups it reads, since a lower layer
    /// redeclaring one of those changes what the body means.
    fn add_body(&mut self, decl: SrcLoc, body: &Expr) {
        self.add(decl);
        let mut referenced = Vec::new();
        relations_and_groups_in(body, &mut referenced);
        for name in referenced {
            let index = self.index;
            let decls = index.relations.get(name).into_iter().chain(index.groups.get(name)).flatten();
            self.context.extend(decls.map(|&loc| index.decl_id(loc)));
        }
        let mut meaning = Vec::new();
        body_meaning_decls(self.index.spec, body, &mut meaning);
        meaning.into_iter().for_each(|loc| self.add(loc));
    }

    fn add_rule(&mut self, rule_idx: usize) {
        let rule = &self.index.spec.rules[rule_idx];
        self.add_body(rule.loc, &rule.body);
    }

    /// Every permission of `action`: who may call it decides `Unauthorized` handling, dead
    /// permissions and confused-deputy findings, and each leaf may add its own.
    fn add_permissions_of(&mut self, action: &str) {
        let spec = self.index.spec;
        for &p in self.index.permissions_by_action.get(action).into_iter().flatten() {
            self.add_body(spec.permissions[p].loc, &spec.permissions[p].body);
        }
    }

    /// Every relation: any `Actor -> R` relation counts as authority over `R` rows for
    /// confused-deputy checks, so a leaf adding one can fix that leaf's finding alone.
    fn add_relations(&mut self) {
        for r in &self.index.spec.relations {
            self.add(r.loc);
        }
    }

    /// The `system` lines of a flow's owner, including lower layers' lines that add it to
    /// groups: membership (e.g. in `InternalSystem`) decides PII egress and trust.
    fn add_owner_system(&mut self, system_idx: Option<usize>) {
        if let Some(sys) = system_idx.and_then(|i| self.index.spec.systems.get(i)) {
            self.add(sys.loc);
            sys.redeclared_at.iter().for_each(|&loc| self.add(loc));
        }
    }

    /// The declarations a finding about `subject` depends on: the action, event, resource or
    /// liveness property of that name with every `refine` / `delegate` that changed it in this
    /// view, its system's lines, the resources it touches (parameters, queries, loops,
    /// creates, upserts, deletes, and the resources their `ref` fields reach; their states
    /// decide which outcomes a flow must handle, their fields' `pii` marks and `ref`s what
    /// it leaks and leaves dangling), and, transitively, the actions it calls and events it
    /// spawns. A liveness property also depends on every flow that may change its resource's
    /// state.
    fn add_subject(&mut self, subject: &'s str) {
        let index = self.index;
        let spec = index.spec;
        let mut pending: Vec<&'s str> = vec![subject];
        let mut visited: HashSet<&'s str> = HashSet::new();
        while let Some(name) = pending.pop() {
            if !visited.insert(name) {
                continue;
            }
            if let Some(&a) = index.actions.get(name) {
                let act = &spec.actions[a];
                self.add(act.loc);
                act.refined_at.iter().for_each(|&loc| self.add(loc));
                self.add_owner_system(act.system_idx);
                self.add_resources_reached(&index.action_resources[a]);
                pending.extend(act.calls.iter().map(String::as_str));
                pending.extend(act.branches.iter().flat_map(|b| b.spawns.iter().map(String::as_str)));
            }
            if let Some(&e) = index.events.get(name) {
                let ev = &spec.events[e];
                self.add(ev.loc);
                self.add_owner_system(ev.system_idx);
                self.add_resources_reached(&index.event_resources[e]);
                pending.extend(ev.calls.iter().map(String::as_str));
                for h in &ev.handlers {
                    pending.extend(h.calls.iter().chain(&h.spawns).map(String::as_str));
                }
            }
            if let Some(&r) = index.resources.get(name) {
                self.add_resource(r);
            }
            if let Some(&l) = index.liveness.get(name) {
                let lv = &spec.liveness[l];
                self.add(lv.loc);
                if let Some(r) = lv.res_idx {
                    self.add_resource(r);
                    self.add_writers_of(r, "state");
                }
            }
        }
    }

    fn add_resource(&mut self, res_idx: usize) {
        self.resources.push(res_idx);
        let r = &self.index.spec.resources[res_idx];
        self.add(r.loc);
        r.refined_at.iter().for_each(|&loc| self.add(loc));
    }

    /// `roots` and every resource their `ref` fields reach (transitively): a flow holding a
    /// row can read through its `ref`s (`x.acct.owner`), so those resources' declarations and
    /// refinements matter as much as its own.
    fn add_resources_reached(&mut self, roots: &[usize]) {
        let resources = &self.index.spec.resources;
        let mut reached: HashSet<usize> = HashSet::new();
        let mut pending: Vec<usize> = roots.to_vec();
        while let Some(r) = pending.pop() {
            if !reached.insert(r) {
                continue;
            }
            self.add_resource(r);
            for field in &resources[r].fields {
                if let ValueType::Resource { res_idx: Some(target), .. } = field.ty {
                    pending.push(target);
                }
            }
        }
    }

    /// Every flow (with its refinements) that may write `field` of `res_idx` rows.
    fn add_writers_of(&mut self, res_idx: usize, field: &str) {
        let index = self.index;
        self.context.extend(index.writers_of(res_idx, field).iter().map(|&loc| index.decl_id(loc)));
    }

    fn finish(mut self) -> Vec<DeclId<'s>> {
        self.context.sort_unstable();
        self.context.dedup();
        self.context
    }
}

/// The view's source declarations a finding depends on, beyond its own location: two views'
/// findings are merged only if one edit would fix both, so this lists every declaration whose
/// change (in one leaf only) could fix it in that leaf alone.
fn finding_context<'s>(index: &ViewIndex<'s>, finding: &'s VerifyFinding, cores: &mut RuleCores<'s>, view_idx: usize) -> Vec<DeclId<'s>> {
    let spec = index.spec;
    let mut ctx = ContextBuilder { index, context: Vec::new(), resources: Vec::new() };
    ctx.add_subject(&finding.subject);
    ctx.add_permissions_of(&finding.subject);
    // The other side of an interleaving, a write race or a lock-order cycle is as much a
    // cause as the subject: removing a leaf's own `Mover` fixes that leaf's TOCTOU alone.
    for flow in flows_named_in(finding) {
        ctx.add_subject(flow);
    }
    ctx.add_involved_resources(finding);
    let rule_core = match finding.kind.as_str() {
        "RULE_CONTRADICTION" => {
            let blamed = rule_names_in_message(&finding.message)
                .next()
                .and_then(|name| index.rules.get(name))
                .and_then(|idxs| idxs.first().copied());
            Some(match blamed {
                Some(blamed) => cores.contradiction_core(spec, blamed),
                // No rule is blamed: the whole rule set is contradictory.
                None => Some((0..spec.rules.len()).collect()),
            })
        }
        // Only the rules that make the permission unsatisfiable: a leaf's unrelated rule
        // does not make the base layer's dead permission a different finding.
        "DEAD_PERMISSION" => Some(match index.actions.get(finding.subject.as_str()) {
            Some(&action_idx) => cores.dead_permission_core(spec, action_idx, &finding.message),
            None => Some((0..spec.rules.len()).collect()),
        }),
        _ => None,
    };
    match rule_core {
        Some(Some(rules)) => rules.into_iter().for_each(|r| ctx.add_rule(r)),
        // The core could not be computed in time: keep the finding to this view.
        Some(None) => ctx.context.push((UNDECIDED_CORE, view_idx, 0)),
        None => {}
    }
    // A contradiction's message names only rules of its core.
    if finding.kind == "RULE_CONTRADICTION" {
        return ctx.finish();
    }
    if finding.kind == "CONFUSED_DEPUTY" {
        ctx.add_relations();
    }
    if decided_under_rules(&finding.kind) {
        if let Some(r) = index.liveness.get(finding.subject.as_str()).and_then(|&l| spec.liveness[l].res_idx) {
            for &touched in index.state_writer_resources.get(&r).into_iter().flatten() {
                ctx.add_resource(touched);
            }
        }
        ctx.add_rules_reading_involved_resources();
    }
    for name in finding.rule.as_deref().into_iter().chain(rule_names_in_message(&finding.message)) {
        for &r in index.rules.get(name).into_iter().flatten() {
            ctx.add_rule(r);
        }
    }
    ctx.finish()
}

/// Whether findings of `kind` answer a question asked under the view's rules (a guard that can
/// never hold, a transition that can never fire, a write that may break a rule or decrease a
/// cell), so a leaf's own rule can cause or fix them in that leaf alone. Contradictions and
/// dead permissions have their own minimal rule cores.
fn decided_under_rules(kind: &str) -> bool {
    matches!(
        kind,
        "DEAD_BRANCH" | "LIVENESS_VIOLATION" | "CONFUSED_DEPUTY" | "INVARIANT_VIOLATION" | "NON_IDEMPOTENT_MUTATION" | "INCONCLUSIVE"
    )
}

impl ContextBuilder<'_, '_> {
    /// Every rule that reads rows of a resource the finding involves: conservatively, the
    /// rules the finding's question may depend on (no minimal core is computed for it).
    fn add_rules_reading_involved_resources(&mut self) {
        let index = self.index;
        for (rule_idx, read) in index.rule_resources.iter().enumerate() {
            if read.iter().any(|r| self.resources.contains(r)) {
                self.add_rule(rule_idx);
            }
        }
    }
}

/// The flows a finding names besides its subject, as flow labels (`Flow :: on Branch`) quoted
/// in its message (`'Core.Mover :: on Ok'`) or counterexample (`"Fwd :: on Ok"`).
fn flows_named_in(finding: &VerifyFinding) -> Vec<&str> {
    let texts = [Some(finding.message.as_str()), finding.counterexample_json.as_deref()];
    let mut flows: Vec<&str> = texts
        .into_iter()
        .flatten()
        .flat_map(|text| text.split(['\'', '"']))
        .filter_map(|quoted| quoted.split_once(" :: ").map(|(flow, _)| flow))
        // A segment between two quotes that is not a label has spaces before its ` :: `.
        .filter(|flow| !flow.is_empty() && !flow.contains(char::is_whitespace))
        .collect();
    flows.sort_unstable();
    flows.dedup();
    flows
}

/// The string value of `"key":"..."` in a counterexample (flat JSON of identifiers).
fn counterexample_string<'f>(finding: &'f VerifyFinding, key: &str) -> Option<&'f str> {
    let json = finding.counterexample_json.as_deref()?;
    let needle = format!("\"{key}\":\"");
    let start = json.find(&needle)? + needle.len();
    json[start..].split('"').next()
}

impl<'s> ContextBuilder<'_, 's> {
    /// The resources a finding's counterexample names, and per kind the flows that write the
    /// involved cells: a write race involves every flow writing the cell, a TOCTOU every flow
    /// that can change the row's state (the message names only the first one found).
    fn add_involved_resources(&mut self, finding: &VerifyFinding) {
        let index = self.index;
        let resource = |key| counterexample_string(finding, key).and_then(|name| index.resources.get(name).copied());
        // A dangling reference is caused by the deleted resource and by the `ref` field of the
        // referencing one, which a leaf's `refine resource` may have added.
        for key in ["resource", "deleted", "referencing_resource"] {
            if let Some(r) = resource(key) {
                self.add_resource(r);
            }
        }
        match (finding.kind.as_str(), resource("resource")) {
            ("TOCTOU_INTERLEAVING_BUG", Some(r)) => self.add_writers_of(r, "state"),
            ("CONCURRENT_WRITE_RACE", Some(r)) => {
                if let Some(field) = counterexample_string(finding, "field") {
                    self.add_writers_of(r, field);
                }
            }
            _ => {}
        }
    }
}

/// Stands in for a rule core that could not be computed within its budget; paired with the
/// view's index, it makes the finding that view's own.
const UNDECIDED_CORE: &str = "<rule core not computed>";

/// How many satisfiability checks all rule-core computations of one `check` may make
/// together. Past it, contradictions and dead permissions are reported per view instead of
/// merged (more output, never a wrong merge). A count rather than a time limit, so the same
/// spec always gives the same output.
const RULE_CORE_CHECK_BUDGET: usize = 4000;

/// What one rule core answers, apart from the rules: the blamed rule of a contradiction, or a
/// dead-permission finding with the declarations its permissions read (see the callers). Two
/// views asking the same question about the same rule declarations get the same answer.
type CoreQuestion<'s> = Vec<DeclId<'s>>;

/// Minimal rule cores of `RULE_CONTRADICTION` and `DEAD_PERMISSION` findings. Leaf views share
/// their ancestors' rules, so the same finding is usually caused by the same rule
/// declarations: a core found in one view is reused by every later view that has all its
/// rules. A minimal core stays one in any view with the same question, because whether a set
/// of rules contradicts (or kills a permission) depends only on that set; reusing it also
/// gives the views the same core when there are several.
struct RuleCores<'s> {
    /// Per question, the cores found so far (as rule declarations), in the order found.
    known: HashMap<CoreQuestion<'s>, Vec<Vec<DeclId<'s>>>>,
    checks_left: Cell<usize>,
    /// The verification scope, for re-checking permissions.
    scope: usize,
}

impl<'s> RuleCores<'s> {
    fn new(scope: usize) -> Self {
        RuleCores { known: HashMap::new(), checks_left: Cell::new(RULE_CORE_CHECK_BUDGET), scope }
    }

    /// Takes one check from the budget; `None` when it is used up.
    fn take_check(&self) -> Option<()> {
        let left = self.checks_left.get().checked_sub(1)?;
        self.checks_left.set(left);
        Some(())
    }

    /// The indexes (into `spec.rules`) of a minimal contradiction core blamed on rule `blamed`
    /// (see `minimal_contradiction_core`), or `None` when the budget is used up.
    fn contradiction_core(&mut self, spec: &'s Spec, blamed: usize) -> Option<Vec<usize>> {
        let mut question = vec![("<contradiction>", 0, 0), decl_id(spec, spec.rules[blamed].loc)];
        // What the candidate rules mean in this view (systems' group lines, state maps).
        question.extend(meaning_decl_ids(spec, spec.rules[..=blamed].iter().map(|r| &r.body)));
        // The core may use only the rules up to the blamed one (it is blamed because the
        // rules before it are satisfiable together).
        let rule_ids: Vec<DeclId<'s>> = spec.rules[..=blamed].iter().map(|r| decl_id(spec, r.loc)).collect();
        self.known_or_computed(question, &rule_ids, |cores| {
            let contradict = |rules: &[usize]| {
                cores.take_check()?;
                // Undecided counts as satisfiable: it keeps rules in the core (more context,
                // never a wrong merge).
                Some(rules_satisfiable_at_scope(spec, rules, None, cores.scope) == Some(false))
            };
            minimal_contradiction_core(&contradict, blamed)
        })
    }

    /// The indexes (into `spec.rules`) of a minimal set of rules under which the
    /// `DEAD_PERMISSION` finding `message` about action `action_idx` still holds (empty when
    /// its permission is unsatisfiable on its own), or `None` when the budget is used up.
    fn dead_permission_core(&mut self, spec: &'s Spec, action_idx: usize, message: &'s str) -> Option<Vec<usize>> {
        // Everything the answer depends on besides the rules: the finding, the action, its
        // permissions, and the relations and groups (their declarations decide what the bodies
        // mean).
        let permissions: Vec<usize> = (0..spec.permissions.len()).filter(|&p| spec.permissions[p].action_idx == Some(action_idx)).collect();
        let mut question: CoreQuestion<'s> = vec![(message, 0, 0), decl_id(spec, spec.actions[action_idx].loc)];
        question.extend(permissions.iter().map(|&p| decl_id(spec, spec.permissions[p].loc)));
        question.extend(spec.relations.iter().map(|r| decl_id(spec, r.loc)));
        question.extend(spec.groups.iter().map(|g| decl_id(spec, g.loc)));
        // What the permissions and rules mean in this view (systems' group lines, state maps).
        let bodies = permissions.iter().map(|&p| &spec.permissions[p].body).chain(spec.rules.iter().map(|r| &r.body));
        question.extend(meaning_decl_ids(spec, bodies));
        // "Permission 'P' of ..." is about permission `P` alone (another one admits callers,
        // with any subset of the rules too); otherwise no permission admits anyone.
        let only = name_quoted_after(message, "Permission '")
            .and_then(|name| permissions.iter().copied().find(|&p| spec.permissions[p].name == name));
        let rule_ids: Vec<DeclId<'s>> = spec.rules.iter().map(|r| decl_id(spec, r.loc)).collect();
        let scope = self.scope;
        self.known_or_computed(question, &rule_ids, |cores| {
            let still_dead = |rules: &[usize]| {
                cores.take_check()?;
                // Undecided counts as not dead: it keeps rules in the core.
                Some(permission_dead_under(spec, action_idx, only, rules, scope) == Some(true))
            };
            let all_rules: Vec<usize> = (0..spec.rules.len()).collect();
            // No rule is known to be needed: the permission may be dead on its own.
            let mut core = quick_xplain(&still_dead, &[], true, &all_rules)?;
            core.sort_unstable();
            Some(core)
        })
    }

    /// A core of `question` among the rules `rule_ids` (this view's declarations, indexed like
    /// the rules `compute` sees): the first known one whose rules all are among them, else one
    /// computed by `compute` and remembered.
    fn known_or_computed(
        &mut self,
        question: CoreQuestion<'s>,
        rule_ids: &[DeclId<'s>],
        compute: impl FnOnce(&Self) -> Option<Vec<usize>>,
    ) -> Option<Vec<usize>> {
        let as_indexes = |core: &[DeclId<'s>]| -> Option<Vec<usize>> { core.iter().map(|id| rule_ids.iter().position(|r| r == id)).collect() };
        if let Some(core) = self.known.get(&question).into_iter().flatten().find_map(|core| as_indexes(core)) {
            return Some(core);
        }
        let core = compute(self)?;
        self.known.entry(question).or_default().push(core.iter().map(|&r| rule_ids[r]).collect());
        Some(core)
    }
}

/// The name quoted right after `prefix` in `message`, e.g. `P` in `Permission 'P' of ...`.
fn name_quoted_after<'m>(message: &'m str, prefix: &str) -> Option<&'m str> {
    message.strip_prefix(prefix)?.split('\'').next()
}

/// The rules a contradiction blamed on rule `blamed` actually needs: a minimal subset of the
/// rules up to `blamed` that still contradicts, by `contradict` (see `RuleChecker::contradict`).
/// Two leaf views that interleave unrelated rules of their own (`rule R2` in one leaf) then
/// agree on the same base-layer contradiction. `blamed` itself is always needed: the rules
/// before it are satisfiable together.
///
/// QuickXplain (Junker 2004): O(k log n) checks for a core of k out of n rules, instead of one
/// per rule. It returns the core preferring earlier rules, which depends only on the order of
/// the rules that take part in some contradiction, so interleaved unrelated rules of a leaf do
/// not change it. `None` when `contradict` ran out of budget.
fn minimal_contradiction_core(contradict: &dyn Fn(&[usize]) -> Option<bool>, blamed: usize) -> Option<Vec<usize>> {
    let earlier: Vec<usize> = (0..blamed).collect();
    let mut core = quick_xplain(contradict, &[blamed], false, &earlier)?;
    core.push(blamed);
    core.sort_unstable();
    Some(core)
}

/// The QuickXplain recursion: a minimal subset of `candidates` that contradicts together with
/// `background` (assumed to, with all of `candidates`). `background_grew` says whether
/// `background` gained rules since the caller's check, i.e. whether it may contradict alone.
fn quick_xplain(
    contradict: &dyn Fn(&[usize]) -> Option<bool>,
    background: &[usize],
    background_grew: bool,
    candidates: &[usize],
) -> Option<Vec<usize>> {
    if background_grew && contradict(background)? {
        return Some(Vec::new());
    }
    if candidates.len() <= 1 {
        return Some(candidates.to_vec());
    }
    let (first, second) = candidates.split_at(candidates.len() / 2);
    let with_first: Vec<usize> = background.iter().chain(first).copied().collect();
    let from_second = quick_xplain(contradict, &with_first, !first.is_empty(), second)?;
    let with_from_second: Vec<usize> = background.iter().chain(&from_second).copied().collect();
    let from_first = quick_xplain(contradict, &with_from_second, !from_second.is_empty(), first)?;
    Some(from_first.into_iter().chain(from_second).collect())
}

fn dedupe_views<'v, 'a>(views: &'v [ViewResult<'a>], scope: usize) -> Vec<DedupedView<'v, 'a>> {
    // Contexts only matter when there is another view to compare with; computing one may
    // re-check rule subsets (`RuleCores`).
    let several_views = views.len() > 1;
    let mut cores = RuleCores::new(scope);
    let mut seen: HashSet<FindingKey<'v>> = HashSet::new();
    views
        .iter()
        .enumerate()
        .map(|(view_idx, view)| {
            let index = several_views.then(|| ViewIndex::new(view.spec));
            let mut new_findings = Vec::new();
            let mut already_reported = 0;
            for f in &view.findings {
                let key = FindingKey {
                    kind: &f.kind,
                    file: source_path(view.spec, f.loc),
                    line: f.loc.line,
                    col: f.loc.col,
                    subject: &f.subject,
                    branch: f.branch.as_deref(),
                    message: &f.message,
                    context: match &index {
                        Some(index) => finding_context(index, f, &mut cores, view_idx),
                        None => Vec::new(),
                    },
                };
                if seen.insert(key) {
                    new_findings.push(f);
                } else {
                    already_reported += 1;
                }
            }
            DedupedView { view, new_findings, already_reported }
        })
        .collect()
}

/// Prints the reports of all `views` and returns the exit status: 1 if any view has a
/// finding, else 0.
pub fn print_check_results(entry_path: &str, views: &[ViewResult], scope: usize, json: bool) -> i32 {
    let deduped = dedupe_views(views, scope);
    let status = if deduped.iter().any(|d| !d.new_findings.is_empty()) { 1 } else { 0 };
    let text = if json {
        let reports: Vec<String> = deduped.iter().map(|d| json_view_report(entry_path, d, scope)).collect();
        // Several views (one per leaf layer) form one array of per-view reports.
        if reports.len() == 1 {
            format!("{}\n", reports[0])
        } else {
            format!("[\n{}\n]\n", reports.join(",\n"))
        }
    } else {
        deduped.iter().map(|d| text_view_report(d, scope)).collect()
    };
    write_stdout_or_exit(&text, status);
    status
}

fn text_view_report(d: &DedupedView, scope: usize) -> String {
    let view = d.view;
    let mut out = String::new();
    for f in &d.new_findings {
        // File 0 is the checked file, shown with its layer annotation; others are imports.
        let file = if f.loc.file == 0 { view.display_name } else { source_path(view.spec, f.loc) };
        let _ = writeln!(out, "[{}] {}:{}:{} ({})", f.kind, file, f.loc.line, f.loc.col, f.subject);
        let _ = writeln!(out, "  {}", f.message);
        if let Some(cx) = &f.counterexample_json {
            let _ = writeln!(out, "  Counterexample: {}", cx);
        }
        out.push('\n');
    }
    if view.findings.is_empty() {
        let _ = writeln!(
            out,
            "OK: {} verified cleanly (scope={}, rules={}, actions={}, events={})",
            view.display_name,
            scope,
            view.spec.rules.len(),
            view.spec.actions.len(),
            view.spec.events.len()
        );
    } else {
        let _ = match (d.new_findings.len(), d.already_reported) {
            (new, 0) => writeln!(out, "FAILED: {} finding(s) in {}", new, view.display_name),
            (0, repeated) => writeln!(
                out,
                "FAILED: {} finding(s) in {}, all already reported for an earlier layer view",
                repeated, view.display_name
            ),
            (new, repeated) => writeln!(
                out,
                "FAILED: {} finding(s) in {} (+{} already reported for an earlier layer view)",
                new, view.display_name, repeated
            ),
        };
    }
    out
}

/// `{"file":<entry path>,"layer":<name|null>,"scope":N,"findings":[...],"finding_count":N,
/// "already_reported":N}`. Each finding names its own `file`, since its line and column may
/// belong to an imported file.
fn json_view_report(entry_path: &str, d: &DedupedView, scope: usize) -> String {
    let findings: Vec<String> = d
        .new_findings
        .iter()
        .map(|f| {
            let mut obj = format!(
                "  {{\"kind\":{},\"subject\":{},\"file\":{},\"line\":{},\"col\":{},\"message\":{}",
                json_escape_str(&f.kind),
                json_escape_str(&f.subject),
                json_escape_str(source_path(d.view.spec, f.loc)),
                f.loc.line,
                f.loc.col,
                json_escape_str(&f.message)
            );
            if let Some(cx) = &f.counterexample_json {
                let _ = write!(obj, ",\"counterexample\":{}", cx);
            }
            obj.push('}');
            obj
        })
        .collect();
    format!(
        "{{\"file\":{},\"layer\":{},\"scope\":{},\"findings\":[\n{}\n],\"finding_count\":{},\"already_reported\":{}}}",
        json_escape_str(entry_path),
        json_layer(d.view.layer),
        scope,
        findings.join(",\n"),
        d.new_findings.len(),
        d.already_reported
    )
}

fn json_layer(layer: Option<&str>) -> String {
    layer.map_or_else(|| "null".to_string(), json_escape_str)
}

/// The `--json` report for a check that could not run (I/O, parse, layer or semantic
/// errors); same `file`/`layer` fields as a successful report.
pub fn json_error_report(entry_path: &str, layer: Option<&str>, scope: usize, errors: &[String]) -> String {
    let errors_json: Vec<String> = errors.iter().map(|e| json_escape_str(e)).collect();
    format!(
        "{{\"file\":{},\"layer\":{},\"scope\":{},\"errors\":[{}],\"findings\":[],\"finding_count\":0}}\n",
        json_escape_str(entry_path),
        json_layer(layer),
        scope,
        errors_json.join(",")
    )
}

/// Writes `text` to stdout. If stdout is closed early (`bspec-rs check ... | head`), stops
/// quietly with `status` instead of panicking on the broken pipe; any other write/flush error
/// (such as `ENOSPC` on `/dev/full`) is reported to stderr and exits with `2`.
pub fn write_stdout_or_exit(text: &str, status: i32) {
    let mut stdout = std::io::stdout().lock();
    if let Err(e) = stdout.write_all(text.as_bytes()).and_then(|_| stdout.flush()) {
        if e.kind() == std::io::ErrorKind::BrokenPipe {
            std::process::exit(status);
        }
        let _ = writeln!(std::io::stderr().lock(), "error: failed to write stdout: {}", e);
        std::process::exit(2);
    }
}

/* ==================== Canonical .bspec Source Renderer ==================== */

/// Renders a `Spec` (unresolved multi-layer or resolved single-view) back into valid `.bspec`
/// source text, preserving imports, subsystems, layers, refinements, delegations, and HTTP clauses.
pub fn render_bspec(spec: &Spec) -> String {
    let mut out = String::new();
    for imp in &spec.imports {
        let _ = writeln!(out, "import {}", format_string_literal(imp));
    }
    if !spec.imports.is_empty() {
        out.push('\n');
    }

    let unlayered = spec.layers.is_empty()
        || (spec.layers.len() == 1 && spec.layers[0].is_implicit && spec.layers[0].parent_name.is_none());

    if unlayered {
        let mut seen_subs: HashSet<&str> = HashSet::new();
        for sub in &spec.subsystems {
            if seen_subs.insert(sub.name.as_str()) {
                let _ = writeln!(out, "subsystem {}", sub.name);
            }
        }
        if !seen_subs.is_empty() {
            out.push('\n');
        }
        render_layer_contents(spec, None, &mut out);
    } else {
        let mut emitted_layer_subs: HashSet<&str> = HashSet::new();
        for (lidx, layer) in spec.layers.iter().enumerate() {
            if let Some(sub) = spec.subsystems.iter().find(|s| s.layer_idx == Some(lidx)) {
                let _ = writeln!(out, "subsystem {}", sub.name);
                emitted_layer_subs.insert(sub.name.as_str());
            }
            match &layer.parent_name {
                Some(parent) => {
                    let _ = writeln!(out, "layer {} refines {}\n", layer.name, parent);
                }
                None => {
                    let _ = writeln!(out, "layer {}\n", layer.name);
                }
            }
            render_layer_contents(spec, Some(lidx), &mut out);
        }
        let mut seen_unattached: HashSet<&str> = emitted_layer_subs;
        for sub in spec.subsystems.iter().filter(|s| s.layer_idx.is_none()) {
            if seen_unattached.insert(sub.name.as_str()) {
                let _ = writeln!(out, "subsystem {}", sub.name);
            }
        }
    }
    out
}

fn render_layer_contents(spec: &Spec, layer_filter: Option<usize>, out: &mut String) {
    let in_layer = |l: usize| layer_filter.is_none_or(|target| l == target);

    for g in spec.groups.iter().filter(|g| in_layer(g.layer_idx)) {
        if g.parents.is_empty() {
            let _ = writeln!(out, "group {}", g.name);
        } else {
            let _ = writeln!(out, "group {} in {}", g.name, g.parents.join(", "));
        }
    }
    if spec.groups.iter().any(|g| in_layer(g.layer_idx)) {
        out.push('\n');
    }

    for d in spec.delegates.iter().filter(|d| in_layer(d.from_layer)) {
        let _ = writeln!(out, "delegate to {} {{", d.target_layer_name);
        for item in &d.items {
            match item {
                DelegateItem::ActionCategories { action_name, categories, .. } => {
                    let cats: Vec<&str> = categories.iter().map(|c| c.as_str()).collect();
                    let _ = writeln!(out, "    action {} {{ {} }}", action_name, cats.join(", "));
                }
                DelegateItem::Event { event_name, .. } => {
                    let _ = writeln!(out, "    event {}", event_name);
                }
                DelegateItem::State { res_name, state_name, .. } => {
                    let _ = writeln!(out, "    state {}.{}", res_name, state_name);
                }
            }
        }
        out.push_str("}\n\n");
    }

    for r in spec.resources.iter().filter(|r| in_layer(r.layer_idx)) {
        let _ = writeln!(out, "resource {} {{", r.name);
        if !r.states.is_empty() {
            let _ = writeln!(out, "    states {{ {} }}", r.states.join(", "));
        }
        if let Some(ref init) = r.initial_state {
            let _ = writeln!(out, "    initial {}", init);
        }
        for f in &r.fields {
            let pii = if f.is_pii { "pii " } else { "" };
            let _ = writeln!(out, "    {} : {}{}", f.name, pii, format_field_type(&f.ty));
        }
        for ix in &r.indexes {
            let uniq = if ix.is_unique { "unique " } else { "" };
            let _ = writeln!(out, "    {}index ({})", uniq, ix.columns.join(", "));
        }
        out.push_str("}\n\n");
    }

    for rr in spec.refine_resources.iter().filter(|rr| in_layer(rr.layer_idx)) {
        let _ = writeln!(out, "refine resource {} {{", rr.name);
        if !rr.added_states.is_empty() {
            let _ = writeln!(out, "    states {{ {} }}", rr.added_states.join(", "));
        }
        for m in &rr.state_maps {
            let _ = writeln!(out, "    map {} -> {}", m.child_state, m.parent_state);
        }
        for f in &rr.added_fields {
            let pii = if f.is_pii { "pii " } else { "" };
            let _ = writeln!(out, "    {} : {}{}", f.name, pii, format_field_type(&f.ty));
        }
        for ix in &rr.added_indexes {
            let uniq = if ix.is_unique { "unique " } else { "" };
            let _ = writeln!(out, "    {}index ({})", uniq, ix.columns.join(", "));
        }
        out.push_str("}\n\n");
    }

    for rel in spec.relations.iter().filter(|r| in_layer(r.layer_idx)) {
        let _ = writeln!(
            out,
            "relation {}({}, {})",
            rel.name,
            format_field_type(&rel.left_type),
            format_field_type(&rel.right_type)
        );
    }
    if spec.relations.iter().any(|r| in_layer(r.layer_idx)) {
        out.push('\n');
    }

    for rule in spec.rules.iter().filter(|r| in_layer(r.layer_idx)) {
        let _ = writeln!(out, "rule {} {{\n    {}\n}}\n", rule.name, format_expr(&rule.body));
    }

    for lv in spec.liveness.iter().filter(|l| in_layer(l.layer_idx)) {
        let _ = writeln!(
            out,
            "liveness {} {{\n    {}: {} ~> {}\n}}\n",
            lv.name,
            lv.res_name,
            lv.from_state,
            lv.target_states.join(" | ")
        );
    }

    for perm in spec.permissions.iter().filter(|p| in_layer(p.layer_idx)) {
        let _ = writeln!(
            out,
            "permission {} on {}({}) {{\n    {}\n}}\n",
            perm.name,
            perm.action_name,
            perm.param_names.join(", "),
            format_expr(&perm.body)
        );
    }

    // Partition actions and events around the layer's `system` lines using the same rule as
    // `db::render`: unowned unqualified declarations (plus any qualified declarations ordered
    // before the last unowned unqualified one) appear before `system` lines so `current_system`
    // remains `None` for unowned items while preserving relative declaration order.
    let owner_of = |sys_idx: Option<usize>| -> &str {
        sys_idx
            .and_then(|i| spec.systems.get(i))
            .map(|s| s.name.as_str())
            .unwrap_or("")
    };
    let goes_before_systems = |owner: &str, name: &str, idx: usize, last_unowned: Option<usize>| -> bool {
        if owner.is_empty() && !name.contains('.') {
            return true;
        }
        match last_unowned {
            Some(max_unowned) => name.contains('.') && idx < max_unowned,
            None => false,
        }
    };

    let layer_actions: Vec<&ActionDecl> = spec.actions.iter().filter(|a| in_layer(a.layer_idx)).collect();
    let last_unowned_action = layer_actions
        .iter()
        .enumerate()
        .filter(|(_, a)| owner_of(a.system_idx).is_empty() && !a.name.contains('.'))
        .map(|(i, _)| i)
        .max();
    let (actions_before, actions_after): (Vec<&ActionDecl>, Vec<&ActionDecl>) = layer_actions
        .into_iter()
        .enumerate()
        .partition_map_before_after(|(i, a)| goes_before_systems(owner_of(a.system_idx), &a.name, *i, last_unowned_action), |(_, a)| a);

    let layer_events: Vec<&EventDecl> = spec.events.iter().filter(|e| in_layer(e.layer_idx)).collect();
    let last_unowned_event = layer_events
        .iter()
        .enumerate()
        .filter(|(_, e)| owner_of(e.system_idx).is_empty() && !e.name.contains('.'))
        .map(|(i, _)| i)
        .max();
    let (events_before, events_after): (Vec<&EventDecl>, Vec<&EventDecl>) = layer_events
        .into_iter()
        .enumerate()
        .partition_map_before_after(|(i, e)| goes_before_systems(owner_of(e.system_idx), &e.name, *i, last_unowned_event), |(_, e)| e);

    let layer_systems_decls: Vec<_> = spec.systems.iter().filter(|s| in_layer(s.layer_idx)).collect();
    let layer_system_names: HashSet<&str> = layer_systems_decls.iter().map(|s| s.name.as_str()).collect();

    let mut no_active_system: Option<&str> = None;
    for act in actions_before {
        render_action_decl(spec, act, &layer_system_names, false, &mut no_active_system, out);
    }
    for ev in events_before {
        render_event_decl(spec, ev, &layer_system_names, false, &mut no_active_system, out);
    }

    let mut active_system: Option<&str> = None;
    for sys in &layer_systems_decls {
        if sys.groups.is_empty() {
            let _ = writeln!(out, "system {}", sys.name);
        } else {
            let _ = writeln!(out, "system {} in {}", sys.name, sys.groups.join(", "));
        }
        active_system = Some(sys.name.as_str());
    }
    if !layer_systems_decls.is_empty() {
        out.push('\n');
    }

    for act in actions_after {
        render_action_decl(spec, act, &layer_system_names, true, &mut active_system, out);
    }
    for ra in spec.refine_actions.iter().filter(|ra| in_layer(ra.layer_idx)) {
        render_refine_action_decl(ra, out);
    }
    for ev in events_after {
        render_event_decl(spec, ev, &layer_system_names, true, &mut active_system, out);
    }
}

trait PartitionMapBeforeAfter: Iterator + Sized {
    fn partition_map_before_after<T>(
        self,
        mut pred: impl FnMut(&Self::Item) -> bool,
        mut map_val: impl FnMut(Self::Item) -> T,
    ) -> (Vec<T>, Vec<T>) {
        let mut before = Vec::new();
        let mut after = Vec::new();
        for item in self {
            if pred(&item) {
                before.push(map_val(item));
            } else {
                after.push(map_val(item));
            }
        }
        (before, after)
    }
}

impl<I: Iterator> PartitionMapBeforeAfter for I {}

fn push_owner_line<'a>(
    spec: &'a Spec,
    decl_name: &'a str,
    system_idx: Option<usize>,
    layer_systems: &HashSet<&'a str>,
    active_system: &mut Option<&'a str>,
    out: &mut String,
) {
    if let Some((qualifier, _)) = decl_name.split_once('.') {
        if layer_systems.contains(qualifier) && *active_system != Some(qualifier) {
            let _ = writeln!(out, "system {}", qualifier);
            *active_system = Some(qualifier);
        }
        return;
    }
    if let Some(owner) = system_idx.and_then(|i| spec.systems.get(i)).map(|s| s.name.as_str()) {
        if !owner.is_empty() && *active_system != Some(owner) {
            let _ = writeln!(out, "system {}", owner);
            *active_system = Some(owner);
        }
    }
}

fn format_serialized_clause(decl_name: &str, dlock: Option<&str>) -> String {
    match dlock {
        None => String::new(),
        Some(lock) if lock == format!("self:{}", decl_name) => " serialized".to_string(),
        Some(lock) => format!(" serialized({})", format_string_literal(lock)),
    }
}

fn render_action_decl<'a>(
    spec: &'a Spec,
    act: &'a ActionDecl,
    layer_systems: &HashSet<&'a str>,
    emit_owner: bool,
    active_system: &mut Option<&'a str>,
    out: &mut String,
) {
    if emit_owner {
        push_owner_line(spec, &act.name, act.system_idx, layer_systems, active_system, out);
    }
    let params = act
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_param_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ");
    let ret = act
        .return_type
        .as_ref()
        .map(|t| format!(" -> {}", format_param_type(t)))
        .unwrap_or_default();
    let idem = match (act.idempotent, &act.idempotency_key) {
        (true, Some(k)) if !k.is_empty() => format!(" idempotent by({})", k),
        (true, _) => " idempotent".to_string(),
        (false, _) => String::new(),
    };
    let ser = format_serialized_clause(&act.name, act.distributed_lock.as_deref());
    let be = if act.best_effort { " best_effort" } else { "" };
    let to = act.timeout_ms.map(|ms| format!(" timeout {}ms", ms)).unwrap_or_default();
    let http = match (&act.http_method, &act.http_path) {
        (Some(m), Some(p)) => format!(" http {} {}", m, format_string_literal(p)),
        _ => String::new(),
    };
    let faults = if act.declared_faults.is_empty() {
        String::new()
    } else {
        format!(" faults {{ {} }}", act.declared_faults.join(", "))
    };
    let calls = if act.calls.is_empty() {
        String::new()
    } else {
        format!(" calls {}", act.calls.join(", "))
    };
    let _ = writeln!(out, "action {}({}){}{}{}{}{}{}{}{} {{", act.name, params, ret, idem, ser, be, to, http, faults, calls);
    render_branches(&act.branches, out);
    out.push_str("}\n\n");
}

fn render_refine_action_decl(ra: &RefineActionDecl, out: &mut String) {
    let idem = match (ra.idempotent, &ra.idempotency_key) {
        (true, Some(k)) if !k.is_empty() => format!(" idempotent by({})", k),
        (true, _) => " idempotent".to_string(),
        (false, _) => String::new(),
    };
    let ser = format_serialized_clause(&ra.name, ra.distributed_lock.as_deref());
    let be = if ra.best_effort { " best_effort" } else { "" };
    let to = ra.timeout_ms.map(|ms| format!(" timeout {}ms", ms)).unwrap_or_default();
    let http = match (&ra.http_method, &ra.http_path) {
        (Some(m), Some(p)) => format!(" http {} {}", m, format_string_literal(p)),
        _ => String::new(),
    };
    let faults = if ra.declared_faults.is_empty() {
        String::new()
    } else {
        format!(" faults {{ {} }}", ra.declared_faults.join(", "))
    };
    let calls = if ra.calls.is_empty() {
        String::new()
    } else {
        format!(" calls {}", ra.calls.join(", "))
    };
    let _ = writeln!(out, "refine action {}{}{}{}{}{}{}{} {{", ra.name, idem, ser, be, to, http, faults, calls);
    render_branches(&ra.branches, out);
    out.push_str("}\n\n");
}

fn render_branches(branches: &[Branch], out: &mut String) {
    for br in branches {
        let _ = write!(out, "    on {}", br.category.as_str());
        if let Some(ref sub) = br.subcode {
            let _ = write!(out, "({})", format_string_literal(sub));
        }
        if !br.spawns.is_empty() {
            let _ = write!(out, " spawns {}", br.spawns.join(", "));
        }
        if !br.body.is_empty() {
            out.push_str(" {\n");
            let body_txt = format_stmts(&br.body, 2);
            if !body_txt.is_empty() {
                out.push_str(&body_txt);
                out.push('\n');
            }
            out.push_str("    }");
        }
        out.push('\n');
    }
}

fn render_event_decl<'a>(
    spec: &'a Spec,
    ev: &'a EventDecl,
    layer_systems: &HashSet<&'a str>,
    emit_owner: bool,
    active_system: &mut Option<&'a str>,
    out: &mut String,
) {
    if emit_owner {
        push_owner_line(spec, &ev.name, ev.system_idx, layer_systems, active_system, out);
    }
    let params = ev
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_param_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ");
    let idem = match (ev.idempotent, &ev.idempotency_key) {
        (true, Some(k)) if !k.is_empty() => format!(" idempotent by({})", k),
        (true, _) => " idempotent".to_string(),
        (false, _) => String::new(),
    };
    let ser = format_serialized_clause(&ev.name, ev.distributed_lock.as_deref());
    let calls = if ev.calls.is_empty() {
        String::new()
    } else {
        format!(" calls {}", ev.calls.join(", "))
    };
    let _ = writeln!(out, "event {}({}){}{}{} {{", ev.name, params, idem, ser, calls);
    for h in &ev.handlers {
        let _ = write!(out, "    on {}", h.state_name);
        if !h.calls.is_empty() {
            let _ = write!(out, " calls {}", h.calls.join(", "));
        }
        if !h.spawns.is_empty() {
            let _ = write!(out, " spawns {}", h.spawns.join(", "));
        }
        if !h.body.is_empty() {
            out.push_str(" {\n");
            let body_txt = format_stmts(&h.body, 2);
            if !body_txt.is_empty() {
                out.push_str(&body_txt);
                out.push('\n');
            }
            out.push_str("    }");
        }
        out.push('\n');
    }
    out.push_str("}\n\n");
}

fn format_string_literal(text: &str) -> String {
    let body: String = text
        .chars()
        .map(|c| if c == '"' || (c as u32) < 0x20 || c == '\x7f' { '?' } else { c })
        .collect();
    format!("\"{}\"", body)
}

fn format_field_type(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "int".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key => "key".to_string(),
        ValueType::Actor => "ref Actor".to_string(),
        ValueType::Resource { name, .. } => format!("ref {}", name),
        _ => "int".to_string(),
    }
}

fn format_param_type(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "int".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key => "key".to_string(),
        ValueType::Actor => "Actor".to_string(),
        ValueType::Resource { name, .. } => name.clone(),
        ValueType::List { name, .. } => format!("list<{}>", name),
        _ => "int".to_string(),
    }
}

fn format_stmts(stmts: &[Stmt], indent: usize) -> String {
    let mut lines = Vec::new();
    let pad = "    ".repeat(indent);
    for st in stmts {
        match &st.kind {
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, has_arg_list, handlers } => {
                let t_pfx = if *best_effort { "try " } else { "" };
                let r_sfx = if *retries > 0 { format!(" retries {}", retries) } else { String::new() };
                let head = if !has_arg_list {
                    format!("{}let {} = {}call {}{}", pad, var_name, t_pfx, callee, r_sfx)
                } else {
                    let a: Vec<String> = args.iter().map(format_expr).collect();
                    format!("{}let {} = {}call {}({}){}", pad, var_name, t_pfx, callee, a.join(", "), r_sfx)
                };
                if handlers.is_empty() {
                    lines.push(head);
                } else {
                    lines.push(format!("{} {{", head));
                    for h in handlers {
                        if h.body.is_empty() {
                            lines.push(format!("{}    on {}", pad, h.category.as_str()));
                        } else {
                            lines.push(format!("{}    on {} {{", pad, h.category.as_str()));
                            lines.push(format_stmts(&h.body, indent + 2));
                            lines.push(format!("{}    }}", pad));
                        }
                    }
                    lines.push(format!("{}}}", pad));
                }
            }
            StmtKind::Call { callee, args, retries, best_effort, has_arg_list, handlers } => {
                let t_pfx = if *best_effort { "try " } else { "" };
                let r_sfx = if *retries > 0 { format!(" retries {}", retries) } else { String::new() };
                let head = if !has_arg_list {
                    format!("{}{}call {}{}", pad, t_pfx, callee, r_sfx)
                } else {
                    let a: Vec<String> = args.iter().map(format_expr).collect();
                    format!("{}{}call {}({}){}", pad, t_pfx, callee, a.join(", "), r_sfx)
                };
                if handlers.is_empty() {
                    lines.push(head);
                } else {
                    lines.push(format!("{} {{", head));
                    for h in handlers {
                        if h.body.is_empty() {
                            lines.push(format!("{}    on {}", pad, h.category.as_str()));
                        } else {
                            lines.push(format!("{}    on {} {{", pad, h.category.as_str()));
                            lines.push(format_stmts(&h.body, indent + 2));
                            lines.push(format!("{}    }}", pad));
                        }
                    }
                    lines.push(format!("{}}}", pad));
                }
            }
            StmtKind::FnCall { name, args } => {
                let a: Vec<String> = args.iter().map(format_expr).collect();
                lines.push(format!("{}{}({})", pad, name, a.join(", ")));
            }
            StmtKind::Spawn { event_name, args, has_arg_list } => {
                if !has_arg_list {
                    lines.push(format!("{}spawn {}", pad, event_name));
                } else {
                    let a: Vec<String> = args.iter().map(format_expr).collect();
                    lines.push(format!("{}spawn {}({})", pad, event_name, a.join(", ")));
                }
            }
            StmtKind::Assign { target_name, field_name, value } => {
                lines.push(format!("{}{}.{} = {}", pad, target_name, field_name, format_expr(value)));
            }
            StmtKind::Create { var_name, res_name, fields } => {
                let prefix = match var_name {
                    Some(v) => format!("{}let {} = create {}", pad, v, res_name),
                    None => format!("{}create {}", pad, res_name),
                };
                if fields.is_empty() {
                    lines.push(prefix);
                } else {
                    let fstr: Vec<String> = fields.iter().map(|(k, v)| format!("{}: {}", k, format_expr(v))).collect();
                    lines.push(format!("{} {{ {} }}", prefix, fstr.join(", ")));
                }
            }
            StmtKind::Upsert { var_name, res_name, fields } => {
                let prefix = match var_name {
                    Some(v) => format!("{}let {} = upsert {}", pad, v, res_name),
                    None => format!("{}upsert {}", pad, res_name),
                };
                if fields.is_empty() {
                    lines.push(prefix);
                } else {
                    let fstr: Vec<String> = fields.iter().map(|(k, v)| format!("{}: {}", k, format_expr(v))).collect();
                    lines.push(format!("{} {{ {} }}", prefix, fstr.join(", ")));
                }
            }
            StmtKind::Delete { target_name, by_key } => match by_key {
                Some(k) => lines.push(format!("{}delete {} by({})", pad, target_name, format_expr(k))),
                None => lines.push(format!("{}delete {}", pad, target_name)),
            },
            StmtKind::Query { var_name, res_name, filter_cols, filter_values } => {
                let prefix = match var_name {
                    Some(v) => format!("{}let {} = query {}", pad, v, res_name),
                    None => format!("{}query {}", pad, res_name),
                };
                lines.push(format!("{}{}", prefix, format_query_filter(filter_cols, filter_values)));
            }
            StmtKind::Assume { cond } => {
                lines.push(format!("{}assume {}", pad, format_expr(cond)));
            }
            StmtKind::Return { value } => {
                lines.push(format!("{}return {}", pad, format_expr(value)));
            }
            StmtKind::ReturnQuery { res_name, filter_cols, filter_values } => {
                lines.push(format!(
                    "{}return query {}{}",
                    pad,
                    res_name,
                    format_query_filter(filter_cols, filter_values)
                ));
            }
            StmtKind::Tx { label, locks, body } => {
                let lock_clause = if locks.is_empty() {
                    String::new()
                } else {
                    format!(" locks({})", locks.join(", "))
                };
                let mut block = match label {
                    Some(lbl) => format!("{}tx {}{} {{\n", pad, format_string_literal(lbl), lock_clause),
                    None => format!("{}tx{} {{\n", pad, lock_clause),
                };
                let tb = format_stmts(body, indent + 1);
                if !tb.is_empty() {
                    block.push_str(&tb);
                    block.push('\n');
                }
                block.push_str(&format!("{}}}", pad));
                lines.push(block);
            }
            StmtKind::ForQuery { var_name, res_name, filter_cols, filter_values, body } => {
                let by_cl = format_query_filter(filter_cols, filter_values);
                let mut block = format!("{}for {} in query {}{} {{\n", pad, var_name, res_name, by_cl);
                let fb = format_stmts(body, indent + 1);
                if !fb.is_empty() {
                    block.push_str(&fb);
                    block.push('\n');
                }
                block.push_str(&format!("{}}}", pad));
                lines.push(block);
            }
            StmtKind::If { cond, then_body, else_body } => {
                let mut block = format!("{}if {} {{\n", pad, format_expr(cond));
                let tb = format_stmts(then_body, indent + 1);
                if !tb.is_empty() {
                    block.push_str(&tb);
                    block.push('\n');
                }
                if else_body.is_empty() {
                    block.push_str(&format!("{}}}", pad));
                } else {
                    block.push_str(&format!("{}}} else {{\n", pad));
                    let eb = format_stmts(else_body, indent + 1);
                    if !eb.is_empty() {
                        block.push_str(&eb);
                        block.push('\n');
                    }
                    block.push_str(&format!("{}}}", pad));
                }
                lines.push(block);
            }
        }
    }
    lines.join("\n")
}

fn format_query_filter(filter_cols: &[String], filter_values: &[Option<Expr>]) -> String {
    if filter_cols.is_empty() {
        return String::new();
    }
    let filters: Vec<String> = filter_cols
        .iter()
        .enumerate()
        .map(|(i, col)| match filter_values.get(i) {
            Some(Some(value)) => format!("{} == {}", col, format_expr(value)),
            _ => col.clone(),
        })
        .collect();
    format!(" by({})", filters.join(", "))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Implies,
    Or,
    And,
    Compare,
    Add,
    Mul,
    Unary,
    Postfix,
}

#[derive(Clone, Copy)]
struct ExprSlot {
    min_prec: Prec,
    rightmost: bool,
}

impl ExprSlot {
    const WHOLE: ExprSlot = ExprSlot { min_prec: Prec::Implies, rightmost: true };

    fn left(min_prec: Prec) -> ExprSlot {
        ExprSlot { min_prec, rightmost: false }
    }

    fn right(self, min_prec: Prec) -> ExprSlot {
        ExprSlot { min_prec, rightmost: self.rightmost }
    }
}

fn format_expr(e: &Expr) -> String {
    let mut out = String::new();
    write_expr(&mut out, e, ExprSlot::WHOLE);
    out
}

fn write_expr(out: &mut String, e: &Expr, slot: ExprSlot) {
    let is_quant = matches!(e.kind, ExprKind::Quant { .. });
    let prec = match &e.kind {
        ExprKind::Binary { op, .. } => binary_prec(*op),
        ExprKind::InGroup { .. } => Prec::Compare,
        ExprKind::Unary { .. } => Prec::Unary,
        ExprKind::IntLit(n) if *n < 0 => Prec::Unary,
        _ => Prec::Postfix,
    };
    if prec < slot.min_prec || (is_quant && !slot.rightmost) {
        out.push('(');
        write_expr_bare(out, e, ExprSlot::WHOLE);
        out.push(')');
    } else {
        write_expr_bare(out, e, slot);
    }
}

fn binary_prec(op: BinaryOp) -> Prec {
    match op {
        BinaryOp::Implies => Prec::Implies,
        BinaryOp::Or => Prec::Or,
        BinaryOp::And => Prec::And,
        BinaryOp::Eq | BinaryOp::Neq | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => Prec::Compare,
        BinaryOp::Add | BinaryOp::Sub => Prec::Add,
        BinaryOp::Mul => Prec::Mul,
    }
}

fn write_expr_bare(out: &mut String, e: &Expr, slot: ExprSlot) {
    match &e.kind {
        ExprKind::IntLit(n) => {
            let _ = write!(out, "{}", n);
        }
        ExprKind::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        ExprKind::Ident { name, .. } => out.push_str(name),
        ExprKind::Field { target, field, .. } => {
            write_expr(out, target, ExprSlot::left(Prec::Postfix));
            out.push('.');
            out.push_str(field);
        }
        ExprKind::RelCall { name, arg0, arg1, .. } => {
            out.push_str(name);
            out.push('(');
            write_expr(out, arg0, ExprSlot::WHOLE);
            out.push_str(", ");
            write_expr(out, arg1, ExprSlot::WHOLE);
            out.push(')');
        }
        ExprKind::InGroup { actor, group_name, .. } => {
            write_expr(out, actor, ExprSlot::left(Prec::Add));
            out.push_str(" in ");
            out.push_str(group_name);
        }
        ExprKind::Unary { op, operand } => {
            out.push_str(match op {
                UnaryOp::Not => "!",
                UnaryOp::Neg => "-",
            });
            // `-5` would re-parse as a folded literal and `--x` would not lex as two minus signs,
            // so a negated integer literal or nested negation keeps its parentheses.
            let operand_slot = slot.right(Prec::Unary);
            let keep_parens = *op == UnaryOp::Neg
                && matches!(
                    operand.kind,
                    ExprKind::IntLit(_) | ExprKind::Unary { op: UnaryOp::Neg, .. }
                );
            if keep_parens {
                out.push('(');
                write_expr_bare(out, operand, ExprSlot::WHOLE);
                out.push(')');
            } else {
                write_expr(out, operand, operand_slot);
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (lp, rp) = match binary_prec(*op) {
                Prec::Implies => (Prec::Or, Prec::Implies),
                Prec::Or => (Prec::Or, Prec::And),
                Prec::And => (Prec::And, Prec::Compare),
                Prec::Compare => (Prec::Add, Prec::Add),
                Prec::Add => (Prec::Add, Prec::Mul),
                _ => (Prec::Mul, Prec::Unary),
            };
            let sym = match op {
                BinaryOp::Add => "+",
                BinaryOp::Sub => "-",
                BinaryOp::Mul => "*",
                BinaryOp::Eq => "==",
                BinaryOp::Neq => "!=",
                BinaryOp::Lt => "<",
                BinaryOp::Le => "<=",
                BinaryOp::Gt => ">",
                BinaryOp::Ge => ">=",
                BinaryOp::And => "and",
                BinaryOp::Or => "or",
                BinaryOp::Implies => "->",
            };
            write_expr(out, lhs, ExprSlot::left(lp));
            let _ = write!(out, " {} ", sym);
            write_expr(out, rhs, slot.right(rp));
        }
        ExprKind::Quant { is_forall, var_name, res_name, body, .. } => {
            let kw = if *is_forall { "forall" } else { "exists" };
            let _ = write!(out, "{} {}: {} => ", kw, var_name, res_name);
            write_expr(out, body, ExprSlot::WHOLE);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A stand-in for the solver: rules contradict when they include one of `conflicts`.
    fn contradicts_if_any<'c>(conflicts: &[&[usize]], checks: &'c Cell<usize>) -> impl Fn(&[usize]) -> Option<bool> + 'c {
        let conflicts: Vec<Vec<usize>> = conflicts.iter().map(|c| c.to_vec()).collect();
        move |rules: &[usize]| {
            checks.set(checks.get() + 1);
            Some(conflicts.iter().any(|c| c.iter().all(|r| rules.contains(r))))
        }
    }

    #[test]
    fn core_is_minimal_and_found_with_few_checks() {
        let checks = Cell::new(0);
        // 300 rules; rule 300 contradicts rule 0 (like `Q1` and `Z1` of a large spec).
        let core = minimal_contradiction_core(&contradicts_if_any(&[&[0, 300]], &checks), 300);
        assert_eq!(core, Some(vec![0, 300]));
        // One check per rule (the former deletion loop) would be 300.
        assert!(checks.get() < 40, "{} checks", checks.get());
    }

    #[test]
    fn core_ignores_interleaved_unrelated_rules() {
        let checks = Cell::new(0);
        // Rules 0, 3 and 7 contradict; the others are unrelated.
        let core = minimal_contradiction_core(&contradicts_if_any(&[&[0, 3, 7]], &checks), 7);
        assert_eq!(core, Some(vec![0, 3, 7]));
        // With two cores, the one preferring earlier rules: {1, 5} over {4, 5}.
        let core = minimal_contradiction_core(&contradicts_if_any(&[&[4, 5], &[1, 5]], &checks), 5);
        assert_eq!(core, Some(vec![1, 5]));
    }

    #[test]
    fn exhausted_budget_gives_no_core() {
        assert_eq!(minimal_contradiction_core(&|_: &[usize]| None, 10), None);
    }

    #[test]
    fn render_bspec_preserves_imports_order_subsystems_neg_parens_and_serialized() {
        let src = r#"import "common.bspec"

subsystem Payments
layer base

resource Item {
    states { Open }
    initial Open
    n : int
}

subsystem Payments
layer base

rule NegForms {
    forall i: Item => -(5) + -(-5) + -(-i.n) == i.n - 5
}

action Pay.First(i: Item) {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok
}

action Unowned(i: Item) {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok
}

system Pay

action Second(i: Item) serialized("self:Pay.Second") {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok
}

action Third(i: Item) serialized {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok
}

subsystem Detached
"#;
        let mut spec = Spec::default();
        crate::parser::parse_into_spec("rt.bspec", src, &mut spec).expect("parses");
        let rendered = render_bspec(&spec);

        assert!(rendered.contains("import \"common.bspec\""), "{rendered}");
        assert_eq!(rendered.matches("subsystem Payments").count(), 1, "{rendered}");
        assert!(rendered.contains("subsystem Detached"), "{rendered}");
        assert!(rendered.contains("-(5) + -(-5) + -(-i.n)"), "{rendered}");
        // Exact action order: `Pay.First` before `Unowned`, then `Second`, then `Third`.
        let p_first = rendered.find("action Pay.First").unwrap();
        let p_unowned = rendered.find("action Unowned").unwrap();
        let p_second = rendered.find("action Second").unwrap();
        let p_third = rendered.find("action Third").unwrap();
        assert!(p_first < p_unowned && p_unowned < p_second && p_second < p_third, "{rendered}");
        // `system Pay` is emitted once for `Second` & `Third` rather than spammed per action.
        assert_eq!(rendered.matches("\nsystem Pay\n").count(), 1, "{rendered}");
        // Explicit `serialized("self:Pay.Second")` on unqualified `Second` is kept verbatim,
        // while bare `serialized` on `Third` stays bare.
        assert!(rendered.contains("action Second(i: Item) serialized(\"self:Pay.Second\")"), "{rendered}");
        assert!(rendered.contains("action Third(i: Item) serialized {"), "{rendered}");

        let mut reparsed = Spec::default();
        crate::parser::parse_into_spec("rt2.bspec", &rendered, &mut reparsed).expect("re-parses");
        assert_eq!(reparsed.imports, vec!["common.bspec".to_string()]);
        assert_eq!(
            reparsed.actions.iter().map(|a| a.name.as_str()).collect::<Vec<_>>(),
            vec!["Pay.First", "Unowned", "Second", "Third"]
        );
        assert!(reparsed.subsystems.iter().any(|s| s.name == "Detached" && s.layer_idx.is_none()));
    }

    #[test]
    fn view_index_tracks_event_primary_resource_past_scalar_leading_param() {
        let src = r#"
resource Order {
    states { Open, Closed }
    initial Open
}
event OrderClosed(idem: key, ord: Order) idempotent by(idem) {
    on Open {
        ord.state = Closed
    }
    on Closed
}
"#;
        let mut spec = Spec::default();
        crate::parser::parse_into_spec("ev.bspec", src, &mut spec).unwrap();
        crate::layers::resolve_layers("ev.bspec", &mut spec, None).unwrap();
        crate::sema::sema_check("ev.bspec", &mut spec).unwrap();
        let idx = ViewIndex::new(&spec);
        assert!(!idx.writers_of(0, "state").is_empty(), "OrderClosed must be recorded as state writer");
    }

    #[test]
    fn render_bspec_sanitizes_control_characters_in_string_literals() {
        let mut spec = Spec::default();
        crate::parser::parse_into_spec(
            "ctrl.bspec",
            "subsystem S\nlayer base\naction Ping() {\n    on ResourceUnavailable\n    on Timeout\n    on Ok {\n        tx \"lbl\" {\n        }\n    }\n}\n",
            &mut spec,
        )
        .unwrap();
        spec.imports.push("bad\t\x00\x1f\x7f\"name.bspec".to_string());
        if let StmtKind::Tx { ref mut label, .. } = spec.actions[0].branches[2].body[0].kind {
            *label = Some("tx\x07\tdel\x7f".to_string());
        }
        let rendered = render_bspec(&spec);
        assert!(rendered.contains("import \"bad?????name.bspec\""), "{rendered}");
        assert!(rendered.contains("tx \"tx??del?\""), "{rendered}");

        let mut reparsed = Spec::default();
        crate::parser::parse_into_spec("ctrl_reparsed.bspec", &rendered, &mut reparsed)
            .expect("sanitized output must lex and parse cleanly");
    }
}
