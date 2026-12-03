//! Output of `bspec-rs check`: one report per verified layer view, as text or JSON.
//!
//! A multi-leaf spec is verified once per leaf view, and every view contains the shared
//! ancestor layers, so a finding an ancestor causes is found by every view. Each distinct
//! finding (same kind, source location, subject and message, caused by the same source
//! declarations: see `finding_context`) is printed and counted once, in the first view that
//! finds it.

use crate::ast::{Expr, ExprKind, ParamDecl, SrcLoc, Spec, Stmt, StmtKind, ValueType};
use crate::verify::{json_escape_str, permission_dead_under, rules_satisfiable, VerifyFinding};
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
            // A handler is dispatched on (and moves) its event's primary row, the first parameter.
            if let Some(ValueType::Resource { res_idx: Some(r), .. }) = ev.params.first().map(|p| &p.ty) {
                rows.written_cells.push((*r, "state"));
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
                row_types.insert(&p._name, r);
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
                Some(rules_satisfiable(spec, rules, None) == Some(false))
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
/// quietly with `status` instead of panicking on the broken pipe.
pub fn write_stdout_or_exit(text: &str, status: i32) {
    let mut stdout = std::io::stdout().lock();
    if stdout.write_all(text.as_bytes()).and_then(|_| stdout.flush()).is_err() {
        std::process::exit(status);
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
}
