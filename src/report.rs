//! Output of `bspec-rs check`: one report per verified layer view, as text or JSON.
//!
//! A multi-leaf spec is verified once per leaf view, and every view contains the shared
//! ancestor layers, so a finding an ancestor causes is found by every view. Each distinct
//! finding (same kind, source location, subject and message, caused by the same source
//! declarations: see `finding_context`) is printed and counted once, in the first view that
//! finds it.

use crate::ast::{Expr, ExprKind, ParamDecl, SrcLoc, Spec, Stmt, StmtKind, ValueType};
use crate::verify::{json_escape_str, verify_spec_collect_until, VerifyFinding, VerifyOptions};
use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};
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
    /// Per resource, the flows (actions and events, with their refinements) that may change
    /// the state of its rows: they decide which states are reachable for liveness.
    state_writers: HashMap<usize, Vec<SrcLoc>>,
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
        let state_writers = state_writers(spec, &actions);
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
            state_writers,
        }
    }

    fn decl_id(&self, loc: SrcLoc) -> DeclId<'s> {
        decl_id(self.spec, loc)
    }
}

/// Per resource index, where the flows that may change the state of its rows are declared and
/// refined (see `resources_whose_state_is_written`).
fn state_writers(spec: &Spec, actions: &HashMap<&str, usize>) -> HashMap<usize, Vec<SrcLoc>> {
    let mut writers: HashMap<usize, Vec<SrcLoc>> = HashMap::new();
    for act in &spec.actions {
        let bodies: Vec<&[Stmt]> = act.branches.iter().map(|b| b.body.as_slice()).collect();
        for r in resources_whose_state_is_written(spec, actions, &act.params, &bodies) {
            let entry = writers.entry(r).or_default();
            entry.push(act.loc);
            entry.extend(&act.refined_at);
        }
    }
    for ev in &spec.events {
        let bodies: Vec<&[Stmt]> = ev.handlers.iter().map(|h| h.body.as_slice()).collect();
        let mut written = resources_whose_state_is_written(spec, actions, &ev.params, &bodies);
        // A handler is dispatched on (and moves) its event's primary row, the first parameter.
        if let Some(ValueType::Resource { res_idx: Some(r), .. }) = ev.params.first().map(|p| &p.ty) {
            written.push(*r);
        }
        written.sort_unstable();
        written.dedup();
        for r in written {
            writers.entry(r).or_default().push(ev.loc);
        }
    }
    writers
}

/// The resources whose rows' state one flow may change: it assigns `x.state` (or creates /
/// upserts with a `state`) for a row `x` of that resource. Rows are told apart by binding
/// name, which is unique within a flow.
fn resources_whose_state_is_written(spec: &Spec, actions: &HashMap<&str, usize>, params: &[ParamDecl], bodies: &[&[Stmt]]) -> Vec<usize> {
    let resource_named = |name: &str| spec.resources.iter().position(|r| r.name == name);
    let mut row_types: HashMap<&str, usize> = HashMap::new();
    for p in params {
        if let ValueType::Resource { res_idx: Some(r), .. } = p.ty {
            row_types.insert(&p._name, r);
        }
    }
    let mut written: Vec<usize> = Vec::new();
    for body in bodies {
        for_each_stmt(body, &mut |stmt| match &stmt.kind {
            StmtKind::Create { var_name, res_name, fields } | StmtKind::Upsert { var_name, res_name, fields } => {
                if let Some(r) = resource_named(res_name) {
                    if let Some(v) = var_name {
                        row_types.insert(v, r);
                    }
                    if fields.iter().any(|(f, _)| f == "state") {
                        written.push(r);
                    }
                }
            }
            StmtKind::Query { var_name: Some(v), res_name, .. } | StmtKind::ForQuery { var_name: v, res_name, .. } => {
                if let Some(r) = resource_named(res_name) {
                    row_types.insert(v, r);
                }
            }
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
                if let (true, Some(&r)) = (field_name == "state", row_types.get(target_name.as_str())) {
                    written.push(r);
                }
            }
        });
    }
    written.sort_unstable();
    written.dedup();
    written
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

/// The context of one finding, collected as declaration locations.
struct ContextBuilder<'i, 's> {
    index: &'i ViewIndex<'s>,
    context: Vec<DeclId<'s>>,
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
    /// view, its system's lines, the resources of its parameters (their states decide which
    /// outcomes a flow must handle), and, transitively, the actions it calls and events it
    /// spawns. A liveness
    /// property also depends on every flow that may change its resource's state.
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
                self.add_param_resources(&act.params);
                pending.extend(act.calls.iter().map(String::as_str));
                pending.extend(act.branches.iter().flat_map(|b| b.spawns.iter().map(String::as_str)));
            }
            if let Some(&e) = index.events.get(name) {
                let ev = &spec.events[e];
                self.add(ev.loc);
                self.add_owner_system(ev.system_idx);
                self.add_param_resources(&ev.params);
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
                    for &loc in index.state_writers.get(&r).into_iter().flatten() {
                        self.add(loc);
                    }
                }
            }
        }
    }

    fn add_resource(&mut self, res_idx: usize) {
        let r = &self.index.spec.resources[res_idx];
        self.add(r.loc);
        r.refined_at.iter().for_each(|&loc| self.add(loc));
    }

    fn add_param_resources(&mut self, params: &[ParamDecl]) {
        for p in params {
            if let ValueType::Resource { res_idx: Some(r), .. } = p.ty {
                self.add_resource(r);
            }
        }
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
fn finding_context<'s>(index: &ViewIndex<'s>, finding: &'s VerifyFinding, cores: &mut ContradictionCores<'s>, view_idx: usize) -> Vec<DeclId<'s>> {
    let spec = index.spec;
    let mut ctx = ContextBuilder { index, context: Vec::new() };
    ctx.add_subject(&finding.subject);
    ctx.add_permissions_of(&finding.subject);
    match finding.kind.as_str() {
        "RULE_CONTRADICTION" => {
            let blamed = rule_names_in_message(&finding.message)
                .next()
                .and_then(|name| index.rules.get(name))
                .and_then(|idxs| idxs.first().copied());
            let core = match blamed {
                Some(blamed) => cores.core(spec, blamed),
                // No rule is blamed: the whole rule set is contradictory.
                None => Some((0..spec.rules.len()).collect()),
            };
            match core {
                Some(rules) => rules.into_iter().for_each(|r| ctx.add_rule(r)),
                // The core could not be computed in time: keep the finding to this view.
                None => ctx.context.push((UNDECIDED_CORE, view_idx, 0)),
            }
            return ctx.finish();
        }
        // Whether a permission is satisfiable depends on the rules and the action's permissions.
        "DEAD_PERMISSION" => (0..spec.rules.len()).for_each(|r| ctx.add_rule(r)),
        "CONFUSED_DEPUTY" => ctx.add_relations(),
        _ => {}
    }
    for name in finding.rule.as_deref().into_iter().chain(rule_names_in_message(&finding.message)) {
        for &r in index.rules.get(name).into_iter().flatten() {
            ctx.add_rule(r);
        }
    }
    ctx.finish()
}

/// Stands in for a contradiction core that could not be computed within its budget; paired
/// with the view's index, it makes the finding that view's own.
const UNDECIDED_CORE: &str = "<contradiction core not computed>";

/// How long all `contradiction_core` computations of one `check` may take together. Past it,
/// contradictions are reported per view instead of merged (more output, never a wrong merge).
const CONTRADICTION_CORE_BUDGET: Duration = Duration::from_secs(3);

/// Minimal contradiction cores, computed once per distinct rule list: leaf views share their
/// ancestors' rules, so the same contradiction is usually blamed on the same rule declarations.
struct ContradictionCores<'s> {
    /// By the declarations of the rules up to (and including) the blamed one; `None` if the
    /// budget ran out.
    cache: HashMap<Vec<DeclId<'s>>, Option<Vec<DeclId<'s>>>>,
    deadline: Option<Instant>,
}

impl<'s> ContradictionCores<'s> {
    fn new() -> Self {
        ContradictionCores { cache: HashMap::new(), deadline: None }
    }

    /// The indexes (into `spec.rules`) of a minimal contradiction core blamed on rule `blamed`
    /// (see `minimal_contradiction_core`), or `None` when the budget is used up.
    fn core(&mut self, spec: &'s Spec, blamed: usize) -> Option<Vec<usize>> {
        let rule_ids: Vec<DeclId<'s>> = spec.rules[..=blamed].iter().map(|r| decl_id(spec, r.loc)).collect();
        if !self.cache.contains_key(&rule_ids) {
            let deadline = *self.deadline.get_or_insert_with(|| Instant::now() + CONTRADICTION_CORE_BUDGET);
            let checker = RuleChecker::new(spec, deadline);
            let core = minimal_contradiction_core(&|rules| checker.contradict(rules), blamed)
                .map(|core| core.into_iter().map(|r| rule_ids[r]).collect());
            self.cache.insert(rule_ids.clone(), core);
        }
        let core = self.cache[&rule_ids].as_ref()?;
        // Map the cached declarations back to this view's rule indexes.
        Some(core.iter().filter_map(|id| rule_ids.iter().position(|r| r == id)).collect())
    }
}

/// Checks whether subsets of one view's rules contradict, on a copy of the view without its
/// flows (they play no part in whether the rules can hold together).
struct RuleChecker<'s> {
    spec: &'s Spec,
    rules_only: std::cell::RefCell<Spec>,
    deadline: Instant,
}

impl<'s> RuleChecker<'s> {
    fn new(spec: &'s Spec, deadline: Instant) -> Self {
        let rules_only = Spec {
            source_files: spec.source_files.clone(),
            subsystems: spec.subsystems.clone(),
            systems: spec.systems.clone(),
            layers: spec.layers.clone(),
            groups: spec.groups.clone(),
            group_closure: spec.group_closure.clone(),
            resources: spec.resources.clone(),
            relations: spec.relations.clone(),
            ..Spec::default()
        };
        RuleChecker { spec, rules_only: std::cell::RefCell::new(rules_only), deadline }
    }

    /// Whether the rules `rule_idxs` alone are contradictory: `Some(false)` also when the
    /// check was undecided (which keeps rules in the core: more context, never a wrong merge);
    /// `None` when the budget ran out.
    fn contradict(&self, rule_idxs: &[usize]) -> Option<bool> {
        if Instant::now() >= self.deadline {
            return None;
        }
        let mut rules_only = self.rules_only.borrow_mut();
        rules_only.rules = rule_idxs.iter().map(|&r| self.spec.rules[r].clone()).collect();
        // TODO(verify API): a public "are these rules satisfiable" query would avoid running
        // the verifier's other (here empty) checks and its culprit search.
        let opts = VerifyOptions { scope: 3, json_mode: false };
        let (findings, complete) = verify_spec_collect_until(&rules_only, opts, self.deadline);
        if !complete {
            return None;
        }
        Some(findings.iter().any(|f| f.kind == "RULE_CONTRADICTION"))
    }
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

fn dedupe_views<'v, 'a>(views: &'v [ViewResult<'a>]) -> Vec<DedupedView<'v, 'a>> {
    // Contexts only matter when there is another view to compare with; computing one may
    // re-check rule subsets (`ContradictionCores`).
    let several_views = views.len() > 1;
    let mut cores = ContradictionCores::new();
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
    let deduped = dedupe_views(views);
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
    use std::cell::Cell;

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
