//! Where the action and event references of the stored spec point.
//!
//! A reference (`call F`, `calls`/`spawns` lists, `spawn E`, `permission P on F`, `refine
//! action F`, `delegate ... { event E }`) means what it means in the layer that wrote it, not
//! in whatever view shows it (see `layers::MemberReferences`): a leaf's unowned `F` never
//! captures the base layer's `calls F` that meant `Vendor.F`. The studio needs that meaning
//! twice:
//! - the state JSON carries each declaration's resolved targets (`"resolved"`), so the UI's
//!   graphs draw the edges layer resolution sees instead of guessing from names;
//! - deleting an action or event that a reference still points at is refused (409) with the
//!   list of referrers, instead of leaving every view that sees them with semantic errors.
//!
//! Each layer's rendering is parsed on its own, so a layer that does not parse only loses its
//! own resolved references. Parsed declarations are matched to their rows by position (see
//! `Db::rendered_declaration_ids`).

use std::collections::HashMap;

use crate::ast::{DelegateItem, LayerDecl, Spec, SrcLoc, Stmt, StmtKind};
use crate::db::{self, Db, RenderedDeclarationIds};
use crate::layers::MemberReferences;
use crate::verify::json_escape_str;

use super::structure::RenderedLayers;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberKind {
    Action,
    Event,
}

/// The resolved targets of one action, `refine action` or event row. Names are canonical
/// (`Pay.F`); a reference that does not resolve in its layer is left out.
#[derive(Default)]
struct DeclarationTargets {
    /// The declaration's canonical name; for a `refine action`, the refined action's (`None`
    /// if it names no action its layer sees).
    name: Option<String>,
    /// The header `calls` list.
    calls: Vec<String>,
    /// Per branch (of an action) or state handler (of an event), in stored order.
    outcomes: Vec<OutcomeTargets>,
}

/// What one branch or state handler calls and spawns: its header lists and its body's
/// `call`/`spawn` statements.
#[derive(Default)]
struct OutcomeTargets {
    calls: Vec<String>,
    spawns: Vec<String>,
}

/// One resolved reference, for the delete check.
struct Reference {
    kind: MemberKind,
    target: String,
    written_in: usize,
    /// The action (or refinement) or event row whose declaration contains the reference.
    made_by: Option<(MemberKind, i64)>,
    /// How the refusal names it, e.g. `call in action Cli.Caller (layer leaf)`.
    description: String,
}

/// A declared (not refining) action or event row.
struct Declaration {
    kind: MemberKind,
    row: i64,
    layer: usize,
    name: String,
}

pub struct SpecReferences {
    actions: HashMap<i64, DeclarationTargets>,
    events: HashMap<i64, DeclarationTargets>,
    permissions: HashMap<i64, Option<String>>,
    references: Vec<Reference>,
    declarations: Vec<Declaration>,
    resolver: MemberReferences,
}

/// One layer's parsed rendering with the ids of the rows it was rendered from.
struct ParsedLayer {
    index: usize,
    name: String,
    spec: Spec,
    ids: RenderedDeclarationIds,
}

impl ParsedLayer {
    /// `None` if the rendering does not parse, or (never expected) parses to other
    /// declarations than the rows: matching them by position would then be wrong.
    fn read(db: &Db, rendered: &RenderedLayers, index: usize) -> Result<Option<Self>, String> {
        let layer = &rendered.layers[index];
        let Ok(spec) = db::parse_source("db.bspec", &rendered.sources[index]) else { return Ok(None) };
        let ids = db.rendered_declaration_ids(layer.id)?;
        let matches_rows = spec.actions.len() == ids.actions.len()
            && spec.refine_actions.len() == ids.refinements.len()
            && spec.events.len() == ids.events.len()
            && spec.permissions.len() == ids.permissions.len();
        Ok(matches_rows.then(|| ParsedLayer { index, name: layer.name.clone(), spec, ids }))
    }

    /// The canonical name of a declaration: `F` after `system Pay` is `Pay.F`.
    fn canonical_name(&self, name: &str, system_idx: Option<usize>) -> String {
        match system_idx.and_then(|i| self.spec.systems.get(i)) {
            Some(system) if !name.contains('.') => format!("{}.{}", system.name, name),
            _ => name.to_string(),
        }
    }
}

/// The system part of a canonical member name (`Pay` of `Pay.F`).
fn system_of(name: &str) -> Option<&str> {
    name.split_once('.').map(|(system, _)| system)
}

impl SpecReferences {
    pub fn read(db: &Db, rendered: &RenderedLayers) -> Result<Self, String> {
        let mut parsed = Vec::new();
        for index in 0..rendered.layers.len() {
            parsed.extend(ParsedLayer::read(db, rendered, index)?);
        }
        let mut declarations = Vec::new();
        for layer in &parsed {
            for (action, &row) in layer.spec.actions.iter().zip(&layer.ids.actions) {
                let name = layer.canonical_name(&action.name, action.system_idx);
                declarations.push(Declaration { kind: MemberKind::Action, row, layer: layer.index, name });
            }
            for (event, &row) in layer.spec.events.iter().zip(&layer.ids.events) {
                let name = layer.canonical_name(&event.name, event.system_idx);
                declarations.push(Declaration { kind: MemberKind::Event, row, layer: layer.index, name });
            }
        }
        let names_of = |kind: MemberKind| {
            declarations.iter().filter(move |d| d.kind == kind).map(|d| (d.layer, d.name.as_str()))
        };
        let resolver = MemberReferences::new(&layer_tree(rendered), names_of(MemberKind::Action), names_of(MemberKind::Event));
        let mut references = SpecReferences {
            actions: HashMap::new(),
            events: HashMap::new(),
            permissions: HashMap::new(),
            references: Vec::new(),
            declarations: Vec::new(),
            resolver,
        };
        for layer in &parsed {
            references.resolve_layer(layer);
        }
        references.declarations = declarations;
        Ok(references)
    }

    fn resolve_layer(&mut self, layer: &ParsedLayer) {
        let in_layer = |owner: String| format!("{} (layer {})", owner, layer.name);
        for (action, &row) in layer.spec.actions.iter().zip(&layer.ids.actions) {
            let name = layer.canonical_name(&action.name, action.system_idx);
            let mut writer = self.writer(layer.index, (MemberKind::Action, row), system_of(&name), in_layer(format!("action {}", name)));
            let targets = writer.declaration(Some(name.clone()), &action.calls, action.branches.iter().map(|b| (&b.spawns[..], &[][..], &b.body[..])));
            self.actions.insert(row, targets);
        }
        for (refinement, &row) in layer.spec.refine_actions.iter().zip(&layer.ids.refinements) {
            let refined = self.resolver.action(layer.index, None, &refinement.name);
            let owner = in_layer(format!("refine action {}", refined.as_deref().unwrap_or(&refinement.name)));
            let mut writer = self.writer(layer.index, (MemberKind::Action, row), refined.as_deref().and_then(system_of), owner.clone());
            if let Some(refined) = &refined {
                writer.record(MemberKind::Action, refined.clone(), owner);
            }
            let targets = writer.declaration(refined.clone(), &refinement.calls, refinement.branches.iter().map(|b| (&b.spawns[..], &[][..], &b.body[..])));
            self.actions.insert(row, targets);
        }
        for (event, &row) in layer.spec.events.iter().zip(&layer.ids.events) {
            let name = layer.canonical_name(&event.name, event.system_idx);
            let mut writer = self.writer(layer.index, (MemberKind::Event, row), system_of(&name), in_layer(format!("event {}", name)));
            let targets = writer.declaration(Some(name.clone()), &event.calls, event.handlers.iter().map(|h| (&h.spawns[..], &h.calls[..], &h.body[..])));
            self.events.insert(row, targets);
        }
        for (permission, &row) in layer.spec.permissions.iter().zip(&layer.ids.permissions) {
            let target = self.resolver.action(layer.index, None, &permission.action_name);
            if let Some(target) = &target {
                self.references.push(Reference {
                    kind: MemberKind::Action,
                    target: target.clone(),
                    written_in: layer.index,
                    made_by: None,
                    description: format!("permission {} (layer {})", permission.name, layer.name),
                });
            }
            self.permissions.insert(row, target);
        }
        for delegation in &layer.spec.delegates {
            for item in &delegation.items {
                let (kind, target) = match item {
                    DelegateItem::ActionCategories { action_name, .. } => {
                        (MemberKind::Action, self.resolver.action(layer.index, None, action_name))
                    }
                    DelegateItem::Event { event_name, .. } => (MemberKind::Event, self.resolver.event(layer.index, None, event_name)),
                    DelegateItem::State { .. } => continue,
                };
                if let Some(target) = target {
                    let description = format!("delegation to {} (layer {})", delegation.target_layer_name, layer.name);
                    self.references.push(Reference { kind, target, written_in: layer.index, made_by: None, description });
                }
            }
        }
    }

    fn writer(&mut self, layer: usize, made_by: (MemberKind, i64), system: Option<&str>, owner: String) -> ReferenceWriter<'_> {
        ReferenceWriter {
            resolver: &self.resolver,
            references: &mut self.references,
            layer,
            made_by,
            system: system.map(str::to_string),
            owner,
        }
    }

    /// Where the references that would be left pointing at nothing if the action (or event)
    /// row `row` were deleted are written, e.g. `call in action Cli.Caller (layer leaf)`.
    /// Its own references do not count, nor references that another declaration of the same
    /// name would still answer. Nothing names a `refine action` row, so it has none.
    pub fn referrers_of(&self, kind: MemberKind, row: i64) -> Vec<String> {
        let Some(deleted) = self.declarations.iter().find(|d| d.kind == kind && d.row == row) else { return Vec::new() };
        let still_answered = |written_in: usize| {
            self.declarations.iter().any(|other| {
                other.kind == kind && other.row != row && other.name == deleted.name && self.resolver.sees(written_in, other.layer)
            })
        };
        let mut referrers: Vec<String> = Vec::new();
        for reference in &self.references {
            let dangles = reference.kind == kind
                && reference.target == deleted.name
                && reference.made_by != Some((kind, row))
                && self.resolver.sees(reference.written_in, deleted.layer)
                && !still_answered(reference.written_in);
            if dangles && !referrers.contains(&reference.description) {
                referrers.push(reference.description.clone());
            }
        }
        referrers
    }

    /// The canonical name of a declared action or event row.
    pub fn declared_name(&self, kind: MemberKind, row: i64) -> Option<&str> {
        self.declarations.iter().find(|d| d.kind == kind && d.row == row).map(|d| d.name.as_str())
    }

    /// The `"resolved"` member of an action or event row's JSON object: `null` when its
    /// layer's rendering could not be resolved.
    pub fn declaration_json(&self, kind: MemberKind, row: i64) -> String {
        let targets = match kind {
            MemberKind::Action => self.actions.get(&row),
            MemberKind::Event => self.events.get(&row),
        };
        let Some(targets) = targets else { return "\"resolved\":null".to_string() };
        format!(
            "\"resolved\":{{\"canonical_name\":{},\"calls\":{}}}",
            targets.name.as_deref().map_or_else(|| "null".to_string(), json_escape_str),
            json_names(&targets.calls)
        )
    }

    /// The `"resolved"` member of the `index`-th branch (or state handler) of a row.
    pub fn outcome_json(&self, kind: MemberKind, row: i64, index: usize) -> String {
        let targets = match kind {
            MemberKind::Action => self.actions.get(&row),
            MemberKind::Event => self.events.get(&row),
        };
        match targets.and_then(|t| t.outcomes.get(index)) {
            Some(outcome) => format!("\"resolved\":{{\"calls\":{},\"spawns\":{}}}", json_names(&outcome.calls), json_names(&outcome.spawns)),
            None => "\"resolved\":null".to_string(),
        }
    }

    /// The `"resolved_action"` member of a permission row's JSON object.
    pub fn permission_json(&self, row: i64) -> String {
        let target = self.permissions.get(&row).and_then(Option::as_deref);
        format!("\"resolved_action\":{}", target.map_or_else(|| "null".to_string(), json_escape_str))
    }
}

/// The layers as `layers::MemberReferences` needs them: parent links by position. A parent
/// that is not stored (a broken spec) makes the layer a root.
fn layer_tree(rendered: &RenderedLayers) -> Vec<LayerDecl> {
    let position: HashMap<&str, usize> = rendered.layers.iter().enumerate().map(|(i, l)| (l.name.as_str(), i)).collect();
    rendered
        .layers
        .iter()
        .map(|l| LayerDecl {
            name: l.name.clone(),
            parent_name: l.parent_name.clone(),
            parent_idx: l.parent_name.as_deref().and_then(|p| position.get(p).copied()),
            loc: SrcLoc { line: 0, col: 0, file: 0 },
            is_implicit: false,
        })
        .collect()
}

fn json_names(names: &[String]) -> String {
    let items: Vec<String> = names.iter().map(|n| json_escape_str(n)).collect();
    format!("[{}]", items.join(","))
}

/// Resolves the references of one declaration (written in `layer`, inside a declaration of
/// `system`) and records each for the delete check.
struct ReferenceWriter<'a> {
    resolver: &'a MemberReferences,
    references: &'a mut Vec<Reference>,
    layer: usize,
    made_by: (MemberKind, i64),
    system: Option<String>,
    /// The declaration, as the refusal names it.
    owner: String,
}

impl ReferenceWriter<'_> {
    fn record(&mut self, kind: MemberKind, target: String, description: String) {
        self.references.push(Reference { kind, target, written_in: self.layer, made_by: Some(self.made_by), description });
    }

    /// Resolves `name`; records it as a `what` (e.g. `call`) of the declaration.
    fn resolve(&mut self, kind: MemberKind, name: &str, what: &str) -> Option<String> {
        let system = self.system.as_deref();
        let target = match kind {
            MemberKind::Action => self.resolver.action(self.layer, system, name),
            MemberKind::Event => self.resolver.event(self.layer, system, name),
        }?;
        let description = format!("{} in {}", what, self.owner);
        self.record(kind, target.clone(), description);
        Some(target)
    }

    /// Resolves each name of a list, keeping each target once (`calls Core.Send, Send` is one
    /// call, as in layer resolution).
    fn resolve_all<'n>(&mut self, kind: MemberKind, names: impl IntoIterator<Item = &'n String>, what: &str, into: &mut Vec<String>) {
        for name in names {
            if let Some(target) = self.resolve(kind, name, what) {
                if !into.contains(&target) {
                    into.push(target);
                }
            }
        }
    }

    /// The targets of a declaration named `name` with header `calls` and outcomes given as
    /// (header spawns, header calls, body).
    fn declaration<'d>(
        &mut self,
        name: Option<String>,
        calls: &[String],
        outcomes: impl Iterator<Item = (&'d [String], &'d [String], &'d [Stmt])>,
    ) -> DeclarationTargets {
        let mut targets = DeclarationTargets { name, ..DeclarationTargets::default() };
        let mut header_calls = Vec::new();
        self.resolve_all(MemberKind::Action, calls, "header calls", &mut header_calls);
        targets.calls = header_calls;
        for (spawns, outcome_calls, body) in outcomes {
            let mut outcome = OutcomeTargets::default();
            self.resolve_all(MemberKind::Action, outcome_calls, "header calls", &mut outcome.calls);
            self.resolve_all(MemberKind::Event, spawns, "header spawns", &mut outcome.spawns);
            let (body_calls, body_spawns) = calls_and_spawns(body);
            self.resolve_all(MemberKind::Action, &body_calls, "call", &mut outcome.calls);
            self.resolve_all(MemberKind::Event, &body_spawns, "spawn", &mut outcome.spawns);
            targets.outcomes.push(outcome);
        }
        targets
    }
}

/// The callees and spawned events of the `call`/`spawn` statements of `body`, nested ones
/// included, as written.
fn calls_and_spawns(body: &[Stmt]) -> (Vec<String>, Vec<String>) {
    fn walk(body: &[Stmt], calls: &mut Vec<String>, spawns: &mut Vec<String>) {
        for stmt in body {
            match &stmt.kind {
                StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => calls.push(callee.clone()),
                StmtKind::Spawn { event_name, .. } => spawns.push(event_name.clone()),
                StmtKind::If { then_body, else_body, .. } => {
                    walk(then_body, calls, spawns);
                    walk(else_body, calls, spawns);
                }
                StmtKind::Tx { body, .. } | StmtKind::ForQuery { body, .. } => walk(body, calls, spawns),
                _ => {}
            }
        }
    }
    let (mut calls, mut spawns) = (Vec::new(), Vec::new());
    walk(body, &mut calls, &mut spawns);
    (calls, spawns)
}
