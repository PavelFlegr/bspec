//! SQLite persistence layer: spec import, validation of layer views, and re-exports of
//! FFI, schema/migration, seeding, and `.bspec` rendering submodules.

use crate::ast::*;

mod ffi;
mod render;
mod schema;
mod seed;
mod stored_copy;

pub use ffi::{BindVal, Db};
pub use render::{LayerRow, RenderedDeclarationIds};

/// Upper bound on layers per spec. Every layer view re-parses the whole spec, so the
/// cost of verifying grows with the square of the layer count.
pub const MAX_LAYERS: usize = 64;

impl Db {
    pub fn layer_count(&self) -> Result<usize, String> {
        Ok(self.query("SELECT COUNT(*) FROM layers", &[], |r| r.int(0))?[0] as usize)
    }

    /// Like `replace_from_spec`, but `accept` runs inside the transaction (it sees the new
    /// contents) and an error from it rolls the replacement back.
    pub fn replace_from_spec_if(
        &self,
        spec: &Spec,
        accept: impl FnOnce() -> Result<(), String>,
    ) -> Result<(), String> {
        self.in_transaction(|| {
            self.replace_from_spec_inner(spec)?;
            accept()
        })
    }

    /// Imports a parsed spec, replacing all data, but only if it is valid and stored exactly:
    /// every layer view of the input must pass layer resolution and sema (`parse_fresh`
    /// re-parses the same input), and the stored copy, rendered and parsed back, must have
    /// the same syntax tree as the input (see `stored_copy`). Storing an invalid spec would
    /// silently "fix" it (e.g. drop a `map` of a typo), and a stored copy that differs would
    /// silently change what is verified. Since the copy equals the input, it needs no second
    /// sema pass.
    pub fn import_checked(
        &self,
        label: &str,
        spec: &Spec,
        parse_fresh: impl Fn() -> Result<Spec, String>,
    ) -> Result<(), String> {
        check_layer_count(spec)?;
        check_layer_views(label, parse_fresh, ViewCheck::Semantics).map_err(|e| format!("spec rejected: {}", e))?;
        self.store_exactly(spec)
    }

    /// Replaces all data with `spec`, but only if the stored copy, rendered and parsed back,
    /// says exactly what `spec` says (see `stored_copy`). The caller has checked the spec.
    pub fn store_exactly(&self, spec: &Spec) -> Result<(), String> {
        self.replace_from_spec_if(spec, || {
            let stored = parse_source("stored.bspec", &self.render_all_bspec()?)
                .map_err(|e| format!("internal error: the stored spec no longer parses: {}", e))?;
            match stored_copy::first_difference(spec, &stored) {
                None => Ok(()),
                Some(difference) => Err(format!("spec rejected: the database cannot store it exactly: {}", difference)),
            }
        })
    }

    fn replace_from_spec_inner(&self, spec: &Spec) -> Result<(), String> {
        use render::{format_expr, format_param_type, format_params, format_stmts, format_value_type};

        self.exec("DELETE FROM layers;")?;

        let subsystems = layer_subsystems(spec)?;
        let mut layer_ids: Vec<i64> = Vec::new();
        if spec.layers.is_empty() {
            let lid = self.execute(
                "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES ('default', NULL, ?, 0)",
                &[BindVal::Text(&subsystems[0])],
            )?;
            layer_ids.push(lid);
        } else {
            for (i, l) in spec.layers.iter().enumerate() {
                let lid = self.execute(
                    "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES (?, ?, ?, ?)",
                    &[
                        BindVal::Text(&l.name),
                        BindVal::OptText(l.parent_name.as_deref()),
                        BindVal::Text(&subsystems[i]),
                        BindVal::Int(i as i64),
                    ],
                )?;
                layer_ids.push(lid);
            }
        }
        let lid_for = |idx: usize| -> i64 { layer_ids.get(idx).copied().unwrap_or(layer_ids[0]) };

        for sys in &spec.systems {
            let gcsv = sys.groups.join(", ");
            self.execute(
                "INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, ?, ?)",
                &[BindVal::Int(lid_for(sys.layer_idx)), BindVal::Text(&sys.name), BindVal::Text(&gcsv)],
            )?;
        }

        for g in &spec.groups {
            let pcsv = g.parents.join(", ");
            self.execute(
                "INSERT INTO groups (layer_id, name, parents_csv) VALUES (?, ?, ?)",
                &[BindVal::Int(lid_for(g.layer_idx)), BindVal::Text(&g.name), BindVal::Text(&pcsv)],
            )?;
        }

        for r in &spec.resources {
            let init_st = r.initial_state.as_deref().unwrap_or("");
            let rid = self.execute(
                "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, ?, 0, ?)",
                &[BindVal::Int(lid_for(r.layer_idx)), BindVal::Text(&r.name), BindVal::Text(init_st)],
            )?;
            for st in &r.states {
                self.execute(
                    "INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, '')",
                    &[BindVal::Int(rid), BindVal::Text(st)],
                )?;
            }
            for f in &r.fields {
                let fty = if f.is_pii {
                    format!("pii {}", format_value_type(&f.ty))
                } else {
                    format_value_type(&f.ty)
                };
                self.execute(
                    "INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, ?, ?)",
                    &[BindVal::Int(rid), BindVal::Text(&f.name), BindVal::Text(&fty)],
                )?;
            }
            for ix in &r.indexes {
                let cols = ix.columns.join(", ");
                self.execute(
                    "INSERT INTO resource_indexes (resource_id, is_unique, columns_csv) VALUES (?, ?, ?)",
                    &[BindVal::Int(rid), BindVal::Int(if ix.is_unique { 1 } else { 0 }), BindVal::Text(&cols)],
                )?;
            }
        }

        for rr in &spec.refine_resources {
            let rid = self.execute(
                "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, ?, 1, '')",
                &[BindVal::Int(lid_for(rr.layer_idx)), BindVal::Text(&rr.name)],
            )?;
            // Pair each added state with at most one matching `map` clause, recording that
            // clause's authored position in `map_order` so `map` lines render back in their
            // original order even when it differs from `states { ... }`. Any remaining
            // standalone `map` clauses (not paired with an `added_states` entry) are stored
            // with `is_state = 0` so `store_exactly` preserves them verbatim too.
            let mut claimed_maps = vec![false; rr.state_maps.len()];
            for st in &rr.added_states {
                let matched = rr
                    .state_maps
                    .iter()
                    .enumerate()
                    .find(|(idx, m)| !claimed_maps[*idx] && &m.child_state == st);
                let (mapped, map_order) = match matched {
                    Some((idx, m)) => {
                        claimed_maps[idx] = true;
                        (m.parent_state.as_str(), Some(idx as i64))
                    }
                    None => ("", None),
                };
                self.execute(
                    "INSERT INTO resource_states (resource_id, name, mapped_to, is_state, map_order) VALUES (?, ?, ?, 1, ?)",
                    &[
                        BindVal::Int(rid),
                        BindVal::Text(st),
                        BindVal::Text(mapped),
                        BindVal::OptInt(map_order),
                    ],
                )?;
            }
            for (idx, m) in rr.state_maps.iter().enumerate() {
                if !claimed_maps[idx] {
                    self.execute(
                        "INSERT INTO resource_states (resource_id, name, mapped_to, is_state, map_order) VALUES (?, ?, ?, 0, ?)",
                        &[
                            BindVal::Int(rid),
                            BindVal::Text(&m.child_state),
                            BindVal::Text(&m.parent_state),
                            BindVal::OptInt(Some(idx as i64)),
                        ],
                    )?;
                }
            }
            for f in &rr.added_fields {
                let fty = if f.is_pii {
                    format!("pii {}", format_value_type(&f.ty))
                } else {
                    format_value_type(&f.ty)
                };
                self.execute(
                    "INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, ?, ?)",
                    &[BindVal::Int(rid), BindVal::Text(&f.name), BindVal::Text(&fty)],
                )?;
            }
            for ix in &rr.added_indexes {
                let cols = ix.columns.join(", ");
                self.execute(
                    "INSERT INTO resource_indexes (resource_id, is_unique, columns_csv) VALUES (?, ?, ?)",
                    &[BindVal::Int(rid), BindVal::Int(if ix.is_unique { 1 } else { 0 }), BindVal::Text(&cols)],
                )?;
            }
        }

        for rel in &spec.relations {
            let lt = format_value_type(&rel.left_type);
            let rt = format_value_type(&rel.right_type);
            self.execute(
                "INSERT INTO relations (layer_id, name, left_type, right_type) VALUES (?, ?, ?, ?)",
                &[BindVal::Int(lid_for(rel.layer_idx)), BindVal::Text(&rel.name), BindVal::Text(&lt), BindVal::Text(&rt)],
            )?;
        }

        for rule in &spec.rules {
            let body = format_expr(&rule.body);
            self.execute(
                "INSERT INTO rules (layer_id, name, body) VALUES (?, ?, ?)",
                &[BindVal::Int(lid_for(rule.layer_idx)), BindVal::Text(&rule.name), BindVal::Text(&body)],
            )?;
        }

        for lv in &spec.liveness {
            let tp = lv.target_states.join(" | ");
            self.execute(
                "INSERT INTO liveness_rules (layer_id, name, res_name, from_state, targets_pipe) VALUES (?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(lv.layer_idx)),
                    BindVal::Text(&lv.name),
                    BindVal::Text(&lv.res_name),
                    BindVal::Text(&lv.from_state),
                    BindVal::Text(&tp),
                ],
            )?;
        }

        for perm in &spec.permissions {
            let pcsv = perm.param_names.join(", ");
            let body = format_expr(&perm.body);
            self.execute(
                "INSERT INTO permissions (layer_id, name, action_name, params_csv, body) VALUES (?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(perm.layer_idx)),
                    BindVal::Text(&perm.name),
                    BindVal::Text(&perm.action_name),
                    BindVal::Text(&pcsv),
                    BindVal::Text(&body),
                ],
            )?;
        }

        for pol in &spec.policies {
            for pr in &pol.rules {
                let cond = format_expr(&pr.cond);
                self.execute(
                    "INSERT INTO policies (layer_id, res_name, field_name, cond_txt) VALUES (?, ?, ?, ?)",
                    &[
                        BindVal::Int(lid_for(pol.layer_idx)),
                        BindVal::Text(&pol.res_name),
                        BindVal::Text(&pr.field),
                        BindVal::Text(&cond),
                    ],
                )?;
            }
        }

        for f in &spec.functions {
            let sys_name = stored_owner(spec, &f.name, f.system_idx);
            let params = format_params(&f.params);
            let body = format_stmts(&f.body, 0);
            self.execute(
                "INSERT INTO functions (layer_id, system_name, name, params_decl, body_txt) VALUES (?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(f.layer_idx)),
                    BindVal::Text(sys_name),
                    BindVal::Text(&f.name),
                    BindVal::Text(&params),
                    BindVal::Text(&body),
                ],
            )?;
        }

        for act in &spec.actions {
            let sys_name = stored_owner(spec, &act.name, act.system_idx);
            let params = format_params(&act.params);
            let ret_ty = act
                .return_type
                .as_ref()
                .map(format_param_type)
                .unwrap_or_default();
            let fcsv = act.declared_faults.join(", ");
            let ccsv = act.calls.join(", ");
            let ikey = act.idempotency_key.as_deref().unwrap_or("");
            let dlock = act.distributed_lock.as_deref();
            // NULL means "no timeout declared"; `timeout 0ms` is stored as 0.
            let timeout_ms = act.timeout_ms.map(|ms| ms as i64);
            let aid = self.execute(
                "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, http_method, http_path, params_decl, return_type, faults_csv, calls_csv) VALUES (?, ?, ?, 0, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(act.layer_idx)),
                    BindVal::Text(sys_name),
                    BindVal::Text(&act.name),
                    BindVal::Int(if act.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::OptText(dlock),
                    BindVal::OptInt(timeout_ms),
                    BindVal::Int(if act.best_effort { 1 } else { 0 }),
                    BindVal::OptText(act.http_method.as_deref()),
                    BindVal::OptText(act.http_path.as_deref()),
                    BindVal::Text(&params),
                    BindVal::Text(&ret_ty),
                    BindVal::Text(&fcsv),
                    BindVal::Text(&ccsv),
                ],
            )?;
            for (ord, br) in act.branches.iter().enumerate() {
                let sub = br.subcode.as_deref();
                let sp = br.spawns.join(", ");
                let body = format_stmts(&br.body, 0);
                self.execute(
                    "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
                    &[
                        BindVal::Int(aid),
                        BindVal::Int(ord as i64),
                        BindVal::Text(br.category.as_str()),
                        BindVal::OptText(sub),
                        BindVal::Text(&sp),
                        BindVal::Text(&body),
                    ],
                )?;
            }
        }

        for ra in &spec.refine_actions {
            let fcsv = ra.declared_faults.join(", ");
            let ccsv = ra.calls.join(", ");
            let ikey = ra.idempotency_key.as_deref().unwrap_or("");
            let dlock = ra.distributed_lock.as_deref();
            let timeout_ms = ra.timeout_ms.map(|ms| ms as i64);
            let aid = self.execute(
                "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, http_method, http_path, params_decl, return_type, faults_csv, calls_csv) VALUES (?, '', ?, 1, ?, ?, ?, ?, ?, ?, ?, '', '', ?, ?)",
                &[
                    BindVal::Int(lid_for(ra.layer_idx)),
                    BindVal::Text(&ra.name),
                    BindVal::Int(if ra.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::OptText(dlock),
                    BindVal::OptInt(timeout_ms),
                    BindVal::Int(if ra.best_effort { 1 } else { 0 }),
                    BindVal::OptText(ra.http_method.as_deref()),
                    BindVal::OptText(ra.http_path.as_deref()),
                    BindVal::Text(&fcsv),
                    BindVal::Text(&ccsv),
                ],
            )?;
            for (ord, br) in ra.branches.iter().enumerate() {
                let sub = br.subcode.as_deref();
                let sp = br.spawns.join(", ");
                let body = format_stmts(&br.body, 0);
                self.execute(
                    "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
                    &[
                        BindVal::Int(aid),
                        BindVal::Int(ord as i64),
                        BindVal::Text(br.category.as_str()),
                        BindVal::OptText(sub),
                        BindVal::Text(&sp),
                        BindVal::Text(&body),
                    ],
                )?;
            }
        }

        for ev in &spec.events {
            let sys_name = stored_owner(spec, &ev.name, ev.system_idx);
            let params = format_params(&ev.params);
            let ccsv = ev.calls.join(", ");
            let ikey = ev.idempotency_key.as_deref().unwrap_or("");
            let dlock = ev.distributed_lock.as_deref();
            let eid = self.execute(
                "INSERT INTO events (layer_id, system_name, name, idempotent, idempotency_key, distributed_lock, params_decl, calls_csv) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(ev.layer_idx)),
                    BindVal::Text(sys_name),
                    BindVal::Text(&ev.name),
                    BindVal::Int(if ev.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::OptText(dlock),
                    BindVal::Text(&params),
                    BindVal::Text(&ccsv),
                ],
            )?;
            for (ord, h) in ev.handlers.iter().enumerate() {
                let hc = h.calls.join(", ");
                let sp = h.spawns.join(", ");
                let body = format_stmts(&h.body, 0);
                self.execute(
                    "INSERT INTO event_handlers (event_id, sort_order, state_name, calls_csv, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
                    &[
                        BindVal::Int(eid),
                        BindVal::Int(ord as i64),
                        BindVal::Text(&h.state_name),
                        BindVal::Text(&hc),
                        BindVal::Text(&sp),
                        BindVal::Text(&body),
                    ],
                )?;
            }
        }

        for d in &spec.delegates {
            let flid = lid_for(d.from_layer);
            for item in &d.items {
                match item {
                    DelegateItem::ActionCategories { action_name, categories, .. } => {
                        let cats: Vec<&str> = categories.iter().map(|c| c.as_str()).collect();
                        let ccsv = cats.join(", ");
                        self.execute(
                            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, ?, 'action', ?, ?)",
                            &[BindVal::Int(flid), BindVal::Text(&d.target_layer_name), BindVal::Text(action_name), BindVal::Text(&ccsv)],
                        )?;
                    }
                    DelegateItem::Event { event_name, .. } => {
                        self.execute(
                            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, ?, 'event', ?, '')",
                            &[BindVal::Int(flid), BindVal::Text(&d.target_layer_name), BindVal::Text(event_name)],
                        )?;
                    }
                    DelegateItem::State { res_name, state_name, .. } => {
                        let full = format!("{}.{}", res_name, state_name);
                        self.execute(
                            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, ?, 'state', ?, '')",
                            &[BindVal::Int(flid), BindVal::Text(&d.target_layer_name), BindVal::Text(&full)],
                        )?;
                    }
                }
            }
        }

        Ok(())
    }
}

/// The owner stored for an action or event of `spec`: the system its qualifier names
/// (`S.H` is owned by `S`, as layer resolution decides, whatever `system` line came before
/// it), else the system of the `system` line it follows, else none ('').
fn stored_owner<'s>(spec: &'s Spec, decl_name: &'s str, system_idx: Option<usize>) -> &'s str {
    if let Some((qualifier, _)) = decl_name.split_once('.') {
        return qualifier;
    }
    system_idx.and_then(|i| spec.systems.get(i)).map_or("", |s| s.name.as_str())
}

/// An error if `spec` has more layers than the studio supports.
pub fn check_layer_count(spec: &Spec) -> Result<(), String> {
    let explicit_layers = spec.layers.iter().filter(|l| !l.is_implicit).count();
    if explicit_layers > MAX_LAYERS {
        return Err(format!("spec has {} layers; at most {} are supported", explicit_layers, MAX_LAYERS));
    }
    Ok(())
}

/// The subsystem stored for each layer of `spec` (one entry for a spec without layers).
///
/// Each `subsystem` line names the subsystem of the layer whose `layer` line comes right after
/// it (the parser records which; the rendered form has one such line per layer). Lines that
/// all name the same subsystem (or no line: `Main`) apply to every layer, wherever they are.
/// Otherwise every line must be right before a `layer` line, and every layer must get exactly
/// one subsystem, or the spec is refused: storing it would give some layers another layer's
/// subsystem, or drop lines without a word.
fn layer_subsystems(spec: &Spec) -> Result<Vec<String>, String> {
    let layer_count = spec.layers.len().max(1);
    let lines = &spec.subsystems;
    let single = lines.first().map_or("Main", |line| line.name.as_str());
    if lines.iter().all(|line| line.name == single) {
        return Ok(vec![single.to_string(); layer_count]);
    }
    let mut per_layer: Vec<Option<&str>> = vec![None; layer_count];
    let mut problems: Vec<String> = Vec::new();
    for line in lines {
        let Some(lidx) = line.layer_idx else {
            problems.push(format!("`subsystem {}` ({}) is not right before a `layer` line", line.name, line_ref(spec, line.loc)));
            continue;
        };
        match per_layer[lidx] {
            None => per_layer[lidx] = Some(&line.name),
            Some(earlier) if earlier == line.name => {}
            Some(earlier) => problems.push(format!(
                "layer '{}' gets a second `subsystem` line where it is reopened (`subsystem {}`, {}; it already has {})",
                spec.layers[lidx].name,
                line.name,
                line_ref(spec, line.loc),
                earlier
            )),
        }
    }
    for (lidx, subsystem) in per_layer.iter().enumerate() {
        // The implicit `default` layer has no `layer` line to put a `subsystem` line before.
        if let (None, Some(layer)) = (subsystem, spec.layers.get(lidx).filter(|layer| !layer.is_implicit)) {
            problems.push(format!("layer '{}' ({}) has no `subsystem` line before it", layer.name, line_ref(spec, layer.loc)));
        }
    }
    if !problems.is_empty() {
        return Err(format!(
            "spec rejected: the studio stores one subsystem per layer, from the `subsystem` line right before each `layer` line, but {}; write one `subsystem` line before each `layer` line, or a single one for all layers",
            problems.join("; ")
        ));
    }
    Ok(per_layer.into_iter().map(|subsystem| subsystem.unwrap_or(single).to_string()).collect())
}

/// `line 3`, or `file.bspec line 3` when the spec was read from several files.
fn line_ref(spec: &Spec, loc: SrcLoc) -> String {
    match spec.source_files.get(loc.file) {
        Some(file) if spec.source_files.len() > 1 => format!("{} line {}", file, loc.line),
        _ => format!("line {}", loc.line),
    }
}

/// Checks that the `subsystem` lines of `spec` give every layer exactly one subsystem (see
/// `layer_subsystems`), before the expensive checks of an import.
pub fn check_subsystem_lines(spec: &Spec) -> Result<(), String> {
    layer_subsystems(spec).map(drop)
}

/* ---- Which specs may be stored ---- */

/// The views a spec is checked under: each explicit layer, or the whole spec (`None`) when
/// it declares no layers.
pub fn layer_views(spec: &Spec) -> Vec<Option<String>> {
    let explicit: Vec<Option<String>> = spec
        .layers
        .iter()
        .filter(|l| !l.is_implicit)
        .map(|l| Some(l.name.clone()))
        .collect();
    if explicit.is_empty() {
        vec![None]
    } else {
        explicit
    }
}

/// How thoroughly `check_layer_views` checks each view.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ViewCheck {
    /// Parse and resolve layers: the spec is well-formed enough to render and edit.
    Structure,
    /// Additionally run sema: the spec means what it says (e.g. no `map` of an unknown state).
    Semantics,
}

/// Checks every layer view of a spec. `parse_fresh` returns the parsed spec.
pub fn check_layer_views(
    label: &str,
    parse_fresh: impl Fn() -> Result<Spec, String>,
    depth: ViewCheck,
) -> Result<(), String> {
    let parsed = parse_fresh()?;
    check_views(label, &parsed, &layer_views(&parsed), depth)
}

/// Checks the given views of a parsed (unresolved) spec; the first failing view's errors.
/// Each view resolves its own copy, because layer resolution rewrites the spec it is given
/// (copying is much cheaper than parsing again).
pub fn check_views(label: &str, parsed: &Spec, views: &[Option<String>], depth: ViewCheck) -> Result<(), String> {
    for view in views {
        let mut spec = parsed.clone();
        let mut errors = crate::layers::resolve_layers(label, &mut spec, view.as_deref()).err().unwrap_or_default();
        if errors.is_empty() && depth == ViewCheck::Semantics {
            errors = crate::sema::sema_check(label, &mut spec).err().unwrap_or_default();
        }
        if !errors.is_empty() {
            let layer = view.as_deref().map(|v| format!("layer '{}': ", v)).unwrap_or_default();
            return Err(format!("{}{}", layer, errors.join("; ")));
        }
    }
    Ok(())
}

/// The layer views of a parsed (unresolved) spec that fail layer resolution, each with its
/// errors (formatted as `check_views` does), in the order of `views`.
///
/// Each view resolves only its own chain's `refine` and `delegate` declarations
/// (`with_only_chain_refinements`): resolution matches every refinement in the spec
/// against the actions its layer sees, so on 64 layers × 300 refined actions one view took
/// 0.15 s however short its chain, and a write to the base layer affects all 64 views. The
/// declarations left out are those of other layers, whose errors their own views report.
/// The views are independent and checked on up to `available_parallelism` threads.
pub fn failing_structure_views(label: &str, parsed: &Spec, views: &[String]) -> Vec<(String, String)> {
    let check_one = |view: &String| {
        let view_spec = with_only_chain_refinements(parsed, view);
        check_views(label, view_spec.as_ref().unwrap_or(parsed), &[Some(view.clone())], ViewCheck::Structure).err()
    };
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get()).min(views.len());
    if workers <= 1 {
        return views.iter().filter_map(|view| check_one(view).map(|error| (view.clone(), error))).collect();
    }
    // Deepest views first: resolving one costs about the square of its chain length, so a
    // deep view started last would finish long after the others.
    let mut schedule: Vec<usize> = (0..views.len()).collect();
    schedule.sort_by_key(|&index| std::cmp::Reverse(chain_length(parsed, &views[index])));
    let next_view = std::sync::atomic::AtomicUsize::new(0);
    let mut outcomes: Vec<(usize, String)> = std::thread::scope(|scope| {
        let worker = || {
            let mut failures = Vec::new();
            loop {
                let Some(&index) = schedule.get(next_view.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) else { return failures };
                let view = &views[index];
                if let Some(error) = check_one(view) {
                    failures.push((index, error));
                }
            }
        };
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                // Resolution recurses over the spec's nesting: the same deep stack as any pipeline.
                std::thread::Builder::new()
                    .name("bspec-view-check".to_string())
                    .stack_size(crate::deep_stack::PIPELINE_STACK_BYTES)
                    .spawn_scoped(scope, worker)
                    .expect("failed to spawn a view-check thread")
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
            .collect()
    });
    outcomes.sort_by_key(|(index, _)| *index);
    outcomes.into_iter().map(|(index, error)| (views[index].clone(), error)).collect()
}

/// The number of layers in the chain of `view` (it and its ancestors), at most all layers.
fn chain_length(parsed: &Spec, view: &str) -> usize {
    let mut length = 0;
    let mut current = Some(view);
    while let Some(name) = current.filter(|_| length < parsed.layers.len()) {
        length += 1;
        current = parsed.layers.iter().find(|l| l.name == name).and_then(|l| l.parent_name.as_deref());
    }
    length
}

/// `parsed` without the `refine resource`, `refine action` and `delegate` declarations of
/// layers outside the chain of `view` (the layer and its ancestors), which resolving the
/// view would match against their own layers' declarations, only to drop them from the
/// view. `None` if the chain cannot be followed (an unknown layer or a refinement cycle):
/// resolving the whole spec reports why.
fn with_only_chain_refinements(parsed: &Spec, view: &str) -> Option<Spec> {
    let layer_index = |name: &str| parsed.layers.iter().position(|l| l.name == name);
    let mut in_chain = vec![false; parsed.layers.len()];
    let mut current = layer_index(view)?;
    loop {
        if std::mem::replace(&mut in_chain[current], true) {
            return None; // a cycle
        }
        match &parsed.layers[current].parent_name {
            None => break,
            Some(parent) => current = layer_index(parent)?,
        }
    }
    let mut spec = parsed.clone();
    spec.refine_resources.retain(|r| in_chain[r.layer_idx]);
    spec.refine_actions.retain(|a| in_chain[a.layer_idx]);
    spec.delegates.retain(|d| in_chain[d.from_layer]);
    Some(spec)
}

/// Parses rendered or imported source text into a fresh spec.
pub fn parse_source(label: &str, source: &str) -> Result<Spec, String> {
    let mut spec = Spec::default();
    crate::parser::parse_into_spec(label, source, &mut spec)?;
    Ok(spec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::raw::c_int;

    #[test]
    fn text_with_nul_reads_back_in_full() {
        let db = Db::open(":memory:").unwrap();
        let stored = "true /* \u{0} */ tail";
        let read = db
            .query("SELECT ?", &[BindVal::Text(stored)], |r| r.text(0))
            .unwrap();
        assert_eq!(read, vec![stored.to_string()]);
    }

    #[test]
    fn ffi_length_and_index_bounds_reject_c_int_overflow() {
        let max_valid = c_int::MAX as usize;
        assert_eq!(ffi::checked_text_len(0), Ok(0));
        assert_eq!(ffi::checked_text_len(max_valid), Ok(c_int::MAX));
        assert_eq!(
            ffi::checked_text_len(max_valid + 1),
            Err("text value exceeds SQLite maximum length".to_string())
        );

        assert_eq!(ffi::checked_sql_len(max_valid), Ok(c_int::MAX));
        assert_eq!(
            ffi::checked_sql_len(max_valid + 1),
            Err("sql statement exceeds SQLite maximum length".to_string())
        );

        assert_eq!(ffi::checked_param_index(0), Ok(1));
        assert_eq!(ffi::checked_param_index(max_valid - 1), Ok(c_int::MAX));
        assert_eq!(
            ffi::checked_param_index(max_valid),
            Err("too many SQL bind parameters".to_string())
        );
        assert_eq!(
            ffi::checked_param_index(usize::MAX),
            Err("too many SQL bind parameters".to_string())
        );
    }
}

/// Round trip through the DB: every spec in the repo that checks without errors must
/// check the same way (same findings per layer view) after being stored and re-rendered,
/// and every spec that does not check must be refused by `import_checked`.
#[cfg(test)]
mod round_trip_tests {
    use super::*;
    use std::path::{Path, PathBuf};

    type ViewOutcome = Result<Vec<(String, String)>, String>;

    fn collect_specs(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else { return };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                collect_specs(&path, out);
            } else if path.extension().is_some_and(|e| e == "bspec") {
                out.push(path);
            }
        }
    }

    /// Findings (kind, subject) of one view, or the first resolution/sema error. Without
    /// `verify`, only resolution and sema run (no findings).
    fn check_view(source: &str, view: Option<&str>, verify: bool) -> ViewOutcome {
        let mut spec = parse_source("spec.bspec", source)?;
        crate::layers::resolve_layers("spec.bspec", &mut spec, view).map_err(|e| e.join("; "))?;
        crate::sema::sema_check("spec.bspec", &mut spec).map_err(|e| e.join("; "))?;
        if !verify {
            return Ok(Vec::new());
        }
        let options = crate::verify::VerifyOptions { scope: 3, json_mode: false };
        let mut findings: Vec<(String, String)> = crate::verify::verify_spec_collect("spec.bspec", &spec, options)
            .into_iter()
            .map(|f| (f.kind, f.subject))
            .collect();
        findings.sort();
        Ok(findings)
    }

    /// Outcomes keyed by view; an unlayered spec is stored as one layer named `default`.
    fn check_all_views(source: &str, verify: bool) -> Vec<(String, ViewOutcome)> {
        let spec = parse_source("spec.bspec", source).expect("parses");
        layer_views(&spec)
            .into_iter()
            .map(|view| {
                let key = view.clone().unwrap_or_else(|| "default".to_string());
                (key, check_view(source, view.as_deref(), verify))
            })
            .collect()
    }

    fn round_trip(path: &Path) -> Result<(), String> {
        let source = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
        let Ok(spec) = parse_source("spec.bspec", &source) else { return Ok(()) };
        if !spec.imports.is_empty() {
            return Ok(()); // imports are resolved relative to the file by the CLI, not here
        }
        // Stress specs (`stress_*`) exist to time the verifier, and the spec suite already
        // verifies each of them; verifying them twice more here made this test take minutes in
        // a debug build. Their round trip still has to resolve and pass sema the same way.
        let is_stress_spec = path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("stress_"));
        let verify = !is_stress_spec;
        let original = check_all_views(&source, verify);
        let db = Db::open(":memory:")?;
        let imported = db.import_checked("spec.bspec", &spec, || parse_source("spec.bspec", &source));
        if original.iter().any(|(_, outcome)| outcome.is_err()) {
            return match imported {
                Err(_) => Ok(()),
                Ok(()) => Err(format!("invalid spec was imported: {:?}", original)),
            };
        }
        imported.map_err(|e| format!("valid spec was refused: {}", e))?;
        let rendered = db.render_all_bspec()?;
        let after = check_all_views(&rendered, verify);
        if after != original {
            return Err(format!("outcome changed\n  before: {:?}\n  after:  {:?}\n--- rendered ---\n{}", original, after, rendered));
        }
        Ok(())
    }

    /// The structure check of writes resolves each view with only its own chain's
    /// refinements (`failing_structure_views`). Over every spec of the test corpus, a view
    /// that resolves in full also resolves that way, and a spec with any view failing in
    /// full has a view failing that way too: no error is lost, only reported by the view of
    /// the layer it is in.
    #[test]
    fn chain_only_resolution_loses_no_structure_error() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut specs = Vec::new();
        collect_specs(&root.join("tests/specs"), &mut specs);
        collect_specs(&root.join("examples"), &mut specs);
        specs.sort();
        let mismatches = std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                let mut mismatches = Vec::new();
                for path in &specs {
                    let Ok(parsed) = parse_source("spec.bspec", &std::fs::read_to_string(path).unwrap()) else { continue };
                    let views: Vec<String> = layer_views(&parsed).into_iter().flatten().collect();
                    let full_failing: Vec<&String> = views
                        .iter()
                        .filter(|v| check_views("spec.bspec", &parsed, &[Some(v.to_string())], ViewCheck::Structure).is_err())
                        .collect();
                    let chain_failing: Vec<String> = failing_structure_views("spec.bspec", &parsed, &views).into_iter().map(|(v, _)| v).collect();
                    if chain_failing.iter().any(|v| !full_failing.contains(&v)) || (!full_failing.is_empty() && chain_failing.is_empty()) {
                        mismatches.push(format!("{}: full {:?}, chain-only {:?}", path.display(), full_failing, chain_failing));
                    }
                }
                mismatches
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    }

    #[test]
    fn stored_specs_check_the_same_as_their_source() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut specs = Vec::new();
        collect_specs(&root.join("tests/specs"), &mut specs);
        collect_specs(&root.join("examples"), &mut specs);
        specs.push(root.join("tests/db_round_trip.bspec"));
        specs.sort();
        // Deeply nested test specs need more stack than a test thread has by default.
        let failures = std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                specs
                    .iter()
                    .filter_map(|p| round_trip(p).err().map(|e| format!("{}: {}", p.display(), e)))
                    .collect::<Vec<_>>()
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(failures.is_empty(), "{} spec(s) changed meaning:\n{}", failures.len(), failures.join("\n\n"));
    }
}

#[cfg(test)]
mod persistence_tests {
    use super::render::format_expr;
    use super::schema::{create_table_sql, DATA_VERSION, SCHEMA};
    use super::*;

    #[test]
    fn modifiers_and_query_filters_survive_the_db() {
        let source = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/db_round_trip.bspec")).unwrap();
        let spec = parse_source("rt.bspec", &source).unwrap();
        let db = Db::open(":memory:").unwrap();
        db.import_checked("rt.bspec", &spec, || parse_source("rt.bspec", &source)).unwrap();
        let rendered = db.render_all_bspec().unwrap();
        for expected in [
            "action Notify(x: int) best_effort",
            "event Tick(r: R) serialized",
            "query R by(k == x)",
            "(exists a: Account => a.balance < 0) -> false",
        ] {
            assert!(rendered.contains(expected), "missing `{}` in:\n{}", expected, rendered);
        }
    }

    /// Every operator parenthesized: two expressions print the same exactly when they
    /// have the same tree.
    fn tree_of(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Unary { op, operand } => format!("{:?}({})", op, tree_of(operand)),
            ExprKind::Binary { op, lhs, rhs } => format!("{:?}({}, {})", op, tree_of(lhs), tree_of(rhs)),
            ExprKind::Quant { is_forall, var_name, res_name, body, .. } => {
                format!("Quant({}, {}, {}, {})", is_forall, var_name, res_name, tree_of(body))
            }
            ExprKind::Field { target, field, .. } => format!("Field({}, {})", tree_of(target), field),
            ExprKind::InGroup { actor, group_name, .. } => format!("In({}, {})", tree_of(actor), group_name),
            ExprKind::RelCall { name, arg0, arg1, .. } => format!("{}({}, {})", name, tree_of(arg0), tree_of(arg1)),
            ExprKind::IntLit(n) => format!("Int({})", n),
            _ => format_expr(e),
        }
    }

    fn parse_rule_body(body: &str) -> Expr {
        let spec = parse_source("expr.bspec", &format!("rule R {{ {} }}\n", body)).unwrap();
        spec.rules[0].body.clone()
    }

    #[test]
    fn expressions_render_with_minimal_parentheses_and_the_same_tree() {
        for (source, expected) in [
            ("(a and b) or c", "a and b or c"),
            ("a and (b or c)", "a and (b or c)"),
            ("((a - (b - c)) - d)", "a - (b - c) - d"),
            ("(a * (b + c))", "a * (b + c)"),
            ("((p -> q) -> r)", "(p -> q) -> r"),
            ("(p -> (q -> r))", "p -> q -> r"),
            ("((a == b) == c)", "(a == b) == c"),
            ("!(a == b) and !(!c)", "!(a == b) and !!c"),
            ("-(5) + -(x) + -(-(y)) + -7", "-(5) + -x + -(-y) + -7"),
            ("(forall a: A => a.v > 0) and q", "(forall a: A => a.v > 0) and q"),
            ("q and (forall a: A => a.v > 0)", "q and forall a: A => a.v > 0"),
            ("(exists a: A => a.v < 0) -> false", "(exists a: A => a.v < 0) -> false"),
            ("!(forall a: A => p) or q", "!(forall a: A => p) or q"),
            ("(x + y) in G and owner((a or b), c)", "x + y in G and owner(a or b, c)"),
            ("(a == b) in G", "(a == b) in G"),
            ("((forall a: A => a).v)", "(forall a: A => a).v"),
        ] {
            let original = parse_rule_body(source);
            let rendered = format_expr(&original);
            assert_eq!(rendered, expected, "rendering of `{}`", source);
            assert_eq!(tree_of(&parse_rule_body(&rendered)), tree_of(&original), "`{}` changed meaning", source);
        }
    }

    /// Specs at the parser's nesting limit must survive the DB: the rendered source may not
    /// nest deeper than the original.
    #[test]
    fn deeply_nested_specs_round_trip() {
        let bangs = "!".repeat(196);
        let and_chain: Vec<String> = (0..195).map(|i| format!("a.v > {}", i)).collect();
        let implies_chain: Vec<String> = (0..195).map(|i| format!("a.v > {}", i)).collect();
        let source = format!(
            "resource A {{ states {{ X }} initial X v: int }}\n\
             rule Bangs {{ forall a: A => {}(a.v > 0) or true }}\n\
             rule AndChain {{ forall a: A => {} or true }}\n\
             rule ImpliesChain {{ forall a: A => {} }}\n",
            bangs,
            and_chain.join(" and "),
            implies_chain.join(" -> ")
        );
        let spec = parse_source("deep.bspec", &source).expect("the source is within the limit");
        let rendered = std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                let db = Db::open(":memory:").unwrap();
                db.import_checked("deep.bspec", &spec, || parse_source("deep.bspec", &source)).unwrap();
                db.render_all_bspec().unwrap()
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(rendered.contains(&format!("{}(a.v > 0) or true", bangs)), "{}", rendered);
    }

    #[test]
    fn invalid_spec_is_not_imported() {
        let source = "layer product\nresource R { states { A, B } initial A }\n\
                      layer eng refines product\nrefine resource R { states { C } map C -> A map Typo -> B }\n";
        let spec = parse_source("typo.bspec", source).unwrap();
        let db = Db::open(":memory:").unwrap();
        let err = db.import_checked("typo.bspec", &spec, || parse_source("typo.bspec", source)).unwrap_err();
        assert!(err.contains("Typo"), "{}", err);
    }

    #[test]
    fn zero_timeouts_survive_the_db() {
        let source = "layer base\n\
                      action Pay(x: int) timeout 0ms { on Ok }\n\
                      action Slow(x: int) timeout 250ms { on Ok }\n\
                      action Plain(x: int) { on Ok }\n\
                      layer eng refines base\n\
                      refine action Plain timeout 0ms { }\n";
        let spec = parse_source("t.bspec", source).unwrap();
        let db = Db::open(":memory:").unwrap();
        db.import_checked("t.bspec", &spec, || parse_source("t.bspec", source)).unwrap();
        let rendered = db.render_all_bspec().unwrap();
        assert!(rendered.contains("action Pay(x: int) timeout 0ms {"), "{}", rendered);
        assert!(rendered.contains("action Slow(x: int) timeout 250ms {"), "{}", rendered);
        assert!(rendered.contains("action Plain(x: int) {"), "{}", rendered);
        assert!(rendered.contains("refine action Plain timeout 0ms {"), "{}", rendered);
    }

    fn temp_db_path(tag: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!("bspec-{}-{}.db", tag, std::process::id()));
        let _ = std::fs::remove_file(&path);
        path
    }

    /// Column names, types, NOT NULL flags and defaults of every table, for comparing schemas.
    fn schema_shape(db: &Db) -> Vec<(String, Vec<(String, String, bool, Option<String>)>)> {
        SCHEMA
            .iter()
            .map(|(table, _)| {
                let mut columns: Vec<_> = db
                    .table_columns(table)
                    .unwrap()
                    .into_iter()
                    .map(|c| (c.name, c.decl_type, c.not_null, c.default_sql))
                    .collect();
                columns.sort();
                (table.to_string(), columns)
            })
            .collect()
    }

    /// DBs written by older versions (schemas copied from those commits) must open, show
    /// their data, and accept new specs.
    #[test]
    fn databases_from_older_schemas_are_upgraded() {
        for (commit, old_schema) in [
            ("76fcec8", include_str!("../tests/db_schemas/76fcec8.sql")),
            ("585be2b", include_str!("../tests/db_schemas/585be2b.sql")),
            ("9e681a3", include_str!("../tests/db_schemas/9e681a3.sql")),
        ] {
            let path = temp_db_path(&format!("old-{}", commit));
            {
                let old = Db::connect(path.to_str().unwrap()).unwrap();
                old.exec(old_schema).unwrap();
                old.exec(
                    "INSERT INTO layers (id, name) VALUES (1, 'base');
                     INSERT INTO resources (layer_id, name, initial_state) VALUES (1, 'R', 'A');
                     INSERT INTO resource_states (resource_id, name) VALUES (1, 'A');
                     INSERT INTO actions (id, layer_id, name, params_decl) VALUES (1, 1, 'Pay', 'r: R');
                     INSERT INTO action_branches (action_id, category) VALUES (1, 'Ok');
                     INSERT INTO events (layer_id, name, params_decl) VALUES (1, 'Tick', 'r: R');
                     INSERT INTO event_handlers (event_id, state_name) VALUES (1, 'A');",
                )
                .unwrap();
            }
            let db = Db::open(path.to_str().unwrap()).unwrap_or_else(|e| panic!("{}: {}", commit, e));
            assert!(schema_shape(&db) == schema_shape(&Db::open(":memory:").unwrap()), "{}: schema differs", commit);
            let rendered = db.render_all_bspec().unwrap();
            assert!(rendered.contains("action Pay(r: R) {\n    on Ok\n}"), "{}:\n{}", commit, rendered);
            assert!(rendered.contains("event Tick(r: R) {\n    on A\n}"), "{}:\n{}", commit, rendered);
            let source = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/db_round_trip.bspec")).unwrap();
            let spec = parse_source("rt.bspec", &source).unwrap();
            db.import_checked("rt.bspec", &spec, || parse_source("rt.bspec", &source))
                .unwrap_or_else(|e| panic!("{}: {}", commit, e));
            drop(db);
            let _ = std::fs::remove_file(&path);
        }
    }

    /// Schema upgrades run inside a single `BEGIN IMMEDIATE ... COMMIT` transaction: if a
    /// later table fails to upgrade (or another process holds an exclusive lock), earlier
    /// `CREATE TABLE` / `ALTER TABLE` / table-rebuild steps and `user_version` roll back.
    #[test]
    fn failed_or_contended_schema_upgrades_roll_back_atomically() {
        let path = temp_db_path("atomic-upgrade");
        {
            let old = Db::connect(path.to_str().unwrap()).unwrap();
            old.exec(include_str!("../tests/db_schemas/76fcec8.sql")).unwrap();
            // Corrupt a later table (`events` lacks its `id` primary key) so `init_schema`
            // fails AFTER creating `systems`, `liveness_rules`, and upgrading `actions`.
            old.exec("DROP TABLE events; CREATE TABLE events (layer_id INTEGER NOT NULL, name TEXT NOT NULL, params_decl TEXT NOT NULL);").unwrap();
        }
        let err = Db::open(path.to_str().unwrap()).err().expect("corrupt events table must fail upgrade");
        assert!(err.contains("cannot upgrade table 'events'"), "{}", err);

        // Verify none of the earlier DDL steps persisted.
        let inspect = Db::connect(path.to_str().unwrap()).unwrap();
        assert!(!inspect.table_exists("systems").unwrap(), "partial CREATE TABLE persisted");
        assert!(!inspect.table_exists("liveness_rules").unwrap(), "partial CREATE TABLE persisted");
        let action_cols: Vec<String> = inspect.table_columns("actions").unwrap().into_iter().map(|c| c.name).collect();
        assert!(!action_cols.contains(&"http_method".to_string()), "partial ALTER TABLE persisted: {:?}", action_cols);
        assert_eq!(inspect.query("PRAGMA user_version", &[], |r| r.int(0)).unwrap(), [0]);

        // Also verify lock contention on `BEGIN IMMEDIATE` leaves the DB untouched.
        let holder = Db::connect(path.to_str().unwrap()).unwrap();
        holder.exec("BEGIN EXCLUSIVE;").unwrap();
        let contender = Db::connect(path.to_str().unwrap()).unwrap();
        contender.exec("PRAGMA busy_timeout = 0;").unwrap();
        assert!(contender.init_schema().is_err());
        assert!(contender.take_contention());
        holder.rollback();
        drop(holder);
        drop(contender);
        drop(inspect);
        let _ = std::fs::remove_file(&path);
    }

    /// Before data version 1, `timeout_ms` was NOT NULL and 0 meant "no timeout". Upgrading
    /// rebuilds the table without losing rows (or cascading into branches) and maps 0 to NULL.
    #[test]
    fn stored_zero_timeouts_of_old_databases_mean_no_timeout() {
        let path = temp_db_path("old-timeouts");
        {
            let old = Db::connect(path.to_str().unwrap()).unwrap();
            old.exec("PRAGMA foreign_keys = ON;").unwrap();
            for (table, columns) in SCHEMA {
                let columns = columns.replace("timeout_ms       INTEGER,", "timeout_ms       INTEGER NOT NULL DEFAULT 0,");
                old.exec(&create_table_sql(table, &columns)).unwrap();
            }
            old.exec(
                "INSERT INTO layers (id, name) VALUES (1, 'base');
                 INSERT INTO actions (id, layer_id, name, params_decl, timeout_ms) VALUES (1, 1, 'Plain', 'x: int', 0);
                 INSERT INTO actions (id, layer_id, name, params_decl, timeout_ms) VALUES (2, 1, 'Slow', 'x: int', 250);
                 INSERT INTO action_branches (action_id, category) VALUES (1, 'Ok'), (2, 'Ok');",
            )
            .unwrap();
        }
        let db = Db::open(path.to_str().unwrap()).unwrap();
        let rendered = db.render_all_bspec().unwrap();
        assert!(rendered.contains("action Plain(x: int) {\n    on Ok\n}"), "{}", rendered);
        assert!(rendered.contains("action Slow(x: int) timeout 250ms {\n    on Ok\n}"), "{}", rendered);
        db.execute("UPDATE actions SET timeout_ms = 0 WHERE id = 1", &[]).unwrap();
        drop(db);
        // Upgraded once: a later open keeps a real `timeout 0ms`.
        let db = Db::open(path.to_str().unwrap()).unwrap();
        assert!(db.render_all_bspec().unwrap().contains("action Plain(x: int) timeout 0ms {"));
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// Upgrading a 9e681a3 DB rebuilds `actions` (its `timeout_ms` became nullable). The
    /// AUTOINCREMENT counter must survive, or ids of deleted rows are handed out again.
    #[test]
    fn rebuilt_tables_keep_their_id_sequence() {
        let path = temp_db_path("old-sequence");
        {
            let old = Db::connect(path.to_str().unwrap()).unwrap();
            old.exec(include_str!("../tests/db_schemas/9e681a3.sql")).unwrap();
            old.exec("INSERT INTO layers (id, name) VALUES (1, 'base');").unwrap();
            for id in 1..=9 {
                old.exec(&format!("INSERT INTO actions (id, layer_id, name, params_decl) VALUES ({id}, 1, 'A{id}', '');")).unwrap();
            }
            old.exec("DELETE FROM actions WHERE id > 5;").unwrap();
        }
        let db = Db::open(path.to_str().unwrap()).unwrap();
        assert_eq!(db.autoincrement_sequence("actions").unwrap(), Some(9));
        let new_id = db.execute("INSERT INTO actions (layer_id, name) VALUES (1, 'New')", &[]).unwrap();
        assert_eq!(new_id, 10, "a deleted action's id was reused");
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// Lock names and subcodes are stored verbatim: `"k "` is not `"k"`, and `""` is a lock
    /// (or subcode), not the absence of one. Older DBs stored absence as '', which the
    /// upgrade turns into NULL.
    #[test]
    fn lock_names_and_subcodes_are_stored_verbatim() {
        let source = "resource R { states { S } initial S v: int }\n\
                      action A(r: R) serialized(\"k \") faults { Busy } { on Ok { r.v = 1 } on Busy(\" \") on Busy(\"\") }\n\
                      action B(r: R) serialized(\"k\") { on Ok { r.v = 2 } }\n\
                      action C(r: R) serialized(\"\") { on Ok { r.v = 3 } }\n\
                      event E(r: R) serialized(\" \") { on S }\n";
        let spec = parse_source("lock.bspec", source).unwrap();
        let db = Db::open(":memory:").unwrap();
        db.import_checked("lock.bspec", &spec, || parse_source("lock.bspec", source)).unwrap();
        let rendered = db.render_all_bspec().unwrap();
        for expected in [
            "action A(r: R) serialized(\"k \") faults { Busy } {",
            "    on Busy(\" \")\n    on Busy(\"\")\n",
            "action B(r: R) serialized(\"k\") {",
            "action C(r: R) serialized(\"\") {",
            "event E(r: R) serialized(\" \") {",
        ] {
            assert!(rendered.contains(expected), "missing `{}` in:\n{}", expected, rendered);
        }

        let path = temp_db_path("old-empty-locks");
        {
            let old = Db::connect(path.to_str().unwrap()).unwrap();
            old.exec(include_str!("../tests/db_schemas/9e681a3.sql")).unwrap();
            old.exec(
                "INSERT INTO layers (id, name) VALUES (1, 'base');
                 INSERT INTO actions (id, layer_id, name, params_decl) VALUES (1, 1, 'Pay', 'x: int');
                 INSERT INTO action_branches (action_id, category, subcode) VALUES (1, 'Ok', '');",
            )
            .unwrap();
        }
        let db = Db::open(path.to_str().unwrap()).unwrap();
        assert!(db.render_all_bspec().unwrap().contains("action Pay(x: int) {\n    on Ok\n}"));
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// The example is stored only in a DB the studio starts on for the first time, so a
    /// user who deleted every layer does not get it back on the next start; a DB `load`
    /// filled first is left as it is.
    #[test]
    fn the_example_is_seeded_only_into_new_databases() {
        let path = temp_db_path("seed");
        let db = Db::open(path.to_str().unwrap()).unwrap();
        db.seed_if_new().unwrap();
        assert!(db.layer_count().unwrap() > 0);
        db.exec("DELETE FROM layers;").unwrap();
        drop(db);
        let db = Db::open(path.to_str().unwrap()).unwrap();
        db.seed_if_new().unwrap();
        assert_eq!(db.layer_count().unwrap(), 0, "the example came back after deleting every layer");
        drop(db);
        let _ = std::fs::remove_file(&path);

        let db = Db::open(path.to_str().unwrap()).unwrap();
        let source = "resource R { states { S } }\n";
        db.import_checked("x.bspec", &parse_source("x.bspec", source).unwrap(), || parse_source("x.bspec", source)).unwrap();
        db.seed_if_new().unwrap();
        assert!(!db.render_all_bspec().unwrap().contains("layer product"), "a loaded spec was replaced by the example");
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn old_databases_gain_new_columns() {
        let path = std::env::temp_dir().join(format!("bspec-migrate-{}.db", std::process::id()));
        let _ = std::fs::remove_file(&path);
        {
            let db = Db::open(path.to_str().unwrap()).unwrap();
            // Simulate the schema before these columns existed.
            db.exec("ALTER TABLE actions DROP COLUMN best_effort; ALTER TABLE events DROP COLUMN distributed_lock;").unwrap();
        }
        let db = Db::open(path.to_str().unwrap()).unwrap();
        db.query("SELECT best_effort FROM actions", &[], |r| r.int(0)).unwrap();
        db.query("SELECT distributed_lock FROM events", &[], |r| r.text(0)).unwrap();
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// The seeded example (and `/api/reset`) stores "no subcode" as NULL: '' rendered every
    /// such branch as `on X("")`, a different outcome than the example's `on X`.
    #[test]
    fn the_seeded_example_has_no_empty_subcodes() {
        let db = Db::open(":memory:").unwrap();
        db.seed_if_new().unwrap();
        db.reset_to_banking_example().unwrap();
        let empty = db.query("SELECT COUNT(*) FROM action_branches WHERE subcode = ''", &[], |r| r.int(0)).unwrap();
        assert_eq!(empty, [0]);
        let rendered = db.render_all_bspec().unwrap();
        assert!(!rendered.contains("(\"\")"), "{}", rendered);
        assert!(rendered.contains("    on RuleViolation(\"insufficient_funds\")\n"), "{}", rendered);
    }

    /// A DB created by the buggy seed is already stamped version 2, so the version-2
    /// conversion never ran on it; version 3 converts its '' subcodes once. Its '' locks are
    /// deliberate `serialized("")` (the seed never stored one) and stay.
    #[test]
    fn version_2_databases_lose_their_empty_subcodes_once() {
        let path = temp_db_path("v2-empty-subcodes");
        {
            let db = Db::open(path.to_str().unwrap()).unwrap();
            db.exec(
                "INSERT INTO layers (id, name) VALUES (1, 'base');
                 INSERT INTO actions (id, layer_id, name, params_decl, distributed_lock) VALUES (1, 1, 'Pay', 'x: int', '');
                 INSERT INTO action_branches (action_id, category, subcode) VALUES (1, 'Ok', '');
                 PRAGMA user_version = 2;",
            )
            .unwrap();
        }
        let db = Db::open(path.to_str().unwrap()).unwrap();
        let rendered = db.render_all_bspec().unwrap();
        assert!(rendered.contains("action Pay(x: int) serialized(\"\") {\n    on Ok\n}"), "{}", rendered);
        assert_eq!(db.query("PRAGMA user_version", &[], |r| r.int(0)).unwrap(), [DATA_VERSION]);
        // Once converted, an `on X("")` stored later is kept on the next start.
        db.exec("UPDATE action_branches SET subcode = '';").unwrap();
        drop(db);
        let db = Db::open(path.to_str().unwrap()).unwrap();
        assert!(db.render_all_bspec().unwrap().contains("    on Ok(\"\")\n"));
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// Upgrading a version-2 DB keeps what a spec imported into it says: a `serialized("")`
    /// lock (NULL would mean "not serialized") and an `on X("")` next to a plain `on X`
    /// (NULL would make two identical `on X` branches, a "duplicate branch" error).
    #[test]
    fn version_2_upgrade_keeps_imported_empty_locks_and_paired_subcodes() {
        let source = "layer base\nresource R { states { A } initial A v: int }\n\
                      action F(r: R) serialized(\"\") {\n\
                        on NotFound on ConcurrencyConflict on ResourceUnavailable on Timeout\n\
                        on Ok\n\
                        on Ok(\"\") { tx locks(r) { r.v = 1 } }\n\
                      }\n";
        let path = temp_db_path("v2-imported-empties");
        let imported = {
            let db = Db::open(path.to_str().unwrap()).unwrap();
            db.import_checked("mig.bspec", &parse_source("mig.bspec", source).unwrap(), || parse_source("mig.bspec", source)).unwrap();
            db.exec("PRAGMA user_version = 2;").unwrap();
            db.render_all_bspec().unwrap()
        };
        let db = Db::open(path.to_str().unwrap()).unwrap();
        let upgraded = db.render_all_bspec().unwrap();
        assert_eq!(upgraded, imported);
        assert!(upgraded.contains("action F(r: R) serialized(\"\") {"), "{}", upgraded);
        check_layer_views("db.bspec", || parse_source("db.bspec", &upgraded), ViewCheck::Semantics).unwrap();
        drop(db);
        let _ = std::fs::remove_file(&path);
    }

    /// Owner (system name, if any) of every action and event of `source`, by name: the
    /// qualifier of a qualified name, else the system of the `system` line before it.
    fn owners(source: &str) -> Vec<(String, Option<String>)> {
        let spec = parse_source("t.bspec", source).unwrap();
        let owner = |name: &str, idx: Option<usize>| Some(stored_owner(&spec, name, idx).to_string()).filter(|o| !o.is_empty());
        let actions = spec.actions.iter().map(|a| (format!("action {}", a.name), owner(&a.name, a.system_idx)));
        let events = spec.events.iter().map(|e| (format!("event {}", e.name), owner(&e.name, e.system_idx)));
        actions.chain(events).collect()
    }

    /// A `system X` line owns every action and event after it in its layer, so the rendering
    /// must not put one before actions or events no system owns. Adding a system used to hand
    /// them to it (and e.g. turn a call passing PII into a `PII_EGRESS`).
    #[test]
    fn adding_a_system_never_changes_the_owner_of_other_actions() {
        let source = "layer base\ngroup InternalSystem\nresource C { states { A } initial A ssn: pii int }\n\
                      action Pay(n: int) { on Ok }\nevent Ping(c: C) { on A }\n\
                      system Core in InternalSystem\naction Core.Keep(c: C) { on Ok { call Pay(c.ssn) } }\n\
                      event Tick(c: C) { on A }\n";
        let db = Db::open(":memory:").unwrap();
        db.import_checked("t.bspec", &parse_source("t.bspec", source).unwrap(), || parse_source("t.bspec", source)).unwrap();
        let expected = owners(source);
        assert_eq!(owners(&db.render_all_bspec().unwrap()), expected);

        db.exec("INSERT INTO systems (layer_id, name, groups_csv) SELECT id, 'Vendor', '' FROM layers;").unwrap();
        let rendered = db.render_all_bspec().unwrap();
        assert_eq!(owners(&rendered), expected, "{}", rendered);
        assert!(rendered.contains("system Vendor"), "{}", rendered);
    }

    /// `action S.H` after a `system T` line is S's: layer resolution takes the owner from
    /// the qualifier. It was stored as T's, so the studio showed it under T and refused to
    /// delete T. DBs written that way are corrected by the version-4 upgrade.
    /// Also checks that qualified declarations before unowned declarations keep their exact
    /// declaration order on round trip, and that `Parser::current_system` on rendered
    /// qualified declarations aligns with S when S is declared in the same layer without
    /// declaring ancestor-only systems in child layers.
    #[test]
    fn qualified_actions_and_events_are_owned_by_their_qualifier() {
        let source = "layer base\nresource R { states { A } initial A }\n\
                      system S\nsystem T\n\
                      action S.H(r: R) { on Ok }\nevent S.E(r: R) { on A }\naction G(r: R) { on Ok }\n";
        let db = Db::open(":memory:").unwrap();
        db.import_checked("t.bspec", &parse_source("t.bspec", source).unwrap(), || parse_source("t.bspec", source)).unwrap();
        let stored = || {
            db.query("SELECT name, system_name FROM actions UNION ALL SELECT name, system_name FROM events ORDER BY 1", &[], |r| (r.text(0), r.text(1)))
                .unwrap()
        };
        let expected = [("G".to_string(), "T".to_string()), ("S.E".to_string(), "S".to_string()), ("S.H".to_string(), "S".to_string())];
        assert_eq!(stored(), expected);
        let rendered = db.render_all_bspec().unwrap();
        assert_eq!(owners(&rendered), owners(source), "{}", rendered);
        let parsed_rendered = parse_source("rendered.bspec", &rendered).unwrap();
        let sh = parsed_rendered.actions.iter().find(|a| a.name == "S.H").unwrap();
        assert_eq!(sh.system_idx.map(|i| parsed_rendered.systems[i].name.as_str()), Some("S"), "{}", rendered);

        // Qualified declarations preceding unowned declarations in both root and child layers
        // keep their exact order without introducing ancestor systems into child layers.
        let mixed = "layer base\nresource R { states { A } initial A }\n\
                     action S.First(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                     action Plain(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                     system S\n\
                     action Owned(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                     layer child refines base\n\
                     action S.ChildQual(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n\
                     action ChildPlain(r: R) { on NotFound on ResourceUnavailable on Timeout on Ok }\n";
        let mixed_db = Db::open(":memory:").unwrap();
        mixed_db
            .import_checked("m.bspec", &parse_source("m.bspec", mixed).unwrap(), || parse_source("m.bspec", mixed))
            .unwrap();
        let mixed_rendered = mixed_db.render_all_bspec().unwrap();
        assert_eq!(owners(&mixed_rendered), owners(mixed), "{}", mixed_rendered);
        let child_part = mixed_rendered.split("layer child refines base").nth(1).unwrap();
        assert!(!child_part.contains("system S"), "ancestor system leaked into child layer:\n{}", mixed_rendered);

        // As an older version stored it: upgraded to the qualifier's system.
        let path = temp_db_path("v3-qualified-owner");
        {
            let old = Db::open(path.to_str().unwrap()).unwrap();
            old.import_checked("t.bspec", &parse_source("t.bspec", source).unwrap(), || parse_source("t.bspec", source)).unwrap();
            old.exec("UPDATE actions SET system_name = 'T'; UPDATE events SET system_name = 'T'; PRAGMA user_version = 3;").unwrap();
        }
        let upgraded = Db::open(path.to_str().unwrap()).unwrap();
        let rows = upgraded
            .query("SELECT name, system_name FROM actions UNION ALL SELECT name, system_name FROM events ORDER BY 1", &[], |r| (r.text(0), r.text(1)))
            .unwrap();
        assert_eq!(rows, expected);
        drop(upgraded);
        let _ = std::fs::remove_file(&path);
    }

    /// Each layer keeps its own subsystem when a spec is stored (as `/api/optimize` does with
    /// the rendered spec), instead of every layer getting the first layer's.
    #[test]
    fn each_layer_keeps_its_subsystem() {
        let source = "subsystem Payments\nlayer base\nresource R { states { A } initial A }\n\
                      subsystem Ledger\nlayer eng refines base\n";
        let db = Db::open(":memory:").unwrap();
        db.import_checked("t.bspec", &parse_source("t.bspec", source).unwrap(), || parse_source("t.bspec", source)).unwrap();
        let subsystems = || db.query("SELECT name, subsystem FROM layers ORDER BY sort_order", &[], |r| (r.text(0), r.text(1))).unwrap();
        let expected = [("base".to_string(), "Payments".to_string()), ("eng".to_string(), "Ledger".to_string())];
        assert_eq!(subsystems(), expected);
        let rendered = db.render_all_bspec().unwrap();
        db.store_exactly(&parse_source("stored.bspec", &rendered).unwrap()).unwrap();
        assert_eq!(subsystems(), expected);
    }

    /// A spec read from several files (as `load` reads them) keeps each layer's own subsystem:
    /// each line is paired with the `layer` line right after it, not by count.
    #[test]
    fn subsystem_lines_of_several_files_go_to_their_layers() {
        let files = [
            ("base.bspec", "subsystem Payments\nlayer base\nresource R { states { A } initial A }\n"),
            ("mid.bspec", "subsystem Ledger\nlayer mid refines base\n"),
            ("eng.bspec", "subsystem Ops\nlayer eng refines mid\n"),
        ];
        let parse_all = || {
            let mut spec = Spec::default();
            for (name, source) in files {
                crate::parser::parse_into_spec(name, source, &mut spec)?;
            }
            Ok(spec)
        };
        let db = Db::open(":memory:").unwrap();
        db.import_checked("base.bspec", &parse_all().unwrap(), parse_all).unwrap();
        let stored = db.query("SELECT name, subsystem FROM layers ORDER BY sort_order", &[], |r| (r.text(0), r.text(1))).unwrap();
        let expected = [("base", "Payments"), ("mid", "Ledger"), ("eng", "Ops")].map(|(l, s)| (l.to_string(), s.to_string()));
        assert_eq!(stored, expected);
    }

    /// `subsystem` lines that cannot be assigned one per layer are refused rather than
    /// storing some layers with another layer's subsystem and dropping the rest. The parser
    /// records which layer each line is right before, so this is exact for a parsed spec
    /// (`load` used to pair lines with layers by count). Lines that all agree apply to every layer.
    #[test]
    fn subsystem_lines_that_cannot_be_assigned_to_layers_are_refused() {
        let import = |source: &str| {
            let db = Db::open(":memory:").unwrap();
            db.import_checked("t.bspec", &parse_source("t.bspec", source).unwrap(), || parse_source("t.bspec", source))
                .map(|()| db.query("SELECT subsystem FROM layers ORDER BY sort_order", &[], |r| r.text(0)).unwrap())
        };
        let check = |source: &str| check_subsystem_lines(&parse_source("t.bspec", source).unwrap());
        let two_for_three = "subsystem Alpha\nlayer l1\nresource R { states { A } initial A }\n\
                             layer l2 refines l1\nsubsystem Beta\nlayer l3 refines l2\n";
        let error = import(two_for_three).unwrap_err();
        assert!(error.contains("layer 'l2' (line 4) has no `subsystem` line before it"), "{}", error);
        // As many lines as layers, but not one before each `layer` line: storing by count
        // gave l1 Alpha, l2 Gamma and l3 Beta.
        let trailing = "layer l1\nsubsystem Alpha\nresource R { states { A } initial A }\n\
                        layer l2 refines l1\nlayer l3 refines l2\nsubsystem Gamma\nsubsystem Beta\n";
        let error = import(trailing).unwrap_err();
        assert!(error.contains("`subsystem Alpha` (line 2) is not right before a `layer` line"), "{}", error);
        assert!(error.contains("layer 'l2' (line 4) has no `subsystem` line before it"), "{}", error);
        assert!(error.contains("`subsystem Beta` (line 7)"), "{}", error);
        assert_eq!(check(trailing), import(trailing).map(drop));
        let reopened = "subsystem A\nlayer l1\nsubsystem B\nlayer l2 refines l1\nsubsystem C\nlayer l1\n";
        assert!(check(reopened).unwrap_err().contains("layer 'l1' gets a second `subsystem` line"));
        let rendered = "subsystem A\nlayer l1\n// comment\nsubsystem B\n// comment\nlayer l2 refines l1\nresource R { states { A } }\n";
        assert_eq!(check(rendered), Ok(()));
        // A reopened layer may carry its only line, or repeat the one it has.
        let on_reopening = "layer l1\nsubsystem B\nlayer l2 refines l1\nsubsystem A\nlayer l1\nresource R { states { A } initial A }\n";
        assert_eq!(import(on_reopening).unwrap(), ["A", "B"]);

        let agreeing = "subsystem Alpha\nlayer l1\nresource R { states { A } initial A }\n\
                        layer l2 refines l1\nsubsystem Alpha\nlayer l3 refines l2\n";
        assert_eq!(import(agreeing).unwrap(), ["Alpha", "Alpha", "Alpha"]);
        assert_eq!(check(agreeing), Ok(()));
        let none = "layer l1\nresource R { states { A } initial A }\nlayer l2 refines l1\n";
        assert_eq!(import(none).unwrap(), ["Main", "Main"]);
    }

    #[test]
    fn init_schema_always_restores_foreign_keys_on_success_and_failure() {
        let fk_enabled = |db: &Db| db.query("PRAGMA foreign_keys", &[], |r| r.int(0)).unwrap()[0];

        // 1. Fresh connection: `init_schema` leaves `PRAGMA foreign_keys = 1`.
        let fresh = Db::connect(":memory:").unwrap();
        fresh.init_schema().unwrap();
        assert_eq!(fk_enabled(&fresh), 1);

        // 2. Existing connection hitting a mid-transaction upgrade failure (`events` lacks its PK):
        //    `init_schema` rolls back AND restores `PRAGMA foreign_keys = 1`.
        let path = temp_db_path("fk-restore");
        {
            let corrupt = Db::connect(path.to_str().unwrap()).unwrap();
            corrupt.exec(include_str!("../tests/db_schemas/76fcec8.sql")).unwrap();
            corrupt
                .exec("DROP TABLE events; CREATE TABLE events (layer_id INTEGER NOT NULL, name TEXT NOT NULL, params_decl TEXT NOT NULL);")
                .unwrap();
            corrupt.exec("PRAGMA foreign_keys = ON;").unwrap();
            assert_eq!(fk_enabled(&corrupt), 1);
            assert!(corrupt.init_schema().is_err());
            assert_eq!(fk_enabled(&corrupt), 1, "foreign_keys remained OFF after failed upgrade");
        }

        // 3. Existing connection hitting `SQLITE_BUSY` on `begin_write`:
        //    `init_schema` preserves contention AND restores `PRAGMA foreign_keys = 1`.
        let holder = Db::connect(path.to_str().unwrap()).unwrap();
        holder.exec("BEGIN EXCLUSIVE;").unwrap();
        let contender = Db::connect(path.to_str().unwrap()).unwrap();
        contender.exec("PRAGMA busy_timeout = 0; PRAGMA foreign_keys = ON;").unwrap();
        assert!(contender.init_schema().is_err());
        assert!(contender.take_contention());
        assert_eq!(fk_enabled(&contender), 1, "foreign_keys remained OFF after contended begin_write");
        holder.rollback();
        drop(contender);
        drop(holder);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn refine_resource_state_maps_preserve_order_and_standalone_entries() {
        let source = "layer base\n\
                      resource Account { states { Active, Inactive } initial Active }\n\
                      layer child refines base\n\
                      refine resource Account {\n\
                          states { Frozen, Closed }\n\
                          map Closed -> Inactive\n\
                          map Frozen -> Active\n\
                      }\n";
        let spec = parse_source("maps.bspec", source).unwrap();
        let db = Db::open(":memory:").unwrap();
        db.import_checked("maps.bspec", &spec, || parse_source("maps.bspec", source))
            .expect("reordered state_maps must round-trip with exact stored_copy fidelity");
        let rendered = db.render_all_bspec().unwrap();
        let closed_pos = rendered.find("map Closed -> Inactive").expect("Closed map present");
        let frozen_pos = rendered.find("map Frozen -> Active").expect("Frozen map present");
        assert!(closed_pos < frozen_pos, "expected Closed map before Frozen map:\n{}", rendered);

        // Unchecked ASTs passed to `store_exactly` with standalone or repeated `map` clauses
        // also survive without silent dropping or reordering.
        let standalone = "layer base\n\
                          resource Account { states { Active, Inactive } initial Active }\n\
                          layer child refines base\n\
                          refine resource Account {\n\
                              states { Frozen }\n\
                              map Extra -> Inactive\n\
                              map Frozen -> Active\n\
                          }\n";
        let standalone_spec = parse_source("standalone.bspec", standalone).unwrap();
        db.store_exactly(&standalone_spec).expect("standalone state_maps preserved by store_exactly");
    }
}
