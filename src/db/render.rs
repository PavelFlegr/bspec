//! Rendering of stored SQLite rows and AST expressions/statements back into `.bspec` text.

use std::collections::{HashMap, HashSet};

use crate::ast::*;

use super::{BindVal, Db};

#[derive(Debug, Clone)]
pub struct LayerRow {
    pub id: i64,
    pub name: String,
    pub parent_name: Option<String>,
    pub subsystem: String,
    pub _sort_order: i64,
}

/// See `Db::rendered_declaration_ids`.
#[derive(Debug, Default)]
pub struct RenderedDeclarationIds {
    pub actions: Vec<i64>,
    pub refinements: Vec<i64>,
    pub events: Vec<i64>,
    pub permissions: Vec<i64>,
}

struct ActionRow {
    id: i64,
    system_name: String,
    name: String,
    is_refinement: bool,
    idempotent: bool,
    idempotency_key: String,
    distributed_lock: Option<String>,
    timeout_ms: Option<i64>,
    params_decl: String,
    return_type: String,
    faults_csv: String,
    calls_csv: String,
    best_effort: bool,
    http_method: Option<String>,
    http_path: Option<String>,
}

struct EventRow {
    id: i64,
    system_name: String,
    name: String,
    idempotent: bool,
    idempotency_key: String,
    params_decl: String,
    calls_csv: String,
    distributed_lock: Option<String>,
}

impl Db {
    pub fn load_layers(&self) -> Result<Vec<LayerRow>, String> {
        self.query(
            "SELECT id, name, parent_name, subsystem, sort_order FROM layers ORDER BY sort_order, id",
            &[],
            |r| LayerRow {
                id: r.int(0),
                name: r.text(1),
                parent_name: r.opt_text(2),
                subsystem: r.text(3),
                _sort_order: r.int(4),
            },
        )
    }

    pub fn render_layer_bspec(&self, layer: &LayerRow) -> Result<String, String> {
        let mut out = String::new();
        out.push_str(&format!("subsystem {}\n", layer.subsystem));
        if let Some(ref p) = layer.parent_name {
            out.push_str(&format!("layer {} refines {}\n\n", layer.name, p));
        } else {
            out.push_str(&format!("layer {}\n\n", layer.name));
        }

        // Groups
        let groups = self.query(
            "SELECT name, parents_csv FROM groups WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1)),
        )?;
        for (name, parents) in groups {
            if parents.trim().is_empty() {
                out.push_str(&format!("group {}\n", name));
            } else {
                out.push_str(&format!("group {} in {}\n", name, parents));
            }
        }
        out.push('\n');

        // Delegations grouped by target_layer
        let dels = self.query(
            "SELECT target_layer, item_kind, item_name, categories FROM delegations WHERE from_layer_id = ? ORDER BY target_layer, id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2), r.text(3)),
        )?;
        let mut cur_target: Option<String> = None;
        for (tgt, kind, name, cats) in dels {
            if cur_target.as_deref() != Some(tgt.as_str()) {
                if cur_target.is_some() {
                    out.push_str("}\n\n");
                }
                out.push_str(&format!("delegate to {} {{\n", tgt));
                cur_target = Some(tgt);
            }
            match kind.as_str() {
                "action" => out.push_str(&format!("    action {} {{ {} }}\n", name, cats)),
                "event" => out.push_str(&format!("    event {}\n", name)),
                "state" => out.push_str(&format!("    state {}\n", name)),
                _ => {}
            }
        }
        if cur_target.is_some() {
            out.push_str("}\n\n");
        }

        // Resources & Refinements
        let resources = self.query(
            "SELECT id, name, is_refinement, initial_state FROM resources WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.int(0), r.text(1), r.int(2) != 0, r.text(3)),
        )?;
        for (rid, name, is_ref, init_st) in resources {
            if is_ref {
                out.push_str(&format!("refine resource {} {{\n", name));
            } else {
                out.push_str(&format!("resource {} {{\n", name));
            }
            let state_rows = self.query(
                "SELECT id, name, mapped_to, is_state, map_order FROM resource_states WHERE resource_id = ? ORDER BY id",
                &[BindVal::Int(rid)],
                |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0, r.opt_int(4)),
            )?;
            let declared_states: Vec<&str> = state_rows
                .iter()
                .filter(|(_, _, _, is_state, _)| *is_state)
                .map(|(_, name, _, _, _)| name.as_str())
                .collect();
            if !declared_states.is_empty() {
                out.push_str(&format!("    states {{ {} }}\n", declared_states.join(", ")));
            }
            if !is_ref && !init_st.is_empty() {
                out.push_str(&format!("    initial {}\n", init_st));
            }
            // Render `map` clauses in authored `map_order` first; rows inserted without an
            // explicit `map_order` (Studio API edits, seed rows, or upgraded older DBs) follow
            // in `id` order.
            let mut maps: Vec<(Option<i64>, i64, &str, &str)> = state_rows
                .iter()
                .filter(|(_, _, mapped, _, _)| !mapped.trim().is_empty())
                .map(|(id, name, mapped, _, map_order)| (*map_order, *id, name.as_str(), mapped.as_str()))
                .collect();
            maps.sort_by_key(|(map_order, id, _, _)| (map_order.is_none(), map_order.unwrap_or(0), *id));
            for (_, _, sn, mapped) in maps {
                out.push_str(&format!("    map {} -> {}\n", sn, mapped));
            }
            let fields = self.query(
                "SELECT name, field_type FROM resource_fields WHERE resource_id = ? ORDER BY id",
                &[BindVal::Int(rid)],
                |r| (r.text(0), r.text(1)),
            )?;
            for (fnm, fty) in fields {
                out.push_str(&format!("    {} : {}\n", fnm, fty));
            }
            let indexes = self.query(
                "SELECT is_unique, columns_csv FROM resource_indexes WHERE resource_id = ? ORDER BY id",
                &[BindVal::Int(rid)],
                |r| (r.int(0) != 0, r.text(1)),
            )?;
            for (is_u, cols) in indexes {
                if is_u {
                    out.push_str(&format!("    unique index ({})\n", cols));
                } else {
                    out.push_str(&format!("    index ({})\n", cols));
                }
            }
            out.push_str("}\n\n");
        }

        // Relations
        let rels = self.query(
            "SELECT name, left_type, right_type FROM relations WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2)),
        )?;
        for (name, lt, rt) in rels {
            out.push_str(&format!("relation {}({}, {})\n", name, lt, rt));
        }
        if !out.ends_with("\n\n") {
            out.push('\n');
        }

        // Rules
        let rules = self.query(
            "SELECT name, body FROM rules WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1)),
        )?;
        for (name, body) in rules {
            out.push_str(&format!("rule {} {{\n    {}\n}}\n\n", name, body));
        }

        // Liveness rules
        let lvs = self.query(
            "SELECT name, res_name, from_state, targets_pipe FROM liveness_rules WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2), r.text(3)),
        )?;
        for (name, rname, fst, tp) in lvs {
            out.push_str(&format!("liveness {} {{\n    {}: {} ~> {}\n}}\n\n", name, rname, fst, tp));
        }

        // Permissions
        let perms = self.query(
            "SELECT name, action_name, params_csv, body FROM permissions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2), r.text(3)),
        )?;
        for (name, act, params, body) in perms {
            out.push_str(&format!(
                "permission {} on {}({}) {{\n    {}\n}}\n\n",
                name, act, params, body
            ));
        }

        // Policies
        let pols = self.query(
            "SELECT res_name, field_name, cond_txt FROM policies WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2)),
        )?;
        if !pols.is_empty() {
            let mut by_res: Vec<(String, Vec<(String, String)>)> = Vec::new();
            for (rn, fnm, cond) in pols {
                if let Some((_, list)) = by_res.iter_mut().find(|(r, _)| *r == rn) {
                    list.push((fnm, cond));
                } else {
                    by_res.push((rn, vec![(fnm, cond)]));
                }
            }
            for (rn, rules) in by_res {
                out.push_str(&format!("policy {} {{\n", rn));
                for (fnm, cond) in rules {
                    out.push_str(&format!("    mutate {} if {}\n", fnm, cond));
                }
                out.push_str("}\n\n");
            }
        }

        // Helper functions
        let fns = self.query(
            "SELECT name, params_decl, body_txt FROM functions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1), r.text(2)),
        )?;
        for (name, params, body_txt) in fns {
            if body_txt.trim().is_empty() {
                out.push_str(&format!("fn {}({}) {{}}\n\n", name, params));
            } else {
                out.push_str(&format!("fn {}({}) {{\n", name, params));
                for line in body_txt.lines() {
                    if line.trim().is_empty() {
                        out.push('\n');
                    } else {
                        out.push_str(&format!("    {}\n", line));
                    }
                }
                out.push_str("}\n\n");
            }
        }

        // A `system X` line makes X `Parser::current_system` for every unqualified action and
        // event after it up to the next `layer` line. Therefore:
        // - any unowned unqualified declaration (and any qualified/refinement declaration
        //   originally ordered before the last unowned unqualified one) is rendered BEFORE
        //   `render_systems`, with `current_system` still `None`;
        // - `render_systems` then emits every system declared in this layer in `id` order;
        // - remaining declarations follow, with `push_owner_line` keeping `active_system`
        //   aligned (including switching to a qualified declaration's system when that system
        //   is declared in this layer, without introducing ancestor-only systems here).
        let systems = self.query(
            "SELECT name, groups_csv FROM systems WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1)),
        )?;
        let layer_systems: HashSet<&str> = systems.iter().map(|(n, _)| n.as_str()).collect();

        let (actions_before, actions_after, mut branches_of) = self.load_partitioned_actions(layer.id)?;
        let (events_before, events_after, mut handlers_of) = self.load_partitioned_events(layer.id)?;

        let mut no_active_system: Option<String> = None;
        render_action_slice(&actions_before, &mut branches_of, &layer_systems, false, &mut no_active_system, &mut out);
        render_event_slice(&events_before, &mut handlers_of, &layer_systems, false, &mut no_active_system, &mut out);

        let mut active_system = render_systems_slice(&systems, &mut out);

        render_action_slice(&actions_after, &mut branches_of, &layer_systems, true, &mut active_system, &mut out);
        render_event_slice(&events_after, &mut handlers_of, &layer_systems, true, &mut active_system, &mut out);

        Ok(out)
    }

    fn load_partitioned_actions(
        &self,
        layer_id: i64,
    ) -> Result<(Vec<ActionRow>, Vec<ActionRow>, HashMap<i64, Vec<(String, Option<String>, String, String)>>), String> {
        let rows = self.query(
            "SELECT id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, params_decl, return_type, faults_csv, calls_csv, best_effort, http_method, http_path FROM actions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| ActionRow {
                id: r.int(0),
                system_name: r.text(1),
                name: r.text(2),
                is_refinement: r.int(3) != 0,
                idempotent: r.int(4) != 0,
                idempotency_key: r.text(5),
                distributed_lock: r.opt_text(6),
                timeout_ms: r.opt_int(7),
                params_decl: r.text(8),
                return_type: r.text(9),
                faults_csv: r.text(10),
                calls_csv: r.text(11),
                best_effort: r.int(12) != 0,
                http_method: r.opt_text(13),
                http_path: r.opt_text(14),
            },
        )?;
        let branches_of = self.query_grouped(
            "SELECT b.action_id, b.category, b.subcode, b.spawns_csv, b.body_txt FROM action_branches b JOIN actions a ON a.id = b.action_id WHERE a.layer_id = ? ORDER BY b.sort_order, b.id",
            &[BindVal::Int(layer_id)],
            |r| (r.text(1), r.opt_text(2), r.text(3), r.text(4)),
        )?;
        let last_unowned = rows
            .iter()
            .filter(|a| !a.is_refinement && a.system_name.trim().is_empty() && !a.name.contains('.'))
            .map(|a| a.id)
            .max();
        let (before, after) = rows
            .into_iter()
            .partition(|a| goes_before_systems(a.is_refinement, &a.system_name, &a.name, a.id, last_unowned));
        Ok((before, after, branches_of))
    }

    fn load_partitioned_events(
        &self,
        layer_id: i64,
    ) -> Result<(Vec<EventRow>, Vec<EventRow>, HashMap<i64, Vec<(String, String, String, String)>>), String> {
        let rows = self.query(
            "SELECT id, system_name, name, idempotent, idempotency_key, params_decl, calls_csv, distributed_lock FROM events WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| EventRow {
                id: r.int(0),
                system_name: r.text(1),
                name: r.text(2),
                idempotent: r.int(3) != 0,
                idempotency_key: r.text(4),
                params_decl: r.text(5),
                calls_csv: r.text(6),
                distributed_lock: r.opt_text(7),
            },
        )?;
        let handlers_of = self.query_grouped(
            "SELECT h.event_id, h.state_name, h.calls_csv, h.spawns_csv, h.body_txt FROM event_handlers h JOIN events e ON e.id = h.event_id WHERE e.layer_id = ? ORDER BY h.sort_order, h.id",
            &[BindVal::Int(layer_id)],
            |r| (r.text(1), r.text(2), r.text(3), r.text(4)),
        )?;
        let last_unowned = rows
            .iter()
            .filter(|e| e.system_name.trim().is_empty() && !e.name.contains('.'))
            .map(|e| e.id)
            .max();
        let (before, after) = rows
            .into_iter()
            .partition(|e| goes_before_systems(false, &e.system_name, &e.name, e.id, last_unowned));
        Ok((before, after, handlers_of))
    }

    /// The row ids of a layer's actions, `refine action`s, events and permissions, each list
    /// in the exact order `render_layer_bspec` writes them.
    pub fn rendered_declaration_ids(&self, layer_id: i64) -> Result<RenderedDeclarationIds, String> {
        let action_rows = self.query(
            "SELECT id, system_name, name, is_refinement FROM actions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0),
        )?;
        let last_unowned_action = action_rows
            .iter()
            .filter(|(_, sys, name, is_ref)| !*is_ref && sys.trim().is_empty() && !name.contains('.'))
            .map(|(id, _, _, _)| *id)
            .max();
        let (act_before, act_after): (Vec<_>, Vec<_>) = action_rows
            .into_iter()
            .partition(|(id, sys, name, is_ref)| goes_before_systems(*is_ref, sys, name, *id, last_unowned_action));

        let mut actions = Vec::new();
        let mut refinements = Vec::new();
        for (id, _, _, is_refinement) in act_before.into_iter().chain(act_after) {
            if is_refinement {
                refinements.push(id);
            } else {
                actions.push(id);
            }
        }

        let event_rows = self.query(
            "SELECT id, system_name, name FROM events WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| (r.int(0), r.text(1), r.text(2)),
        )?;
        let last_unowned_event = event_rows
            .iter()
            .filter(|(_, sys, name)| sys.trim().is_empty() && !name.contains('.'))
            .map(|(id, _, _)| *id)
            .max();
        let (ev_before, ev_after): (Vec<_>, Vec<_>) = event_rows
            .into_iter()
            .partition(|(id, sys, name)| goes_before_systems(false, sys, name, *id, last_unowned_event));
        let events = ev_before.into_iter().chain(ev_after).map(|(id, _, _)| id).collect();

        let permissions = self.query(
            "SELECT id FROM permissions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| r.int(0),
        )?;
        Ok(RenderedDeclarationIds { actions, refinements, events, permissions })
    }

    pub fn render_all_bspec(&self) -> Result<String, String> {
        let layers = self.load_layers()?;
        let mut all = String::new();
        for l in &layers {
            all.push_str(&self.render_layer_bspec(l)?);
        }
        Ok(all)
    }
}

/// Whether a row must (or may safely) be rendered before the layer's `system` lines so both
/// unowned declarations keep `Parser::current_system == None` and qualified/refinement rows
/// preceding the last unowned declaration preserve their relative declaration order.
fn goes_before_systems(
    is_refinement: bool,
    system_name: &str,
    name: &str,
    id: i64,
    last_unowned_id: Option<i64>,
) -> bool {
    let is_unowned_unqualified = !is_refinement && system_name.trim().is_empty() && !name.contains('.');
    if is_unowned_unqualified {
        return true;
    }
    let Some(max_unowned) = last_unowned_id else {
        return false;
    };
    (is_refinement || name.contains('.')) && id < max_unowned
}

/// Emits the layer's `system` declarations and returns `Parser::current_system` at the end.
fn render_systems_slice(systems: &[(String, String)], out: &mut String) -> Option<String> {
    let mut last_system = None;
    for (name, grps) in systems {
        if grps.trim().is_empty() {
            out.push_str(&format!("system {}\n", name));
        } else {
            out.push_str(&format!("system {} in {}\n", name, grps));
        }
        last_system = Some(name.clone());
    }
    if !systems.is_empty() {
        out.push('\n');
    }
    last_system
}

/// Emits a `system` line when needed after `render_systems` so `Parser::current_system` matches
/// the declaration's owner:
/// - unqualified owned declarations always get their owning `system` when not already active;
/// - qualified declarations (`S.H`) get `system S` only when `S` is already declared in this
///   layer (aligning `Parser::current_system` with `S` without introducing ancestor-only
///   systems into a child layer).
fn push_owner_line(
    owner: &str,
    decl_name: &str,
    layer_systems: &HashSet<&str>,
    active_system: &mut Option<String>,
    out: &mut String,
) {
    if let Some((qualifier, _)) = decl_name.split_once('.') {
        if layer_systems.contains(qualifier) && active_system.as_deref() != Some(qualifier) {
            out.push_str(&format!("system {}\n", qualifier));
            *active_system = Some(qualifier.to_string());
        }
        return;
    }
    let trimmed = owner.trim();
    if !trimmed.is_empty() && active_system.as_deref() != Some(trimmed) {
        out.push_str(&format!("system {}\n", trimmed));
        *active_system = Some(trimmed.to_string());
    }
}

fn render_action_slice(
    actions: &[ActionRow],
    branches_of: &mut HashMap<i64, Vec<(String, Option<String>, String, String)>>,
    layer_systems: &HashSet<&str>,
    emit_owners: bool,
    active_system: &mut Option<String>,
    out: &mut String,
) {
    for a in actions {
        if emit_owners && !a.is_refinement {
            push_owner_line(&a.system_name, &a.name, layer_systems, active_system, out);
        }
        let idem_clause = if a.idempotent {
            if a.idempotency_key.trim().is_empty() {
                " idempotent".to_string()
            } else {
                format!(" idempotent by({})", a.idempotency_key.trim())
            }
        } else {
            String::new()
        };
        let ser_clause = serialized_clause(&a.name, a.distributed_lock.as_deref());
        let best_effort_clause = if a.best_effort { " best_effort" } else { "" };
        let to_clause = match a.timeout_ms {
            Some(ms) => format!(" timeout {}ms", ms),
            None => String::new(),
        };
        let ret_clause = if a.return_type.trim().is_empty() {
            String::new()
        } else {
            format!(" -> {}", a.return_type.trim())
        };
        let faults_clause = if a.faults_csv.trim().is_empty() {
            String::new()
        } else {
            format!(" faults {{ {} }}", a.faults_csv.trim())
        };
        let calls_clause = if a.calls_csv.trim().is_empty() {
            String::new()
        } else {
            format!(" calls {}", a.calls_csv.trim())
        };
        let http_clause = match (&a.http_method, &a.http_path) {
            (Some(m), Some(p)) => format!(" http {} {}", m, string_literal(p)),
            _ => String::new(),
        };
        if a.is_refinement {
            out.push_str(&format!(
                "refine action {}{}{}{}{}{}{}{} {{\n",
                a.name,
                idem_clause,
                ser_clause,
                best_effort_clause,
                to_clause,
                http_clause,
                faults_clause,
                calls_clause
            ));
        } else {
            out.push_str(&format!(
                "action {}({}){}{}{}{}{}{}{}{} {{\n",
                a.name,
                a.params_decl,
                ret_clause,
                idem_clause,
                ser_clause,
                best_effort_clause,
                to_clause,
                http_clause,
                faults_clause,
                calls_clause
            ));
        }
        for (cat, sub, sp, body_txt) in branches_of.remove(&a.id).unwrap_or_default() {
            out.push_str(&format!("    on {}", cat));
            if let Some(sub) = sub {
                out.push_str(&format!("({})", string_literal(&sub)));
            }
            if !sp.trim().is_empty() {
                out.push_str(&format!(" spawns {}", sp.trim()));
            }
            if !body_txt.trim().is_empty() {
                out.push_str(" {\n");
                for line in body_txt.lines() {
                    if !line.trim().is_empty() {
                        out.push_str(&format!("        {}\n", line));
                    }
                }
                out.push_str("    }");
            }
            out.push('\n');
        }
        out.push_str("}\n\n");
    }
}

fn render_event_slice(
    events: &[EventRow],
    handlers_of: &mut HashMap<i64, Vec<(String, String, String, String)>>,
    layer_systems: &HashSet<&str>,
    emit_owners: bool,
    active_system: &mut Option<String>,
    out: &mut String,
) {
    for e in events {
        if emit_owners {
            push_owner_line(&e.system_name, &e.name, layer_systems, active_system, out);
        }
        let idem_clause = if e.idempotent {
            if e.idempotency_key.trim().is_empty() {
                " idempotent".to_string()
            } else {
                format!(" idempotent by({})", e.idempotency_key.trim())
            }
        } else {
            String::new()
        };
        let calls_clause = if e.calls_csv.trim().is_empty() {
            String::new()
        } else {
            format!(" calls {}", e.calls_csv.trim())
        };
        let ser_clause = serialized_clause(&e.name, e.distributed_lock.as_deref());
        out.push_str(&format!(
            "event {}({}){}{}{} {{\n",
            e.name, e.params_decl, idem_clause, ser_clause, calls_clause
        ));
        for (st, cl, sp, body_txt) in handlers_of.remove(&e.id).unwrap_or_default() {
            out.push_str(&format!("    on {}", st));
            if !cl.trim().is_empty() {
                out.push_str(&format!(" calls {}", cl.trim()));
            }
            if !sp.trim().is_empty() {
                out.push_str(&format!(" spawns {}", sp.trim()));
            }
            if !body_txt.trim().is_empty() {
                out.push_str(" {\n");
                for line in body_txt.lines() {
                    if !line.trim().is_empty() {
                        out.push_str(&format!("        {}\n", line));
                    }
                }
                out.push_str("    }");
            }
            out.push('\n');
        }
        out.push_str("}\n\n");
    }
}

/// Renders a stored `distributed_lock` (NULL: none). The parser stores a bare `serialized`
/// as `self:<name>`, so only that exact value may be written back in the bare form. Any
/// other name is written verbatim: `"k "` and `"k"` are different locks, and `""` is a lock.
fn serialized_clause(decl_name: &str, distributed_lock: Option<&str>) -> String {
    match distributed_lock {
        None => String::new(),
        Some(lock) if lock == format!("self:{}", decl_name) => " serialized".to_string(),
        Some(lock) => format!(" serialized({})", string_literal(lock)),
    }
}

/// A string as a `.bspec` string literal. The lexer has no escape sequences: a literal is
/// everything between two quotes on one line, so every string the parser produced (no `"`,
/// no line break) is written back exactly. Others cannot come from a parsed spec; their
/// offending characters are replaced so the rendered spec still parses (and the stored-copy
/// comparison of `import_checked` reports the difference).
fn string_literal(text: &str) -> String {
    let body: String = text
        .chars()
        .map(|c| {
            if c == '"' || (c as u32) < 0x20 || c == '\x7f' {
                '?'
            } else {
                c
            }
        })
        .collect();
    format!("\"{}\"", body)
}

pub(super) fn format_value_type(ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "int".to_string(),
        ValueType::Bool => "bool".to_string(),
        ValueType::Key => "key".to_string(),
        ValueType::Actor => "ref Actor".to_string(),
        ValueType::Resource { name, .. } => format!("ref {}", name),
        _ => "int".to_string(),
    }
}

pub(super) fn format_param_type(ty: &ValueType) -> String {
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

pub(super) fn format_params(params: &[ParamDecl]) -> String {
    params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_param_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn format_stmts(stmts: &[Stmt], indent: usize) -> String {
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
                    let fstr: Vec<String> = fields
                        .iter()
                        .map(|(k, v)| format!("{}: {}", k, format_expr(v)))
                        .collect();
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
                    let fstr: Vec<String> = fields
                        .iter()
                        .map(|(k, v)| format!("{}: {}", k, format_expr(v)))
                        .collect();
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
                let hdr = match label {
                    Some(lbl) => format!("{}tx {}{} {{\n", pad, string_literal(lbl), lock_clause),
                    None => format!("{}tx{} {{\n", pad, lock_clause),
                };
                let mut block = hdr;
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

/// ` by(col, col2 == value, ...)`, or nothing without filters. The compared values are
/// part of the query's meaning, so they must survive the round trip.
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

/// Binding strength of the parser's expression levels, loosest first (see `parser.rs`:
/// `parse_implies` .. `parse_postfix`). A subexpression needs parentheses only when it binds
/// more loosely than the position it appears in requires.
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

/// Where a subexpression is rendered: the loosest level that may appear there unparenthesized,
/// and whether anything of the enclosing expression follows it. A quantifier body extends as
/// far right as possible, so a quantifier followed by more input must be parenthesized:
/// `(forall a: A => p) and q` must not re-parse as `forall a: A => (p and q)`.
#[derive(Clone, Copy)]
struct ExprSlot {
    min_prec: Prec,
    rightmost: bool,
}

impl ExprSlot {
    /// A complete expression that ends at a delimiter (end of line, `,`, `)`, `{`).
    const WHOLE: ExprSlot = ExprSlot { min_prec: Prec::Implies, rightmost: true };

    /// The left operand of a binary operator: something always follows it.
    fn left(min_prec: Prec) -> ExprSlot {
        ExprSlot { min_prec, rightmost: false }
    }

    /// The right operand: it ends wherever the whole operator expression ends.
    fn right(self, min_prec: Prec) -> ExprSlot {
        ExprSlot { min_prec, rightmost: self.rightmost }
    }
}

/// Renders an expression with only the parentheses its structure needs. Parenthesizing every
/// operator would add a nesting level per operator, so a valid spec near the parser's nesting
/// limit would be refused when it is re-parsed after a round trip through the DB.
pub(super) fn format_expr(e: &Expr) -> String {
    let mut out = String::new();
    write_expr(&mut out, e, ExprSlot::WHOLE);
    out
}

fn write_expr(out: &mut String, e: &Expr, slot: ExprSlot) {
    let needs_parens = expr_prec(e) < slot.min_prec || (is_quantifier(e) && !slot.rightmost);
    if needs_parens {
        out.push('(');
        write_expr_bare(out, e, ExprSlot::WHOLE);
        out.push(')');
    } else {
        write_expr_bare(out, e, slot);
    }
}

fn is_quantifier(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Quant { .. })
}

/// The parser level that produces this expression without parentheses.
fn expr_prec(e: &Expr) -> Prec {
    match &e.kind {
        ExprKind::Binary { op, .. } => binary_prec(*op),
        ExprKind::InGroup { .. } => Prec::Compare,
        ExprKind::Unary { .. } => Prec::Unary,
        // `-5` is parsed by the unary level (as a folded literal).
        ExprKind::IntLit(n) if *n < 0 => Prec::Unary,
        _ => Prec::Postfix,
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

fn binary_symbol(op: BinaryOp) -> &'static str {
    match op {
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
    }
}

/// Minimum levels of a binary operator's (left, right) operands, mirroring the parser:
/// `->` is right-associative, comparisons do not chain, the other operators are
/// left-associative.
fn operand_precs(op: BinaryOp) -> (Prec, Prec) {
    match binary_prec(op) {
        Prec::Implies => (Prec::Or, Prec::Implies),
        Prec::Or => (Prec::Or, Prec::And),
        Prec::And => (Prec::And, Prec::Compare),
        Prec::Compare => (Prec::Add, Prec::Add),
        Prec::Add => (Prec::Add, Prec::Mul),
        _ => (Prec::Mul, Prec::Unary),
    }
}

/// Renders `e` itself, assuming the caller already decided it needs no parentheses.
fn write_expr_bare(out: &mut String, e: &Expr, slot: ExprSlot) {
    match &e.kind {
        ExprKind::IntLit(n) => out.push_str(&n.to_string()),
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
            // `-5` would re-parse as a folded literal and `--x` would not lex as two
            // minus signs, so a negated literal or negation keeps its parentheses.
            let operand_slot = slot.right(Prec::Unary);
            let keep_parens = *op == UnaryOp::Neg
                && matches!(operand.kind, ExprKind::IntLit(_) | ExprKind::Unary { op: UnaryOp::Neg, .. });
            if keep_parens {
                out.push('(');
                write_expr_bare(out, operand, ExprSlot::WHOLE);
                out.push(')');
            } else {
                write_expr(out, operand, operand_slot);
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (lhs_prec, rhs_prec) = operand_precs(*op);
            write_expr(out, lhs, ExprSlot::left(lhs_prec));
            out.push(' ');
            out.push_str(binary_symbol(*op));
            out.push(' ');
            write_expr(out, rhs, slot.right(rhs_prec));
        }
        ExprKind::Quant { is_forall, var_name, res_name, body, .. } => {
            out.push_str(if *is_forall { "forall " } else { "exists " });
            out.push_str(var_name);
            out.push_str(": ");
            out.push_str(res_name);
            out.push_str(" => ");
            write_expr(out, body, ExprSlot::WHOLE);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_literal_sanitizes_quotes_and_all_ascii_control_chars_for_lexer() {
        assert_eq!(string_literal("ok-lock:1"), "\"ok-lock:1\"");
        assert_eq!(
            string_literal("a\"b\tc\0d\x1fe\x7ff\ng\rh"),
            "\"a?b?c?d?e?f?g?h\""
        );
        let spec_src = format!(
            "layer base\naction Run() serialized({}) {{ on ResourceUnavailable on Timeout on Ok }}\n",
            string_literal("bad\t\0\x7f\"lock")
        );
        let parsed = crate::db::parse_source("sanitized.bspec", &spec_src)
            .expect("rendered string literal must always lex and parse");
        assert_eq!(
            parsed.actions[0].distributed_lock.as_deref(),
            Some("bad????lock")
        );
    }
}
