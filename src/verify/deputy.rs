//! Check 10c: Confused-Deputy / Privilege Escalation (`CONFUSED_DEPUTY`).

use super::{json_escape_str, push_unique, summary, symexec, walk_stmts, Env, Val, Verifier};
use crate::ast::*;
use crate::smt::{BoolExpr, LinExpr, SatResult, Solver};

/// How an action writes one of its arguments, ordered by lattice severity (`None < Credit <
/// Undecided < Debit`). `Undecided` arises only when an SMT query answers `SatResult::Unknown`
/// and no aliasing proves a real `Debit`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum ArgWrite {
    None,
    Credit,
    Undecided,
    Debit,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum FlowOwner {
    Action(usize),
    Event(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ArgRow {
    Param(usize),
    ParamRef(usize, usize),
}

#[derive(Clone)]
enum DeputyArg {
    Row(ArgRow),
    Selected(usize, String),
    Other,
}

struct DeputyCallSite {
    target: FlowOwner,
    args: Vec<DeputyArg>,
    loc: SrcLoc,
}

#[derive(Clone, Default)]
struct DeputyFlow {
    args: Vec<(ArgRow, ArgWrite)>,
    via_calls: Vec<(ArgRow, ArgWrite)>,
    /// Resource types selected by value that this flow debits (`Debit` or `Undecided`).
    selected_debits: Vec<(usize, ArgWrite)>,
}

struct DeputyFlows {
    action_count: usize,
    flows: Vec<DeputyFlow>,
}

impl DeputyFlows {
    fn of(&self, owner: FlowOwner) -> &DeputyFlow {
        match owner {
            FlowOwner::Action(a) => &self.flows[a],
            FlowOwner::Event(e) => &self.flows[self.action_count + e],
        }
    }

    fn selected_debits_at(&self, verifier: &Verifier, site: &DeputyCallSite) -> Vec<(usize, String, ArgWrite)> {
        let target = self.of(site.target);
        let target_name = match site.target {
            FlowOwner::Action(a) => &verifier.spec.actions[a].name,
            FlowOwner::Event(e) => &verifier.spec.events[e].name,
        };
        let mut debits: Vec<(usize, String, ArgWrite)> = target
            .selected_debits
            .iter()
            .map(|&(t, w)| (t, format!("selected inside {}", target_name), w))
            .collect();
        for &(row, w) in &target.args {
            if !matches!(w, ArgWrite::Debit | ArgWrite::Undecided) {
                continue;
            }
            let (ArgRow::Param(p) | ArgRow::ParamRef(p, _)) = row;
            let Some(DeputyArg::Selected(t, name)) = site.args.get(p) else { continue };
            match row {
                ArgRow::Param(_) => debits.push((*t, name.clone(), w)),
                ArgRow::ParamRef(_, f) => {
                    if let Some(referenced) = summary_ref_target(verifier.spec, *t, f) {
                        debits.push((referenced, format!("{}.{}", name, verifier.spec.resources[*t].fields[f].name), w));
                    }
                }
            }
        }
        debits
    }
}

fn join_arg_write(writes: &mut Vec<(ArgRow, ArgWrite)>, row: ArgRow, w: ArgWrite) -> bool {
    match writes.iter_mut().find(|(r, _)| *r == row) {
        Some((_, existing)) if *existing >= w => false,
        Some((_, existing)) => {
            *existing = w;
            true
        }
        None => {
            writes.push((row, w));
            true
        }
    }
}

fn join_selected_debit(debits: &mut Vec<(usize, ArgWrite)>, ridx: usize, w: ArgWrite) -> bool {
    if !matches!(w, ArgWrite::Debit | ArgWrite::Undecided) {
        return false;
    }
    match debits.iter_mut().find(|(t, _)| *t == ridx) {
        Some((_, existing)) if *existing >= w => false,
        Some((_, existing)) => {
            *existing = w;
            true
        }
        None => {
            debits.push((ridx, w));
            true
        }
    }
}

fn summary_ref_target(spec: &Spec, ridx: usize, field: usize) -> Option<usize> {
    match spec.resources.get(ridx)?.fields.get(field)?.ty {
        ValueType::Resource { res_idx: Some(t), .. } => Some(t),
        _ => None,
    }
}

fn deputy_requirements(typed: &[(ArgRow, ArgWrite)], undecided_as_debit: bool) -> Vec<Vec<ArgRow>> {
    let counts_as_debit = |w: ArgWrite| w == ArgWrite::Debit || (undecided_as_debit && w == ArgWrite::Undecided);
    let debited: Vec<ArgRow> = typed.iter().filter(|(_, w)| counts_as_debit(*w)).map(|(r, _)| *r).collect();
    let written: Vec<ArgRow> = typed.iter().filter(|(_, w)| *w != ArgWrite::None).map(|(r, _)| *r).collect();
    if !debited.is_empty() {
        debited.iter().map(|&r| vec![r]).collect()
    } else if !written.is_empty() {
        vec![written]
    } else {
        vec![typed.iter().map(|(r, _)| *r).filter(|r| matches!(r, ArgRow::Param(_))).collect()]
    }
}

#[derive(Clone)]
pub(super) struct RowWrite {
    row: String,
    write: ArgWrite,
    loc: SrcLoc,
}

struct RowRelaxation {
    row_args: Vec<(String, usize)>,
    ints: std::collections::HashMap<(usize, usize), usize>,
    relations: std::collections::HashMap<(usize, String, String), usize>,
}

impl RowRelaxation {
    fn new(names: &[String], params: &[ParamDecl]) -> Self {
        let row_args = names
            .iter()
            .zip(params)
            .enumerate()
            .filter(|(_, (_, p))| matches!(p.ty, ValueType::Resource { .. }))
            .map(|(k, (name, _))| (name.clone(), k))
            .collect();
        RowRelaxation { row_args, ints: Default::default(), relations: Default::default() }
    }

    fn mentions_row_arg(&self, e: &Expr) -> bool {
        self.row_args.iter().any(|(name, _)| Verifier::expr_mentions_ident(e, name))
    }

    fn row_arg(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Ident { name, .. } => self.row_args.iter().find(|(n, _)| n == name).map(|&(_, k)| k),
            _ => None,
        }
    }

    fn field(&mut self, solver: &mut Solver, k: usize, f: usize) -> LinExpr {
        LinExpr::var(*self.ints.entry((k, f)).or_insert_with(|| solver.fresh_int()))
    }

    fn relation(&mut self, solver: &mut Solver, rel: usize, a: &str, b: &str) -> BoolExpr {
        BoolExpr::Var(*self.relations.entry((rel, a.to_string(), b.to_string())).or_insert_with(|| solver.fresh_bool()))
    }
}

struct CreatedRow {
    var_name: Option<String>,
    ridx: usize,
    slot: usize,
    env_len: usize,
    state_init: Option<Expr>,
    field_inits: Vec<(usize, Expr)>,
}

struct ClassifyRun {
    param_rows: Option<Vec<usize>>,
    abstract_row_atoms: bool,
    debits_conclusive: bool,
    permission_params: Vec<bool>,
    fresh_permission: Option<BoolExpr>,
    created_rows: Vec<CreatedRow>,
    memo: WriteMemo,
}

#[derive(Default)]
struct WriteMemo {
    settled: Vec<Option<ArgWrite>>,
    by_query: std::collections::HashMap<QueryKey, ArgWrite>,
}

type QueryKey = (usize, Vec<usize>, Vec<usize>);

impl WriteMemo {
    fn settled_at(&self, ordinal: usize) -> Option<ArgWrite> {
        self.settled.get(ordinal).copied().flatten()
    }

    fn record(&mut self, ordinal: usize, write: ArgWrite) {
        if self.settled.len() <= ordinal {
            self.settled.resize(ordinal + 1, None);
        }
        // Only a confirmed `Debit` settles across aliasings; an `Undecided` write leaves later
        // aliasings free to prove a `Debit`.
        if write == ArgWrite::Debit {
            self.settled[ordinal] = Some(ArgWrite::Debit);
        }
    }

    fn settle_credits(&mut self, writes: &[RowWrite]) {
        if self.settled.len() < writes.len() {
            self.settled.resize(writes.len(), None);
        }
        for (ordinal, w) in writes.iter().enumerate() {
            if w.write == ArgWrite::Credit {
                self.settled[ordinal] = Some(ArgWrite::Credit);
            }
        }
    }

    fn all_settled(&self) -> bool {
        self.settled.iter().all(Option::is_some)
    }
}

struct WrittenCells<'r> {
    rows: &'r [(String, usize)],
    env: &'r Env,
    concrete_rows: bool,
    scope: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum RowAlias {
    Same,
    Maybe,
    Distinct,
}

impl WrittenCells<'_> {
    fn reads_written(&self, spec: &Spec, written: &[(String, String)], expr: &Expr, assigned: Option<(&str, &str)>) -> bool {
        if written.is_empty() {
            return false;
        }
        let mut reads = Vec::new();
        collect_field_reads(expr, &mut reads);
        reads.iter().any(|&(read_row, read_field)| {
            let is_assigned_cell =
                assigned.is_some_and(|(target, field)| field == read_field && self.alias(spec, read_row, target) == RowAlias::Same);
            !is_assigned_cell
                && written.iter().any(|(written_row, written_field)| {
                    written_field == read_field && self.alias(spec, read_row, written_row) != RowAlias::Distinct
                })
        })
    }

    fn alias(&self, spec: &Spec, x: &str, y: &str) -> RowAlias {
        if x == y {
            return RowAlias::Same;
        }
        let res_by_name = |name: &str| spec.resources.iter().position(|r| r.name == name);
        let type_of = |name: &str| {
            Verifier::row_var_res(self.rows, name)
                .or_else(|| name.strip_prefix("new ").and_then(res_by_name))
                .or_else(|| res_by_name(name))
        };
        match (type_of(x), type_of(y)) {
            (Some(tx), Some(ty)) if tx != ty => return RowAlias::Distinct,
            (Some(_), Some(_)) => {}
            _ => return RowAlias::Maybe,
        }
        match (self.concrete_slot(x), self.concrete_slot(y)) {
            (Some(sx), Some(sy)) if sx >= 0 && sx == sy => RowAlias::Same,
            (Some(_), Some(_)) => RowAlias::Distinct,
            _ => RowAlias::Maybe,
        }
    }

    fn concrete_slot(&self, name: &str) -> Option<i64> {
        if name.starts_with("new ") {
            return Some(-1);
        }
        // Created rows live at `slot >= scope` even during the abstract-row pass, so `let o = create R {...}`
        // remains distinct from the quantifier tag `"new R"` (`-1`) instead of dropping conditions on `o`.
        match self.env.vars.iter().rev().find(|(n, _)| n == name) {
            Some((_, Val::Int(slot)))
                if slot.terms.is_empty() && (self.concrete_rows || slot.constant >= self.scope as i64) =>
            {
                Some(slot.constant)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
struct WritePath {
    conditions: Vec<(Expr, bool)>,
    read_in: Vec<usize>,
    written: Vec<(String, String)>,
    tx_depth: usize,
    epoch: usize,
    epochs_used: usize,
}

impl WritePath {
    fn assume(&mut self, cond: &Expr) {
        match &cond.kind {
            ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
                self.assume(lhs);
                self.assume(rhs);
            }
            _ => self.push_condition(cond, true),
        }
    }

    fn push_condition(&mut self, cond: &Expr, holds: bool) {
        self.conditions.push((cond.clone(), holds));
        self.read_in.push(self.epoch);
    }

    fn truncate_conditions(&mut self, len: usize) {
        self.conditions.truncate(len);
        self.read_in.truncate(len);
    }

    fn start_new_epoch(&mut self) {
        self.epochs_used += 1;
        self.epoch = self.epochs_used;
    }

    fn commit_if_outside_tx(&mut self) {
        if self.tx_depth == 0 {
            self.start_new_epoch();
        }
    }

    fn condition_is_stale(&self, i: usize) -> bool {
        if self.read_in[i] == self.epoch {
            return false;
        }
        let mut reads = Vec::new();
        collect_field_reads(&self.conditions[i].0, &mut reads);
        !reads.is_empty()
    }
}

fn stmts_pass_commit(stmts: &[Stmt], in_tx: bool, callee_commits: &dyn Fn(&str) -> bool) -> bool {
    if in_tx {
        return false;
    }
    stmts.iter().any(|st| match &st.kind {
        StmtKind::Tx { .. }
        | StmtKind::Assign { .. }
        | StmtKind::Delete { .. }
        | StmtKind::Create { .. }
        | StmtKind::Upsert { .. } => true,
        StmtKind::Call { callee, .. } | StmtKind::LetCall { callee, .. } => callee_commits(callee),
        StmtKind::If { then_body, else_body, .. } => {
            stmts_pass_commit(then_body, in_tx, callee_commits) || stmts_pass_commit(else_body, in_tx, callee_commits)
        }
        StmtKind::ForQuery { body, .. } => stmts_pass_commit(body, in_tx, callee_commits),
        _ => false,
    })
}

fn conjuncts_of<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &expr.kind {
        ExprKind::Binary { op: BinaryOp::And, lhs, rhs } => {
            conjuncts_of(lhs, out);
            conjuncts_of(rhs, out);
        }
        _ => out.push(expr),
    }
}

fn collect_field_reads<'e>(expr: &'e Expr, out: &mut Vec<(&'e str, &'e str)>) {
    collect_field_reads_scoped(expr, &mut Vec::new(), out);
}

fn collect_field_reads_scoped<'e>(expr: &'e Expr, quantified: &mut Vec<(&'e str, &'e str)>, out: &mut Vec<(&'e str, &'e str)>) {
    match &expr.kind {
        ExprKind::Field { target, field, .. } => {
            match (&target.kind, &target.ty) {
                (ExprKind::Ident { name, .. }, _) => {
                    let bound_resource = quantified.iter().rev().find(|(var, _)| var == name).map(|&(_, res)| res);
                    out.push((bound_resource.unwrap_or(name), field));
                }
                (_, ValueType::Resource { name, .. }) => out.push((name, field)),
                _ => {}
            }
            collect_field_reads_scoped(target, quantified, out);
        }
        ExprKind::Unary { operand, .. } => collect_field_reads_scoped(operand, quantified, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_field_reads_scoped(lhs, quantified, out);
            collect_field_reads_scoped(rhs, quantified, out);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            collect_field_reads_scoped(arg0, quantified, out);
            collect_field_reads_scoped(arg1, quantified, out);
        }
        ExprKind::InGroup { actor, .. } => collect_field_reads_scoped(actor, quantified, out),
        ExprKind::Quant { var_name, res_name, body, .. } => {
            quantified.push((var_name, res_name));
            collect_field_reads_scoped(body, quantified, out);
            quantified.pop();
        }
        _ => {}
    }
}

impl<'a> Verifier<'a> {
    pub(super) fn verify_confused_deputy(&mut self) {
        self.verify_policies();
        let trusted_groups = self.deputy_trusted_groups();
        let mut flow_effects: Option<DeputyFlows> = None;
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let act_loc = self.spec.actions[aidx].loc;
            let params = self.spec.actions[aidx].params.clone();
            let perms_for_act: Vec<usize> = (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(aidx))
                .collect();
            let has_effects =
                self.summary.branch_stmts(aidx).any(|stmts| !stmts.is_empty()) || self.summary.actions[aidx].has_effects();
            if perms_for_act.is_empty() || !has_effects {
                continue;
            }
            let flows = match &flow_effects {
                Some(f) => f,
                None => flow_effects.insert(self.deputy_flow_effects()),
            };
            if self.out_of_time() {
                return;
            }
            let own_writes = self.classify_row_writes(FlowOwner::Action(aidx), true);
            let writes = self.arg_writes(aidx, &own_writes, flows);
            let key_selected = self.key_selected_debits(aidx, &own_writes, flows);
            let needed_scope = self.flow_needed_scope(FlowOwner::Action(aidx));
            let mut wide_verifier = (needed_scope > self.opts.scope).then(|| self.with_deputy_scope(needed_scope));
            self.report_key_selected_debits(
                aidx,
                &params,
                &perms_for_act,
                &key_selected,
                &trusted_groups,
                wide_verifier.as_mut(),
            );

            let mut types: Vec<usize> = Vec::new();
            for (row, _) in &writes {
                if let Some(t) = self.arg_row_type(&params, *row) {
                    if !types.contains(&t) {
                        types.push(t);
                    }
                }
            }
            for ridx in types {
                if !self.resource_has_ownership(ridx)
                    || self.spec.policies.iter().any(|p| p.res_idx == Some(ridx))
                {
                    continue;
                }
                let rname = self.spec.resources[ridx].name.clone();
                let typed: Vec<(ArgRow, ArgWrite)> =
                    writes.iter().copied().filter(|(row, _)| self.arg_row_type(&params, *row) == Some(ridx)).collect();

                // Lower bound (`Undecided` treated as `Credit`): every violation here holds
                // regardless of how undecided SMT queries resolve.
                let definite_requirements = deputy_requirements(&typed, false);
                let mut exposed_args: Vec<String> = Vec::new();
                let mut undecided = false;
                for unowned in &definite_requirements {
                    let result = match wide_verifier.as_mut() {
                        Some(wide) => {
                            let res = wide.unrelated_actor_permitted_any_aliasing(
                                aidx,
                                &params,
                                &perms_for_act,
                                ridx,
                                unowned,
                                &trusted_groups,
                            );
                            self.absorb_wide_flags(wide);
                            res
                        }
                        None => self.unrelated_actor_permitted_any_aliasing(
                            aidx,
                            &params,
                            &perms_for_act,
                            ridx,
                            unowned,
                            &trusted_groups,
                        ),
                    };
                    match result {
                        SatResult::Sat(_) => exposed_args.extend(unowned.iter().map(|&r| self.arg_row_name(&params, r))),
                        SatResult::Unknown => undecided = true,
                        SatResult::Unsat => {}
                    }
                }
                // Upper bound (`Undecided` treated as `Debit`): if clean under `definite` but a
                // requirement induced by an `Undecided` write is satisfiable/unknown, report
                // `INCONCLUSIVE` instead of fabricating `CONFUSED_DEPUTY`.
                if exposed_args.is_empty() && typed.iter().any(|(_, w)| *w == ArgWrite::Undecided) {
                    for unowned in deputy_requirements(&typed, true) {
                        if definite_requirements.contains(&unowned) {
                            continue;
                        }
                        let result = match wide_verifier.as_mut() {
                            Some(wide) => {
                                let res = wide.unrelated_actor_permitted_any_aliasing(
                                    aidx,
                                    &params,
                                    &perms_for_act,
                                    ridx,
                                    &unowned,
                                    &trusted_groups,
                                );
                                self.absorb_wide_flags(wide);
                                res
                            }
                            None => self.unrelated_actor_permitted_any_aliasing(
                                aidx,
                                &params,
                                &perms_for_act,
                                ridx,
                                &unowned,
                                &trusted_groups,
                            ),
                        };
                        if !matches!(result, SatResult::Unsat) {
                            undecided = true;
                        }
                    }
                }
                if !exposed_args.is_empty() {
                    let args = exposed_args.join("', '");
                    let args_json: Vec<String> = exposed_args.iter().map(|a| json_escape_str(a)).collect();
                    self.report(
                        "CONFUSED_DEPUTY",
                        &act_name,
                        None,
                        act_loc,
                        &format!(
                            "Confused-deputy risk: a non-staff actor with no ownership/authorization over '{}' ({}) can invoke '{}' and mutate/access it.",
                            args, rname, act_name
                        ),
                        Some(format!(
                            "{{\"action\":{},\"params\":[{}],\"resource\":{},\"issue\":\"permission allows unrelated non-staff actor\"}}",
                            json_escape_str(&act_name),
                            args_json.join(","),
                            json_escape_str(&rname)
                        )),
                    );
                } else if undecided {
                    self.report_inconclusive(&act_name, None, act_loc, "confused-deputy");
                }
            }
        }
    }

    fn arg_row_type(&self, params: &[ParamDecl], row: ArgRow) -> Option<usize> {
        let summary_row = match row {
            ArgRow::Param(k) => summary::RowRef::Param(k),
            ArgRow::ParamRef(k, f) => summary::RowRef::ParamRef(k, f),
        };
        summary::row_type(self.spec, params, summary_row)
    }

    fn arg_row_name(&self, params: &[ParamDecl], row: ArgRow) -> String {
        match row {
            ArgRow::Param(k) => params[k].name.clone(),
            ArgRow::ParamRef(k, f) => {
                let field =
                    self.arg_row_type(params, ArgRow::Param(k)).map(|t| self.spec.resources[t].fields[f].name.clone());
                format!("{}.{}", params[k].name, field.unwrap_or_default())
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn report_key_selected_debits(
        &mut self,
        action_idx: usize,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        debits: &[(usize, String, SrcLoc, ArgWrite)],
        trusted_groups: &[usize],
        mut wide_verifier: Option<&mut Verifier<'a>>,
    ) {
        let act_name = self.spec.actions[action_idx].name.clone();
        let mut reported_types: Vec<usize> = Vec::new();
        // Prefer confirmed `Debit` sites over `Undecided` sites for each resource type.
        for pass in [ArgWrite::Debit, ArgWrite::Undecided] {
            for (ridx, row, loc, w) in debits {
                if *w != pass || reported_types.contains(ridx) || !self.resource_has_ownership(*ridx) {
                    continue;
                }
                reported_types.push(*ridx);
                let rname = self.spec.resources[*ridx].name.clone();
                let permitted = match wide_verifier.as_deref_mut() {
                    Some(wide) => {
                        let res = wide.unrelated_actor_permitted_any_aliasing(
                            action_idx,
                            params,
                            perms_for_act,
                            *ridx,
                            &[],
                            trusted_groups,
                        );
                        self.absorb_wide_flags(wide);
                        res
                    }
                    None => self.unrelated_actor_permitted_any_aliasing(
                        action_idx,
                        params,
                        perms_for_act,
                        *ridx,
                        &[],
                        trusted_groups,
                    ),
                };
                match permitted {
                    SatResult::Sat(_) if *w == ArgWrite::Debit => self.report(
                        "CONFUSED_DEPUTY",
                        &act_name,
                        None,
                        *loc,
                        &format!(
                            "Confused-deputy risk: a non-staff actor can make '{}' debit '{}' rows it selects by value ('{}'). Permissions only relate the actor to parameter rows; take the row as a parameter and require authority over it in the permission.",
                            act_name, rname, row
                        ),
                        Some(format!(
                            "{{\"action\":{},\"row\":{},\"resource\":{},\"issue\":\"row selected by caller-supplied value, no authority check\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(row),
                            json_escape_str(&rname)
                        )),
                    ),
                    SatResult::Sat(_) | SatResult::Unknown => {
                        self.report_inconclusive(&act_name, None, *loc, "confused-deputy")
                    }
                    SatResult::Unsat => {}
                }
            }
        }
    }

    fn resource_has_ownership(&self, ridx: usize) -> bool {
        let has_owner_relation = self.spec.relations.iter().any(|rel| {
            rel.left_type == ValueType::Actor
                && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
        });
        has_owner_relation || self.spec.resources[ridx].fields.iter().any(|f| f.ty == ValueType::Actor)
    }

    fn arg_writes(&self, action_idx: usize, own_writes: &[RowWrite], flows: &DeputyFlows) -> Vec<(ArgRow, ArgWrite)> {
        let act = &self.spec.actions[action_idx];
        let mut writes: Vec<(ArgRow, ArgWrite)> = (0..act.params.len())
            .filter(|&k| matches!(act.params[k].ty, ValueType::Resource { res_idx: Some(_), .. }))
            .map(|k| (ArgRow::Param(k), ArgWrite::None))
            .collect();
        for w in own_writes {
            if let Some(k) = act.params.iter().position(|p| p.name == w.row) {
                join_arg_write(&mut writes, ArgRow::Param(k), w.write);
            }
        }
        for &(row, w) in &flows.of(FlowOwner::Action(action_idx)).via_calls {
            join_arg_write(&mut writes, row, w);
        }
        writes
    }

    fn key_selected_debits(
        &self,
        action_idx: usize,
        own_writes: &[RowWrite],
        flows: &DeputyFlows,
    ) -> Vec<(usize, String, SrcLoc, ArgWrite)> {
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let mut selected: Vec<(String, usize)> = Vec::new();
        for stmts in self.summary.branch_stmts(action_idx) {
            selected.extend(self.selected_row_bindings(stmts));
        }
        let mut debits = Vec::new();
        for w in own_writes.iter().filter(|w| matches!(w.write, ArgWrite::Debit | ArgWrite::Undecided)) {
            if let Some(&(_, ridx)) = selected.iter().find(|(v, _)| *v == w.row) {
                debits.push((ridx, w.row.clone(), w.loc, w.write));
            } else if let Some(res) = w.row.strip_suffix(" by(key)") {
                debits.extend(resource_named(res).map(|ridx| (ridx, w.row.clone(), w.loc, w.write)));
            }
        }
        for site in self.deputy_call_sites(FlowOwner::Action(action_idx)) {
            for (ridx, what, w) in flows.selected_debits_at(self, &site) {
                debits.push((ridx, what, site.loc, w));
            }
        }
        debits
    }

    fn selected_row_bindings(&self, stmts: &[Stmt]) -> Vec<(String, usize)> {
        let resource_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
        let mut selected = Vec::new();
        walk_stmts(stmts, &mut |st| {
            let bound = match &st.kind {
                StmtKind::Query { var_name: Some(v), res_name, .. } | StmtKind::ForQuery { var_name: v, res_name, .. } => {
                    resource_named(res_name).map(|t| (v.clone(), t))
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    let returns = self.spec.actions.iter().find(|a| a.name == *callee).and_then(|a| a.return_type.as_ref());
                    match returns {
                        Some(ValueType::Resource { res_idx: Some(t), .. }) => Some((var_name.clone(), *t)),
                        _ => None,
                    }
                }
                _ => None,
            };
            selected.extend(bound);
        });
        selected
    }

    fn deputy_call_sites(&self, owner: FlowOwner) -> Vec<DeputyCallSite> {
        let params = self.owner_params(owner);
        let summary = &self.summary;
        let mut sites = Vec::new();
        for body in Self::owner_bodies(summary, owner) {
            let selected = self.selected_row_bindings(body);
            walk_stmts(body, &mut |st| {
                let (target, args) = match &st.kind {
                    StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. } => {
                        match self.spec.actions.iter().position(|a| a.name == *callee) {
                            Some(t) => (FlowOwner::Action(t), args),
                            None => return,
                        }
                    }
                    StmtKind::Spawn { event_name, args, .. } => match self.spec.events.iter().position(|e| e.name == *event_name) {
                        Some(t) => (FlowOwner::Event(t), args),
                        None => return,
                    },
                    _ => return,
                };
                let mut args: Vec<DeputyArg> = args.iter().map(|arg| self.deputy_arg(params, &selected, arg)).collect();
                self.fill_missing_deputy_args(target, &mut args);
                sites.push(DeputyCallSite { target, args, loc: st.loc });
            });
        }
        sites
    }

    fn fill_missing_deputy_args(&self, target: FlowOwner, args: &mut Vec<DeputyArg>) {
        let (target_name, target_params) = match target {
            FlowOwner::Action(a) => (&self.spec.actions[a].name, &self.spec.actions[a].params),
            FlowOwner::Event(e) => (&self.spec.events[e].name, &self.spec.events[e].params),
        };
        for param in target_params.iter().skip(args.len()) {
            args.push(match param.ty {
                ValueType::Resource { res_idx: Some(t), .. } => {
                    DeputyArg::Selected(t, format!("any row as {}.{} (no argument passed)", target_name, param.name))
                }
                _ => DeputyArg::Other,
            });
        }
    }

    fn deputy_arg(&self, params: &[ParamDecl], selected: &[(String, usize)], arg: &Expr) -> DeputyArg {
        let row_param = |name: &str| {
            params
                .iter()
                .position(|p| p.name == name && matches!(p.ty, ValueType::Resource { res_idx: Some(_), .. }))
        };
        match &arg.kind {
            ExprKind::Ident { name, .. } => {
                if let Some(k) = row_param(name) {
                    DeputyArg::Row(ArgRow::Param(k))
                } else if let Some(&(_, t)) = selected.iter().find(|(v, _)| v == name) {
                    DeputyArg::Selected(t, name.clone())
                } else {
                    DeputyArg::Other
                }
            }
            ExprKind::Field { target, field, field_idx: Some(fidx), res_idx: Some(ridx), .. } => {
                let Some(referenced) = summary_ref_target(self.spec, *ridx, *fidx) else { return DeputyArg::Other };
                match &target.kind {
                    ExprKind::Ident { name, .. } if row_param(name).is_some() => {
                        DeputyArg::Row(ArgRow::ParamRef(row_param(name).unwrap_or(0), *fidx))
                    }
                    ExprKind::Ident { name, .. } => DeputyArg::Selected(referenced, format!("{}.{}", name, field)),
                    _ => DeputyArg::Selected(referenced, field.to_string()),
                }
            }
            _ => DeputyArg::Other,
        }
    }

    fn deputy_flow_effects(&mut self) -> DeputyFlows {
        let owners: Vec<FlowOwner> = (0..self.spec.actions.len())
            .map(FlowOwner::Action)
            .chain((0..self.spec.events.len()).map(FlowOwner::Event))
            .collect();
        let mut flows = DeputyFlows { action_count: self.spec.actions.len(), flows: Vec::with_capacity(owners.len()) };
        let mut sites = Vec::with_capacity(owners.len());
        for &owner in &owners {
            if self.out_of_time() {
                return flows;
            }
            let params = self.owner_params(owner);
            let summary = std::rc::Rc::clone(&self.summary);
            let mut own = DeputyFlow::default();
            let mut selected = Vec::new();
            for body in Self::owner_bodies(&summary, owner) {
                selected.extend(self.selected_row_bindings(body));
            }
            for w in self.classify_row_writes(owner, false) {
                if let Some(k) = params.iter().position(|p| p.name == w.row) {
                    join_arg_write(&mut own.args, ArgRow::Param(k), w.write);
                } else if matches!(w.write, ArgWrite::Debit | ArgWrite::Undecided) {
                    let selected_type = selected
                        .iter()
                        .find(|(v, _)| *v == w.row)
                        .map(|&(_, t)| t)
                        .or_else(|| {
                            w.row
                                .strip_suffix(" by(key)")
                                .and_then(|r| self.spec.resources.iter().position(|res| res.name == r))
                        });
                    if let Some(t) = selected_type {
                        join_selected_debit(&mut own.selected_debits, t, w.write);
                    }
                }
            }
            flows.flows.push(own);
            sites.push(self.deputy_call_sites(owner));
        }
        loop {
            if self.out_of_time() {
                return flows;
            }
            let mut changed = false;
            for (i, owner_sites) in sites.iter().enumerate() {
                for site in owner_sites {
                    let target = flows.of(site.target).clone();
                    let flow = &mut flows.flows[i];
                    for &(row, w) in &target.args {
                        let passed = match row {
                            ArgRow::Param(p) => site.args.get(p).cloned(),
                            ArgRow::ParamRef(p, f) => match site.args.get(p) {
                                Some(DeputyArg::Row(ArgRow::Param(k))) => Some(DeputyArg::Row(ArgRow::ParamRef(*k, f))),
                                Some(DeputyArg::Row(ArgRow::ParamRef(..)) | DeputyArg::Selected(..)) => {
                                    let referenced = self.arg_row_type(self.owner_params(site.target), row);
                                    referenced.map(|t| DeputyArg::Selected(t, String::new()))
                                }
                                _ => None,
                            },
                        };
                        match passed {
                            Some(DeputyArg::Row(arg_row)) => {
                                join_arg_write(&mut flow.via_calls, arg_row, w);
                                changed |= join_arg_write(&mut flow.args, arg_row, w);
                            }
                            Some(DeputyArg::Selected(t, _)) => {
                                changed |= join_selected_debit(&mut flow.selected_debits, t, w);
                            }
                            _ => {}
                        }
                    }
                    for &(t, w) in &target.selected_debits {
                        changed |= join_selected_debit(&mut flow.selected_debits, t, w);
                    }
                }
            }
            if !changed {
                return flows;
            }
        }
    }

    /// Maximum number of distinct row slots of one resource that `owner` can reference at once
    /// (parameters, local row bindings, and `ref`-field projections), clamped to `[scope, 16]`.
    fn flow_needed_scope(&self, owner: FlowOwner) -> usize {
        let params = self.owner_params(owner);
        let summary = &self.summary;
        let n_res = self.spec.resources.len();
        let mut param_counts = vec![0usize; n_res];
        for p in params {
            if let ValueType::Resource { res_idx: Some(r), .. } = p.ty {
                param_counts[r] += 1;
            }
        }
        let mut perm_ref_counts = vec![0usize; n_res];
        for pi in self.owner_permissions(owner) {
            count_expr_ref_projections(self.spec, &self.spec.permissions[pi].body, &mut perm_ref_counts);
        }
        let mut max_needed = self.opts.scope;
        for &c in &param_counts {
            max_needed = max_needed.max(c);
        }
        for (p, r) in param_counts.iter().zip(&perm_ref_counts) {
            max_needed = max_needed.max(p + r);
        }
        for body in Self::owner_bodies(summary, owner) {
            let mut counts = param_counts.clone();
            for (r, pr) in counts.iter_mut().zip(&perm_ref_counts) {
                *r += *pr;
            }
            let res_named = |name: &str| self.spec.resources.iter().position(|r| r.name == name);
            walk_stmts(body, &mut |st| match &st.kind {
                StmtKind::Query { var_name: Some(_), res_name, filter_values, .. } => {
                    if let Some(r) = res_named(res_name) {
                        counts[r] += 1;
                    }
                    for v in filter_values.iter().flatten() {
                        count_expr_ref_projections(self.spec, v, &mut counts);
                    }
                }
                StmtKind::ForQuery { res_name, filter_values, .. } => {
                    if let Some(r) = res_named(res_name) {
                        counts[r] += 1;
                    }
                    for v in filter_values.iter().flatten() {
                        count_expr_ref_projections(self.spec, v, &mut counts);
                    }
                }
                StmtKind::Upsert { res_name, fields, .. } | StmtKind::Create { res_name, fields, .. } => {
                    if let Some(r) = res_named(res_name) {
                        counts[r] += 1;
                    }
                    for (_, e) in fields {
                        count_expr_ref_projections(self.spec, e, &mut counts);
                    }
                }
                StmtKind::LetCall { callee, args, .. } => {
                    if let Some(ValueType::Resource { res_idx: Some(r), .. }) = self
                        .spec
                        .actions
                        .iter()
                        .find(|a| a.name == *callee)
                        .and_then(|a| a.return_type.as_ref())
                    {
                        counts[*r] += 1;
                    }
                    for a in args {
                        count_expr_ref_projections(self.spec, a, &mut counts);
                    }
                }
                StmtKind::Call { args, .. } | StmtKind::Spawn { args, .. } => {
                    for a in args {
                        count_expr_ref_projections(self.spec, a, &mut counts);
                    }
                }
                StmtKind::Assume { cond } | StmtKind::If { cond, .. } => {
                    count_expr_ref_projections(self.spec, cond, &mut counts);
                }
                StmtKind::Assign { value, .. } | StmtKind::Return { value } => {
                    count_expr_ref_projections(self.spec, value, &mut counts);
                }
                StmtKind::Delete { by_key: Some(k), .. } => count_expr_ref_projections(self.spec, k, &mut counts),
                _ => {}
            });
            for c in counts {
                max_needed = max_needed.max(c);
            }
        }
        max_needed.min(16)
    }

    fn classify_row_writes(&mut self, owner: FlowOwner, with_permission: bool) -> Vec<RowWrite> {
        if !with_permission {
            if let Some(writes) = self.permission_free_writes.get(&owner) {
                return writes.clone();
            }
        }
        let needed_scope = self.flow_needed_scope(owner);
        if needed_scope > self.opts.scope {
            let mut wide = self.with_deputy_scope(needed_scope);
            if let Some(free) = self.permission_free_writes.get(&owner) {
                wide.permission_free_writes.insert(owner, free.clone());
            }
            let writes = wide.classify_row_writes(owner, with_permission);
            self.absorb_wide_flags(&wide);
            if !with_permission {
                self.permission_free_writes.insert(owner, writes.clone());
            } else if let Some(free) = wide.permission_free_writes.remove(&owner) {
                self.permission_free_writes.entry(owner).or_insert(free);
            }
            return writes;
        }
        let params = self.owner_params(owner);
        let summary = std::rc::Rc::clone(&self.summary);
        let mut has_credit_candidate = false;
        for body in Self::owner_bodies(&summary, owner) {
            walk_stmts(body, &mut |st| {
                if let StmtKind::Assign { target_name, field_name, value } = &st.kind {
                    has_credit_candidate |= Self::expr_reads_field(value, target_name, field_name);
                }
            });
        }
        let runs: Vec<Option<Vec<usize>>> = if has_credit_candidate {
            self.param_row_choices(params, &vec![true; params.len()])
        } else {
            vec![Some(vec![0; params.len()])]
        };
        let permissions = if with_permission { self.owner_permissions(owner) } else { Vec::new() };
        let mut run = ClassifyRun {
            param_rows: None,
            abstract_row_atoms: false,
            debits_conclusive: true,
            permission_params: match owner {
                FlowOwner::Action(aidx) if with_permission => self.params_mentioned_by_permissions(aidx, params.len()),
                _ => vec![false; params.len()],
            },
            fresh_permission: None,
            created_rows: Vec::new(),
            memo: WriteMemo::default(),
        };
        if with_permission {
            let free = self.classify_row_writes(owner, false);
            run.memo.settled = free.iter().map(|w| (w.write == ArgWrite::Credit).then_some(ArgWrite::Credit)).collect();
            if has_credit_candidate && !run.memo.all_settled() {
                run.abstract_row_atoms = true;
                run.debits_conclusive = false;
                run.param_rows = Some(vec![0; params.len()]);
                let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
                run.abstract_row_atoms = false;
                run.debits_conclusive = true;
                run.memo.settle_credits(&writes);
            }
        }
        if runs.len() > 1 && (run.memo.settled.is_empty() || !run.memo.all_settled()) && !self.out_of_time() {
            run.debits_conclusive = false;
            run.param_rows = None;
            let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
            run.debits_conclusive = true;
            run.memo.settle_credits(&writes);
        }
        let mut combined: Option<Vec<RowWrite>> = None;
        for rows in runs {
            if combined.is_some() && (run.memo.all_settled() || self.out_of_time()) {
                break;
            }
            run.param_rows = rows;
            let writes = self.classify_row_writes_at(owner, &permissions, &mut run);
            combined = Some(match combined {
                None => writes,
                Some(mut acc) => {
                    for (a, w) in acc.iter_mut().zip(writes) {
                        a.write = a.write.max(w.write);
                    }
                    acc
                }
            });
        }
        let writes = combined.unwrap_or_default();
        if !with_permission {
            self.permission_free_writes.insert(owner, writes.clone());
        }
        writes
    }

    fn verify_policies(&mut self) {
        if self.spec.policies.is_empty() {
            return;
        }
        for aidx in 0..self.spec.actions.len() {
            if self.out_of_time() {
                return;
            }
            let act_name = self.spec.actions[aidx].name.clone();
            let params = self.spec.actions[aidx].params.clone();
            let branches = self.spec.actions[aidx].branches.clone();
            let perms_for_act: Vec<usize> = (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(aidx))
                .collect();

            // Collect (target_name, field_name, res_idx, param_idx_opt, loc) for every Assign in this action.
            let mut writes: Vec<(String, String, usize, Option<usize>, SrcLoc)> = Vec::new();
            let mut local_types: std::collections::HashMap<String, (usize, Option<usize>)> =
                std::collections::HashMap::new();
            for (k, p) in params.iter().enumerate() {
                if let ValueType::Resource { res_idx: Some(ridx), .. } = p.ty {
                    local_types.insert(p.name.clone(), (ridx, Some(k)));
                }
            }
            for br in &branches {
                walk_stmts(&br.body, &mut |st| match &st.kind {
                    StmtKind::Create { var_name: Some(v), res_name, .. }
                    | StmtKind::Upsert { var_name: Some(v), res_name, .. }
                    | StmtKind::Query { var_name: Some(v), res_name, .. }
                    | StmtKind::ForQuery { var_name: v, res_name, .. } => {
                        if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                            local_types.insert(v.clone(), (ridx, None));
                        }
                    }
                    StmtKind::Assign { target_name, field_name, .. } => {
                        if let Some(&(ridx, pidx)) = local_types.get(target_name) {
                            let key = (target_name.clone(), field_name.clone(), ridx, pidx, st.loc);
                            if !writes.iter().any(|w| w.0 == key.0 && w.1 == key.1 && w.2 == key.2) {
                                writes.push(key);
                            }
                        }
                    }
                    _ => {}
                });
            }

            for (_tname, field_name, ridx, pidx, loc) in writes {
                if !self.spec.policies.iter().any(|p| p.res_idx == Some(ridx)) {
                    continue;
                }
                let rname = self.spec.resources[ridx].name.clone();
                let matching_conds: Vec<Expr> = self
                    .spec
                    .policies
                    .iter()
                    .filter(|p| p.res_idx == Some(ridx))
                    .flat_map(|p| p.rules.iter())
                    .filter(|r| r.field == "*" || r.field == field_name)
                    .map(|r| r.cond.clone())
                    .collect();

                if matching_conds.is_empty() {
                    self.report(
                        "POLICY_VIOLATION",
                        &act_name,
                        None,
                        loc,
                        &format!(
                            "Policy violation: '{}' mutates '{}.{}', but 'policy {}' has no `mutate` rule allowing it.",
                            act_name, rname, field_name, rname
                        ),
                        Some(format!(
                            "{{\"action\":{},\"resource\":{},\"field\":{},\"issue\":\"no matching mutate rule in policy\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(&rname),
                            json_escape_str(&field_name)
                        )),
                    );
                    continue;
                }

                // SMT proof: Permissions(actor, args) => OR(matching_conds(actor, target))
                self.solver.push();
                let actor = LinExpr::constant(0);
                let mut arg_vals = Vec::with_capacity(params.len());
                for p in &params {
                    let val = match p.ty {
                        ValueType::Resource { res_idx: Some(p_ridx), .. } => {
                            let row = self.fresh_row();
                            self.assert_row_exists(p_ridx, &row);
                            row
                        }
                        _ => self.fresh_value_of(&p.ty),
                    };
                    arg_vals.push(val);
                }
                let target_val = match pidx {
                    Some(k) => arg_vals[k].clone(),
                    None => {
                        let row = self.fresh_row();
                        self.assert_row_exists(ridx, &row);
                        row
                    }
                };
                if !perms_for_act.is_empty() {
                    let mut any_perm = Vec::new();
                    for &pi in &perms_for_act {
                        let perm = &self.spec.permissions[pi];
                        let mut penv = Env::new();
                        penv.push(&perm.param_names[0], Val::Int(actor.clone()));
                        for (k, val) in arg_vals.iter().enumerate() {
                            penv.push(&perm.param_names[k + 1], val.clone());
                        }
                        any_perm.push(self.eval_expr(&mut penv, &perm.body).into_bool());
                    }
                    self.solver.assert(BoolExpr::or(any_perm));
                }
                let mut any_allowed = Vec::new();
                for cond in &matching_conds {
                    let mut cenv = Env::new();
                    cenv.push("actor", Val::Int(actor.clone()));
                    cenv.push("self", target_val.clone());
                    any_allowed.push(self.eval_expr(&mut cenv, cond).into_bool());
                }
                self.solver.assert(BoolExpr::not(BoolExpr::or(any_allowed)));
                let res = self.solver.check_sat();
                self.solver.pop();

                if matches!(res, SatResult::Sat(_)) {
                    self.report(
                        "POLICY_VIOLATION",
                        &act_name,
                        None,
                        loc,
                        &format!(
                            "Policy violation: '{}' allows an actor to mutate '{}.{}' without satisfying 'policy {}'.",
                            act_name, rname, field_name, rname
                        ),
                        Some(format!(
                            "{{\"action\":{},\"resource\":{},\"field\":{},\"issue\":\"permission does not imply policy\"}}",
                            json_escape_str(&act_name),
                            json_escape_str(&rname),
                            json_escape_str(&field_name)
                        )),
                    );
                }
            }
        }
    }

    fn deputy_trusted_groups(&self) -> Vec<usize> {
        self.spec
            .groups
            .iter()
            .enumerate()
            .filter(|(_, g)| g.name == "Staff" || g.name == "Admin" || g.name == "InternalSystem")
            .map(|(i, _)| i)
            .collect()
    }

    fn actor_outside_group(&self, actor: &LinExpr, gidx: usize) -> BoolExpr {
        let per_slot = (0..self.actor_count).map(|slot| {
            BoolExpr::implies(
                BoolExpr::eq_lin(actor, &LinExpr::constant(slot as i64)),
                BoolExpr::not(BoolExpr::Var(self.actor_in_group[gidx][slot])),
            )
        });
        BoolExpr::and(per_slot.collect())
    }

    /// Asserts that row `row_val` of resource `ridx` exists in `self.pre`, so global `forall`
    /// rules constrain live parameter, queried, `let call`, and loop rows.
    fn assert_row_exists(&mut self, ridx: usize, row_val: &Val) {
        if let Val::Int(row) = row_val {
            let exists = self.at_row(row, |slot| self.pre[ridx].exists[slot].clone());
            self.solver.assert(exists);
        }
    }

    fn classify_row_writes_at(&mut self, owner: FlowOwner, permissions: &[usize], run: &mut ClassifyRun) -> Vec<RowWrite> {
        let params = self.owner_params(owner);
        let summary = std::rc::Rc::clone(&self.summary);
        let bodies = Self::owner_bodies(&summary, owner);

        self.solver.push();
        let mut env = Env::new();
        let actor = self.fresh_actor();
        env.push("actor", Val::Int(actor.clone()));
        let mut arg_vals = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            let val = match (&p.ty, &run.param_rows) {
                (ValueType::Resource { .. }, Some(rows)) => Val::Int(LinExpr::constant(rows[k] as i64)),
                _ => self.fresh_value_of(&p.ty),
            };
            if let ValueType::Resource { res_idx: Some(ridx), .. } = p.ty {
                if !run.abstract_row_atoms {
                    self.assert_row_exists(ridx, &val);
                }
            }
            env.push(&p.name, val.clone());
            arg_vals.push(val);
        }
        run.fresh_permission = None;
        if !permissions.is_empty() {
            for gidx in self.deputy_trusted_groups() {
                let outside = self.actor_outside_group(&actor, gidx);
                self.solver.assert(outside);
            }
            let mut any_lasting = Vec::new();
            let mut any_permission = Vec::new();
            let mut reads_rows = false;
            for &pi in permissions {
                let perm = &self.spec.permissions[pi];
                let mut perm_env = Env::new();
                perm_env.push(&perm.param_names[0], Val::Int(actor.clone()));
                for (k, val) in arg_vals.iter().enumerate() {
                    perm_env.push(&perm.param_names[k + 1], val.clone());
                }
                let mut conjuncts = Vec::new();
                conjuncts_of(&perm.body, &mut conjuncts);
                let mut rx = RowRelaxation::new(&perm.param_names[1..], params);
                let (mut lasting, mut all) = (Vec::new(), Vec::new());
                for conjunct in conjuncts {
                    let holds = if run.abstract_row_atoms {
                        self.eval_relaxed(&mut perm_env, conjunct, &mut rx)
                    } else {
                        self.eval_expr(&mut perm_env, conjunct).into_bool()
                    };
                    let mut reads = Vec::new();
                    collect_field_reads(conjunct, &mut reads);
                    if reads.is_empty() {
                        lasting.push(holds.clone());
                    } else {
                        reads_rows = true;
                        let relaxation = run.abstract_row_atoms.then_some(&mut rx);
                        lasting.push(self.eval_lasting_part(&mut perm_env, conjunct, relaxation));
                    }
                    all.push(holds);
                }
                any_lasting.push(BoolExpr::and(lasting));
                any_permission.push(BoolExpr::and(all));
            }
            self.solver.assert(BoolExpr::or(any_lasting));
            if reads_rows {
                run.fresh_permission = Some(BoolExpr::or(any_permission));
            }
        }
        let mut out = Vec::new();
        for body in bodies {
            if self.out_of_time() {
                break;
            }
            let rows = self.row_var_bindings(params, body);
            let mut path = WritePath::default();
            let pre_lens = self.snapshot_pre_lens();
            self.solver.push();
            let saved_env = env.vars.len();
            self.classify_block(body, &rows, params, &mut env, &mut path, run, &mut out);
            env.vars.truncate(saved_env);
            self.solver.pop();
            self.truncate_pre(&pre_lens, &mut run.created_rows);
        }
        self.solver.pop();
        out
    }

    fn snapshot_pre_lens(&self) -> Vec<usize> {
        self.pre.iter().map(|rv| rv.exists.len()).collect()
    }

    fn truncate_pre(&mut self, lens: &[usize], created_rows: &mut Vec<CreatedRow>) {
        for (rv, &len) in self.pre.iter_mut().zip(lens) {
            rv.exists.truncate(len);
            if !rv.state.is_empty() {
                rv.state.truncate(len);
            }
            for fvars in &mut rv.fields {
                fvars.truncate(len);
            }
        }
        for (rel_idx, rel) in self.spec.relations.iter().enumerate() {
            if let ValueType::Resource { res_idx: Some(lr), .. } = rel.left_type {
                self.rel_holds[rel_idx].truncate(lens[lr]);
            }
            if let ValueType::Resource { res_idx: Some(rr), .. } = rel.right_type {
                for row in &mut self.rel_holds[rel_idx] {
                    row.truncate(lens[rr]);
                }
            }
        }
        created_rows.retain(|c| c.slot < lens[c.ridx]);
    }

    /// Appends a fresh created-row slot outside `0..self.opts.scope` onto `self.pre[ridx]` (and
    /// expands `self.rel_holds` to cover it) so it does not inherit `pre` rules of pre-existing
    /// rows while relations and field initializers remain evaluable under concrete aliasings.
    #[allow(clippy::too_many_arguments)]
    fn alloc_created_row(
        &mut self,
        var_name: &Option<String>,
        ridx: usize,
        fields: &[(String, Expr)],
        rows: &[(String, usize)],
        env: &mut Env,
        path: &WritePath,
        concrete_rows: bool,
        created_rows: &mut Vec<CreatedRow>,
    ) -> (Val, Vec<String>) {
        let slot = self.pre[ridx].exists.len();
        let env_len = env.vars.len();
        let scope = self.opts.scope;
        let n_states = self.spec.resources[ridx].states.len();
        let initial_state = self.spec.resources[ridx].initial_state_idx;
        let field_defs: Vec<(String, ValueType)> = self.spec.resources[ridx]
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect();
        let mut tainted = Vec::new();
        let mut state_init = None;
        let mut field_inits = Vec::new();

        let state_val = if n_states > 0 {
            if let Some((_, expr)) = fields.iter().rev().find(|(n, _)| n == "state") {
                let reads_mutated =
                    WrittenCells { rows, env, concrete_rows, scope }.reads_written(self.spec, &path.written, expr, None);
                if reads_mutated {
                    tainted.push("state".to_string());
                    let v = self.solver.fresh_int();
                    Self::assert_domain(&mut self.solver, v, n_states);
                    Some(LinExpr::var(v))
                } else {
                    state_init = Some(expr.clone());
                    Some(self.eval_expr(env, expr).into_int())
                }
            } else if let Some(init) = initial_state {
                Some(LinExpr::constant(init as i64))
            } else {
                let v = self.solver.fresh_int();
                Self::assert_domain(&mut self.solver, v, n_states);
                Some(LinExpr::var(v))
            }
        } else {
            None
        };

        let mut field_vals = Vec::with_capacity(field_defs.len());
        for (fidx, (fname, fty)) in field_defs.iter().enumerate() {
            let val = match fields.iter().rev().find(|(n, _)| n == fname) {
                Some((_, expr)) => {
                    let reads_mutated = WrittenCells { rows, env, concrete_rows, scope }
                        .reads_written(self.spec, &path.written, expr, None);
                    if reads_mutated {
                        tainted.push(fname.clone());
                        self.fresh_value_of(fty)
                    } else {
                        field_inits.push((fidx, expr.clone()));
                        self.eval_expr(env, expr)
                    }
                }
                None => self.fresh_value_of(fty),
            };
            field_vals.push(val);
        }

        let rv = &mut self.pre[ridx];
        rv.exists.push(BoolExpr::True);
        if let Some(st) = state_val {
            rv.state.push(st);
        }
        for (fidx, val) in field_vals.into_iter().enumerate() {
            rv.fields[fidx].push(val);
        }
        for (rel_idx, rel) in self.spec.relations.iter().enumerate() {
            if matches!(rel.right_type, ValueType::Resource { res_idx: Some(rr), .. } if rr == ridx) {
                for row in &mut self.rel_holds[rel_idx] {
                    row.push(self.solver.fresh_bool());
                }
            }
            if matches!(rel.left_type, ValueType::Resource { res_idx: Some(lr), .. } if lr == ridx) {
                let right_len = match rel.right_type {
                    ValueType::Actor => self.actor_count,
                    ValueType::Resource { res_idx: Some(rr), .. } => self.pre[rr].exists.len(),
                    _ => self.opts.scope,
                };
                let new_row = (0..right_len).map(|_| self.solver.fresh_bool()).collect();
                self.rel_holds[rel_idx].push(new_row);
            }
        }
        created_rows.push(CreatedRow {
            var_name: var_name.clone(),
            ridx,
            slot,
            env_len,
            state_init,
            field_inits,
        });
        (Val::Int(LinExpr::constant(slot as i64)), tainted)
    }

    fn eval_lasting_part(&mut self, env: &mut Env, expr: &Expr, mut rx: Option<&mut RowRelaxation>) -> BoolExpr {
        let mut reads = Vec::new();
        collect_field_reads(expr, &mut reads);
        if reads.is_empty() {
            return match rx {
                Some(rx) => self.eval_relaxed(env, expr, rx),
                None => self.eval_expr(env, expr).into_bool(),
            };
        }
        match &expr.kind {
            ExprKind::Binary { op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies), lhs, rhs } => {
                let l = self.eval_lasting_part(env, lhs, rx.as_deref_mut());
                let r = self.eval_lasting_part(env, rhs, rx);
                match op {
                    BinaryOp::And => BoolExpr::and(vec![l, r]),
                    BinaryOp::Or => BoolExpr::or(vec![l, r]),
                    _ => BoolExpr::implies(l, r),
                }
            }
            ExprKind::Unary { op: UnaryOp::Not, operand } => BoolExpr::not(self.eval_lasting_part(env, operand, rx)),
            _ => BoolExpr::Var(self.solver.fresh_bool()),
        }
    }

    fn eval_relaxed(&mut self, env: &mut Env, expr: &Expr, rx: &mut RowRelaxation) -> BoolExpr {
        if !rx.mentions_row_arg(expr) {
            return self.eval_expr(env, expr).into_bool();
        }
        match &expr.kind {
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => BoolExpr::and(vec![self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)]),
                BinaryOp::Or => BoolExpr::or(vec![self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)]),
                BinaryOp::Implies => BoolExpr::implies(self.eval_relaxed(env, lhs, rx), self.eval_relaxed(env, rhs, rx)),
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge | BinaryOp::Eq | BinaryOp::Neq
                    if lhs.ty == rhs.ty && matches!(lhs.ty, ValueType::Int | ValueType::Actor) =>
                {
                    let (l, r) = (self.eval_relaxed_int(env, lhs, rx), self.eval_relaxed_int(env, rhs, rx));
                    match op {
                        BinaryOp::Lt => BoolExpr::lt(&l, &r),
                        BinaryOp::Le => BoolExpr::le(&l, &r),
                        BinaryOp::Gt => BoolExpr::gt(&l, &r),
                        BinaryOp::Ge => BoolExpr::ge(&l, &r),
                        BinaryOp::Eq => BoolExpr::eq_lin(&l, &r),
                        _ => BoolExpr::neq_lin(&l, &r),
                    }
                }
                _ => BoolExpr::Var(self.solver.fresh_bool()),
            },
            ExprKind::Unary { op: UnaryOp::Not, operand } => BoolExpr::not(self.eval_relaxed(env, operand, rx)),
            ExprKind::RelCall { arg0, arg1, rel_idx: Some(rel), .. } => {
                match (self.relaxed_key(env, arg0, rx), self.relaxed_key(env, arg1, rx)) {
                    (Some(k0), Some(k1)) => rx.relation(&mut self.solver, *rel, &k0, &k1),
                    _ => BoolExpr::Var(self.solver.fresh_bool()),
                }
            }
            _ => BoolExpr::Var(self.solver.fresh_bool()),
        }
    }

    fn eval_relaxed_int(&mut self, env: &mut Env, expr: &Expr, rx: &mut RowRelaxation) -> LinExpr {
        if !rx.mentions_row_arg(expr) {
            return self.eval_expr(env, expr).into_int();
        }
        match &expr.kind {
            ExprKind::Field { target, field_idx: Some(f), .. } => match rx.row_arg(target) {
                Some(k) => rx.field(&mut self.solver, k, *f),
                None => LinExpr::var(self.solver.fresh_int()),
            },
            ExprKind::Binary { op: BinaryOp::Add, lhs, rhs } => {
                self.eval_relaxed_int(env, lhs, rx).add(&self.eval_relaxed_int(env, rhs, rx))
            }
            ExprKind::Binary { op: BinaryOp::Sub, lhs, rhs } => {
                self.eval_relaxed_int(env, lhs, rx).sub(&self.eval_relaxed_int(env, rhs, rx))
            }
            ExprKind::Unary { op: UnaryOp::Neg, operand } => self.eval_relaxed_int(env, operand, rx).neg(),
            _ => LinExpr::var(self.solver.fresh_int()),
        }
    }

    fn relaxed_key(&mut self, env: &mut Env, arg: &Expr, rx: &RowRelaxation) -> Option<String> {
        if let Some(k) = rx.row_arg(arg) {
            return Some(format!("r:{}", k));
        }
        if let ExprKind::Field { target, field_idx: Some(f), .. } = &arg.kind {
            if let Some(k) = rx.row_arg(target) {
                return Some(format!("r:{}.{}", k, f));
            }
        }
        if rx.mentions_row_arg(arg) {
            return None;
        }
        let value = self.eval_expr(env, arg).into_int();
        value.terms.is_empty().then(|| format!("c:{}", value.constant))
    }

    fn relaxed_authority(&mut self, ridx: usize, row: ArgRow, rx: &mut RowRelaxation) -> BoolExpr {
        let key = match row {
            ArgRow::Param(k) => format!("r:{}", k),
            ArgRow::ParamRef(k, f) => format!("r:{}.{}", k, f),
        };
        let mut grants = Vec::new();
        for (rel_i, rel) in self.spec.relations.iter().enumerate() {
            if rel.left_type == ValueType::Actor
                && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
            {
                grants.push(rx.relation(&mut self.solver, rel_i, "c:0", &key));
            }
        }
        for (fidx, field) in self.spec.resources[ridx].fields.iter().enumerate() {
            if field.ty != ValueType::Actor {
                continue;
            }
            match row {
                ArgRow::Param(k) => {
                    let owner_actor = format!("r:{}.{}", k, fidx);
                    grants.push(BoolExpr::eq_lin(&rx.field(&mut self.solver, k, fidx), &LinExpr::constant(0)));
                    for (rel_i, rel) in self.spec.relations.iter().enumerate() {
                        if rel.left_type == ValueType::Actor && rel.right_type == ValueType::Actor {
                            grants.push(rx.relation(&mut self.solver, rel_i, "c:0", &owner_actor));
                        }
                    }
                }
                ArgRow::ParamRef(..) => grants.push(BoolExpr::Var(self.solver.fresh_bool())),
            }
        }
        BoolExpr::or(grants)
    }

    fn owner_params(&self, owner: FlowOwner) -> &'a [ParamDecl] {
        match owner {
            FlowOwner::Action(aidx) => &self.spec.actions[aidx].params,
            FlowOwner::Event(eidx) => &self.spec.events[eidx].params,
        }
    }

    fn owner_bodies(summary: &summary::SpecSummary, owner: FlowOwner) -> Vec<&[Stmt]> {
        match owner {
            FlowOwner::Action(aidx) => summary.branch_stmts(aidx).collect(),
            FlowOwner::Event(eidx) => summary.handler_stmts(eidx).collect(),
        }
    }

    fn owner_permissions(&self, owner: FlowOwner) -> Vec<usize> {
        match owner {
            FlowOwner::Action(aidx) => (0..self.spec.permissions.len())
                .filter(|&i| self.spec.permissions[i].action_idx == Some(aidx))
                .collect(),
            FlowOwner::Event(_) => Vec::new(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn classify_block(
        &mut self,
        stmts: &[Stmt],
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &mut WritePath,
        run: &mut ClassifyRun,
        out: &mut Vec<RowWrite>,
    ) -> bool {
        for st in stmts {
            if self.out_of_time() {
                return false;
            }
            match &st.kind {
                StmtKind::Assume { cond } => path.assume(cond),
                StmtKind::Return { .. } => return false,
                StmtKind::If { cond, then_body, else_body } => {
                    if !self.classify_if(cond, then_body, else_body, rows, params, env, path, run, out) {
                        return false;
                    }
                }
                StmtKind::Assign { target_name, field_name, value } => {
                    let ordinal = out.len();
                    let write = match run.memo.settled_at(ordinal) {
                        Some(write) => write,
                        None => {
                            let write =
                                self.classify_assignment(rows, params, env, path, run, ordinal, target_name, field_name, value);
                            if run.debits_conclusive {
                                run.memo.record(ordinal, write);
                            }
                            write
                        }
                    };
                    out.push(RowWrite { row: target_name.clone(), write, loc: st.loc });
                    path.written.extend(self.cells_written_by(st, rows));
                    path.commit_if_outside_tx();
                }
                StmtKind::Delete { target_name, by_key } => {
                    let row = if by_key.is_some() { format!("{} by(key)", target_name) } else { target_name.clone() };
                    run.memo.record(out.len(), ArgWrite::Debit);
                    out.push(RowWrite { row, write: ArgWrite::Debit, loc: st.loc });
                    path.written.extend(self.cells_written_by(st, rows));
                    path.commit_if_outside_tx();
                }
                StmtKind::LetCall { var_name, callee, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    let returns = self
                        .spec
                        .actions
                        .iter()
                        .find(|a| a.name == *callee)
                        .and_then(|a| a.return_type.clone())
                        .unwrap_or(ValueType::Int);
                    let val = self.fresh_value_of(&returns);
                    if let ValueType::Resource { res_idx: Some(ridx), .. } = returns {
                        self.assert_row_exists(ridx, &val);
                    }
                    env.push(var_name, val);
                    if path.tx_depth == 0 && self.callee_commits(callee) {
                        path.start_new_epoch();
                    }
                }
                StmtKind::Call { callee, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    if path.tx_depth == 0 && self.callee_commits(callee) {
                        path.start_new_epoch();
                    }
                }
                StmtKind::Upsert { var_name, .. } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    if let Some(v) = var_name {
                        let val = self.fresh_row();
                        env.push(v, val);
                    }
                    path.commit_if_outside_tx();
                }
                StmtKind::Create { var_name, res_name, fields } => {
                    path.written.extend(self.cells_written_by(st, rows));
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        let (val, tainted) = self.alloc_created_row(
                            var_name,
                            ridx,
                            fields,
                            rows,
                            env,
                            path,
                            !run.abstract_row_atoms,
                            &mut run.created_rows,
                        );
                        if let Some(v) = var_name {
                            for field in tainted {
                                path.written.push((v.clone(), field));
                            }
                            env.push(v, val);
                        }
                    } else if let Some(v) = var_name {
                        let val = self.fresh_row();
                        env.push(v, val);
                    }
                    path.commit_if_outside_tx();
                }
                StmtKind::Query { var_name: Some(v), res_name, .. } => {
                    let val = self.fresh_row();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        self.assert_row_exists(ridx, &val);
                    }
                    env.push(v, val);
                }
                StmtKind::ForQuery { var_name, res_name, body, .. } => {
                    let pre_lens = self.snapshot_pre_lens();
                    self.solver.push();
                    let saved_env = env.vars.len();
                    let val = self.fresh_row();
                    if let Some(ridx) = self.spec.resources.iter().position(|r| r.name == *res_name) {
                        self.assert_row_exists(ridx, &val);
                    }
                    env.push(var_name, val);
                    if self.stmts_commit(body, path.tx_depth > 0) {
                        path.start_new_epoch();
                    }
                    let mut loop_path = path.clone();
                    walk_stmts(body, &mut |inner| loop_path.written.extend(self.cells_written_by(inner, rows)));
                    self.classify_block(body, rows, params, env, &mut loop_path, run, out);
                    env.vars.truncate(saved_env);
                    self.solver.pop();
                    self.truncate_pre(&pre_lens, &mut run.created_rows);
                    path.written = loop_path.written;
                    path.epochs_used = loop_path.epochs_used;
                    if loop_path.epoch != path.epoch {
                        path.start_new_epoch();
                    }
                }
                StmtKind::Tx { body, .. } => {
                    let top_level = path.tx_depth == 0;
                    if top_level {
                        path.start_new_epoch();
                    }
                    path.tx_depth += 1;
                    let falls_through = self.classify_block(body, rows, params, env, path, run, out);
                    path.tx_depth -= 1;
                    if !falls_through {
                        return false;
                    }
                    if top_level {
                        path.start_new_epoch();
                    }
                }
                _ => {}
            }
        }
        true
    }

    fn callee_commits(&self, callee: &str) -> bool {
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == callee) else { return false };
        self.commits_before_ok_return()[cidx]
    }

    fn stmts_commit(&self, stmts: &[Stmt], in_tx: bool) -> bool {
        stmts_pass_commit(stmts, in_tx, &|callee| self.callee_commits(callee))
    }

    fn commits_before_ok_return(&self) -> &[bool] {
        self.commits_before_ok.get_or_init(|| {
            let actions = &self.spec.actions;
            let index_of: std::collections::HashMap<&str, usize> =
                actions.iter().enumerate().rev().map(|(i, a)| (a.name.as_str(), i)).collect();
            let mut commits = vec![false; actions.len()];
            loop {
                let mut changed = false;
                for aidx in 0..actions.len() {
                    if commits[aidx] {
                        continue;
                    }
                    let has_ok = actions[aidx].branches.iter().any(|b| b.category == ErrorCategory::Ok);
                    let branches = actions[aidx].branches.iter().zip(self.summary.branch_stmts(aidx));
                    let callee_commits = |callee: &str| index_of.get(callee).is_some_and(|&c| commits[c]);
                    if branches
                        .filter(|(branch, _)| !has_ok || branch.category == ErrorCategory::Ok)
                        .any(|(_, stmts)| stmts_pass_commit(stmts, false, &callee_commits))
                    {
                        commits[aidx] = true;
                        changed = true;
                    }
                }
                if !changed {
                    return commits;
                }
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn classify_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &mut WritePath,
        run: &mut ClassifyRun,
        out: &mut Vec<RowWrite>,
    ) -> bool {
        let (conditions_before, written_before, epoch_before, env_before) =
            (path.conditions.len(), path.written.len(), path.epoch, env.vars.len());
        let pre_lens = self.snapshot_pre_lens();
        path.assume(cond);
        self.solver.push();
        let then_falls_through = self.classify_block(then_body, rows, params, env, path, run, out);
        self.solver.pop();
        self.truncate_pre(&pre_lens, &mut run.created_rows);
        env.vars.truncate(env_before);
        path.truncate_conditions(conditions_before);
        let then_written = path.written.split_off(written_before);
        let then_committed = then_falls_through && path.epoch != epoch_before;
        path.epoch = epoch_before;

        path.push_condition(cond, false);
        self.solver.push();
        let else_falls_through = self.classify_block(else_body, rows, params, env, path, run, out);
        self.solver.pop();
        self.truncate_pre(&pre_lens, &mut run.created_rows);
        env.vars.truncate(env_before);
        path.truncate_conditions(conditions_before);
        let else_committed = else_falls_through && path.epoch != epoch_before;
        path.epoch = epoch_before;

        if !else_falls_through {
            path.written.truncate(written_before);
        }
        if then_falls_through {
            for w in then_written {
                if !path.written[written_before..].contains(&w) {
                    path.written.push(w);
                }
            }
        }
        match (then_falls_through, else_falls_through) {
            (true, false) => path.assume(cond),
            (false, true) => path.push_condition(cond, false),
            _ => {}
        }
        if then_committed || else_committed {
            path.start_new_epoch();
        }
        then_falls_through || else_falls_through
    }

    fn cells_written_by(&self, st: &Stmt, rows: &[(String, usize)]) -> Vec<(String, String)> {
        match &st.kind {
            StmtKind::Assign { target_name, field_name, .. } => vec![(target_name.clone(), field_name.clone())],
            StmtKind::Delete { target_name, .. } => vec![(target_name.clone(), "state".to_string())],
            StmtKind::Create { res_name, fields, .. } => {
                let created_tag = format!("new {}", res_name);
                let mut cells = vec![(created_tag.clone(), "state".to_string())];
                cells.extend(fields.iter().map(|(field, _)| (created_tag.clone(), field.clone())));
                cells
            }
            StmtKind::Upsert { res_name, fields, .. } => {
                let mut cells = vec![(res_name.clone(), "state".to_string())];
                cells.extend(fields.iter().map(|(field, _)| (res_name.clone(), field.clone())));
                cells
            }
            StmtKind::Call { .. } | StmtKind::LetCall { .. } => self.cells_written_by_call(st, rows),
            _ => Vec::new(),
        }
    }

    fn cells_written_by_call(&self, call: &Stmt, rows: &[(String, usize)]) -> Vec<(String, String)> {
        let (StmtKind::Call { callee, args, .. } | StmtKind::LetCall { callee, args, .. }) = &call.kind else {
            return Vec::new();
        };
        let Some(cidx) = self.spec.actions.iter().position(|a| a.name == *callee) else { return Vec::new() };
        let callee_params = &self.spec.actions[cidx].params;
        let mut cells = Vec::new();
        for &(row, cell) in &self.summary.actions[cidx].writes {
            let Some(ridx) = summary::row_type(self.spec, callee_params, row) else { continue };
            let field = match cell {
                symexec::Cell::Field(f) => self.spec.resources[ridx].fields[f].name.clone(),
                symexec::Cell::State | symexec::Cell::Alive => "state".to_string(),
            };
            let passed_row = match row {
                summary::RowRef::Param(i) => match args.get(i).map(|a| &a.kind) {
                    Some(ExprKind::Ident { name, .. }) if Self::row_var_res(rows, name).is_some() => Some(name.clone()),
                    _ => None,
                },
                _ => None,
            };
            let row_name = passed_row.unwrap_or_else(|| self.spec.resources[ridx].name.clone());
            push_unique(&mut cells, (row_name, field));
        }
        cells
    }

    #[allow(clippy::too_many_arguments)]
    fn classify_assignment(
        &mut self,
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &WritePath,
        run: &mut ClassifyRun,
        ordinal: usize,
        target: &str,
        field: &str,
        value: &Expr,
    ) -> ArgWrite {
        let fresh_permission = if path.epoch == 0 { run.fresh_permission.clone() } else { None };
        let Some(fresh_permission) = fresh_permission else {
            return self.classify_assignment_under(rows, params, env, path, run, ordinal, target, field, value);
        };
        self.solver.push();
        self.solver.assert(fresh_permission);
        let write = self.classify_assignment_under(rows, params, env, path, run, ordinal, target, field, value);
        self.solver.pop();
        write
    }

    #[allow(clippy::too_many_arguments)]
    fn classify_assignment_under(
        &mut self,
        rows: &[(String, usize)],
        params: &[ParamDecl],
        env: &mut Env,
        path: &WritePath,
        run: &mut ClassifyRun,
        ordinal: usize,
        target: &str,
        field: &str,
        value: &Expr,
    ) -> ArgWrite {
        let Some(ridx) = Self::row_var_res(rows, target) else { return ArgWrite::Debit };
        let Some(fidx) = self.spec.resources[ridx].fields.iter().position(|f| f.name == field) else {
            return ArgWrite::Debit;
        };
        if self.spec.resources[ridx].fields[fidx].ty != ValueType::Int || !Self::expr_reads_field(value, target, field) {
            return ArgWrite::Debit;
        }
        let aliasing = WrittenCells {
            rows,
            env,
            concrete_rows: !run.abstract_row_atoms,
            scope: self.opts.scope,
        };
        let value_reads_written = aliasing.reads_written(self.spec, &path.written, value, Some((target, field)));
        if value_reads_written && run.abstract_row_atoms {
            return ArgWrite::Debit;
        }
        let old_value = Expr {
            loc: value.loc,
            kind: ExprKind::Field {
                target: Box::new(Expr {
                    loc: value.loc,
                    kind: ExprKind::Ident {
                        name: target.to_string(),
                        state_res_idx: None,
                        state_val_idx: None,
                        system_idx: None,
                    },
                    ty: ValueType::Resource { name: self.spec.resources[ridx].name.clone(), res_idx: Some(ridx) },
                    origin_layer: value.origin_layer,
                }),
                field: field.to_string(),
                res_idx: Some(ridx),
                field_idx: Some(fidx),
            },
            ty: ValueType::Int,
            origin_layer: value.origin_layer,
        };
        let kept_conditions: Vec<usize> = (0..path.conditions.len())
            .filter(|&i| !path.condition_is_stale(i) && !aliasing.reads_written(self.spec, &path.written, &path.conditions[i].0, None))
            .collect();
        let conditions: Vec<&(Expr, bool)> = kept_conditions.iter().map(|&i| &path.conditions[i]).collect();
        if value_reads_written {
            return match self.conditions_satisfiable(env, &conditions) {
                SatResult::Unsat => ArgWrite::Credit,
                SatResult::Unknown => ArgWrite::Undecided,
                SatResult::Sat(_) => ArgWrite::Debit,
            };
        }
        let used_created = used_created_rows(&run.created_rows, target, value, &conditions);
        let reads_param = |k: usize| {
            let name = &params[k].name;
            name == target
                || Self::expr_mentions_ident(value, name)
                || conditions.iter().any(|(cond, _)| Self::expr_mentions_ident(cond, name))
                || run
                    .created_rows
                    .iter()
                    .enumerate()
                    .any(|(i, c)| used_created[i] && created_row_mentions_ident(c, name))
        };
        if run.abstract_row_atoms {
            let read: Vec<bool> = (0..params.len()).map(reads_param).collect();
            let Some(aliasings) = self.param_row_assignments(params, &read) else { return ArgWrite::Debit };
            let saved_created = self.save_created_row_cells(&run.created_rows, &used_created);
            let mut worst = ArgWrite::Credit;
            for rows in aliasings {
                if self.out_of_time() {
                    self.restore_created_row_cells(saved_created);
                    return ArgWrite::Undecided;
                }
                self.solver.push();
                let saved = env.vars.len();
                for k in (0..params.len()).filter(|&k| read[k]) {
                    if let ValueType::Resource { res_idx: Some(param_ridx), .. } = params[k].ty {
                        let slot = rows[k];
                        self.solver.assert(self.pre[param_ridx].exists[slot].clone());
                        env.push(&params[k].name, Val::Int(LinExpr::constant(slot as i64)));
                    }
                }
                // Re-evaluate created-row field/state initializers under this concrete parameter
                // aliasing so conditions like `if o.acct != mine` do not stay frozen at slot 0.
                for i in (0..run.created_rows.len()).filter(|&i| used_created[i]) {
                    let env_len = run.created_rows[i].env_len;
                    let cr_ridx = run.created_rows[i].ridx;
                    let cr_slot = run.created_rows[i].slot;
                    let state_init = run.created_rows[i].state_init.clone();
                    let field_inits = run.created_rows[i].field_inits.clone();
                    let mut init_env = Env { vars: env.vars[..env_len].to_vec() };
                    for k in (0..params.len()).filter(|&k| read[k]) {
                        if matches!(params[k].ty, ValueType::Resource { res_idx: Some(_), .. }) {
                            init_env.push(&params[k].name, Val::Int(LinExpr::constant(rows[k] as i64)));
                        }
                    }
                    if let Some(st_expr) = &state_init {
                        let st_val = self.eval_expr(&mut init_env, st_expr).into_int();
                        self.pre[cr_ridx].state[cr_slot] = st_val;
                    }
                    for (f_idx, f_expr) in &field_inits {
                        let f_val = self.eval_expr(&mut init_env, f_expr);
                        self.pre[cr_ridx].fields[*f_idx][cr_slot] = f_val;
                    }
                }
                let result = self.write_can_decrease(env, &conditions, value, &old_value);
                env.vars.truncate(saved);
                self.solver.pop();
                match result {
                    SatResult::Unsat => {}
                    SatResult::Unknown => worst = worst.max(ArgWrite::Undecided),
                    SatResult::Sat(_) => {
                        self.restore_created_row_cells(saved_created);
                        return ArgWrite::Debit;
                    }
                }
            }
            self.restore_created_row_cells(saved_created);
            return worst;
        }
        let query_key: Option<QueryKey> = run.param_rows.as_ref().map(|param_rows| {
            let rows =
                (0..params.len()).filter(|&k| run.permission_params[k] || reads_param(k)).map(|k| param_rows[k]).collect();
            (ordinal, rows, kept_conditions.clone())
        });
        if let Some(write) = query_key.as_ref().and_then(|key| run.memo.by_query.get(key)) {
            return *write;
        }
        let can_decrease = self.write_can_decrease(env, &conditions, value, &old_value);
        let write = match can_decrease {
            SatResult::Unsat => ArgWrite::Credit,
            SatResult::Unknown => ArgWrite::Undecided,
            SatResult::Sat(_) => ArgWrite::Debit,
        };
        if let Some(key) = query_key {
            run.memo.by_query.insert(key, write);
        }
        write
    }

    fn save_created_row_cells(
        &self,
        created_rows: &[CreatedRow],
        used: &[bool],
    ) -> Vec<(usize, usize, Option<LinExpr>, Vec<(usize, Val)>)> {
        let mut saved = Vec::new();
        for (i, c) in created_rows.iter().enumerate() {
            if !used[i] {
                continue;
            }
            let st = c.state_init.as_ref().map(|_| self.pre[c.ridx].state[c.slot].clone());
            let fields = c
                .field_inits
                .iter()
                .map(|&(fidx, _)| (fidx, self.pre[c.ridx].fields[fidx][c.slot].clone()))
                .collect();
            saved.push((c.ridx, c.slot, st, fields));
        }
        saved
    }

    fn restore_created_row_cells(&mut self, saved: Vec<(usize, usize, Option<LinExpr>, Vec<(usize, Val)>)>) {
        for (ridx, slot, st, fields) in saved {
            if let Some(st_val) = st {
                self.pre[ridx].state[slot] = st_val;
            }
            for (fidx, f_val) in fields {
                self.pre[ridx].fields[fidx][slot] = f_val;
            }
        }
    }

    fn conditions_satisfiable(&mut self, env: &mut Env, conditions: &[&(Expr, bool)]) -> SatResult {
        self.solver.push();
        for (cond, holds) in conditions {
            let c = self.eval_expr(env, cond).into_bool();
            self.solver.assert(if *holds { c } else { BoolExpr::not(c) });
        }
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    fn write_can_decrease(
        &mut self,
        env: &mut Env,
        conditions: &[&(Expr, bool)],
        value: &Expr,
        old_value: &Expr,
    ) -> SatResult {
        self.solver.push();
        for (cond, holds) in conditions {
            let c = self.eval_expr(env, cond).into_bool();
            self.solver.assert(if *holds { c } else { BoolExpr::not(c) });
        }
        let new = self.eval_expr(env, value).into_int();
        let old = self.eval_expr(env, old_value).into_int();
        self.solver.assert(BoolExpr::lt(&new, &old));
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted_any_aliasing(
        &mut self,
        action_idx: usize,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        trusted_groups: &[usize],
    ) -> SatResult {
        let mut relevant = self.params_mentioned_by_permissions(action_idx, params.len());
        for &(ArgRow::Param(k) | ArgRow::ParamRef(k, _)) in unowned {
            relevant[k] = true;
        }
        if self.unrelated_actor_refuted_unaliased(params, perms_for_act, ridx, unowned, trusted_groups) {
            return SatResult::Unsat;
        }
        let mut outcome = SatResult::Unsat;
        for rows in self.param_row_choices(params, &relevant) {
            if self.out_of_time() {
                return SatResult::Unknown;
            }
            match self.unrelated_actor_permitted(
                params,
                perms_for_act,
                ridx,
                unowned,
                rows.as_deref(),
                trusted_groups,
            ) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unknown => outcome = SatResult::Unknown,
                SatResult::Unsat => {}
            }
        }
        outcome
    }

    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_refuted_unaliased(
        &mut self,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        trusted_groups: &[usize],
    ) -> bool {
        self.solver.push();
        for &group in trusted_groups {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[group][0])));
        }
        let mut arg_vals = Vec::with_capacity(params.len());
        for p in params {
            let val = self.fresh_value_of(&p.ty);
            arg_vals.push(val);
        }
        let mut any_permission = Vec::new();
        let mut authority_relaxations = Vec::new();
        for &pi in perms_for_act {
            let perm = &self.spec.permissions[pi];
            let mut rx = RowRelaxation::new(&perm.param_names[1..], params);
            let mut env = Env::new();
            env.push(&perm.param_names[0], Val::Int(LinExpr::constant(0)));
            for (k, val) in arg_vals.iter().enumerate() {
                env.push(&perm.param_names[k + 1], val.clone());
            }
            any_permission.push(self.eval_relaxed(&mut env, &perm.body, &mut rx));
            authority_relaxations.push(rx);
        }
        for rx in &mut authority_relaxations {
            for &row in unowned {
                let authority = self.relaxed_authority(ridx, row, rx);
                self.solver.assert(BoolExpr::not(authority));
            }
        }
        self.solver.assert(BoolExpr::or(any_permission));
        let refuted = matches!(self.solver.check_sat(), SatResult::Unsat);
        self.solver.pop();
        refuted
    }

    #[allow(clippy::too_many_arguments)]
    fn unrelated_actor_permitted(
        &mut self,
        params: &[ParamDecl],
        perms_for_act: &[usize],
        ridx: usize,
        unowned: &[ArgRow],
        rows: Option<&[usize]>,
        trusted_groups: &[usize],
    ) -> SatResult {
        self.solver.push();
        let mut row_vals = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            match p.ty {
                ValueType::Resource { res_idx: Some(param_ridx), .. } => {
                    let row = self.param_row_value(rows, k);
                    let exists = self.at_row(&row, |slot| self.pre[param_ridx].exists[slot].clone());
                    self.solver.assert(exists);
                    row_vals.push(row);
                }
                _ => row_vals.push(LinExpr::constant(0)),
            }
        }
        for &tg in trusted_groups {
            self.solver.assert(BoolExpr::not(BoolExpr::Var(self.actor_in_group[tg][0])));
        }
        for &row in unowned {
            let authority = match row {
                ArgRow::Param(k) => self.at_row(&row_vals[k], |slot| self.actor_has_authority_over(0, ridx, slot)),
                ArgRow::ParamRef(k, field) => match self.arg_row_type(params, ArgRow::Param(k)) {
                    Some(holder) => self.at_row(&row_vals[k], |holder_slot| match &self.pre[holder].fields[field][holder_slot] {
                        Val::Int(referenced) => self.at_row(referenced, |slot| self.actor_has_authority_over(0, ridx, slot)),
                        Val::Bool(_) => BoolExpr::False,
                    }),
                    None => BoolExpr::False,
                },
            };
            self.solver.assert(BoolExpr::not(authority));
        }
        let mut arg_vals = Vec::with_capacity(params.len());
        for (k, ap) in params.iter().enumerate() {
            let val = match ap.ty {
                ValueType::Bool => Val::Bool(BoolExpr::Var(self.solver.fresh_bool())),
                ValueType::Resource { res_idx: Some(_), .. } => Val::Int(row_vals[k].clone()),
                ValueType::Actor => {
                    let v = self.solver.fresh_int();
                    Self::assert_domain(&mut self.solver, v, self.actor_count);
                    Val::Int(LinExpr::var(v))
                }
                _ => Val::Int(LinExpr::var(self.solver.fresh_int())),
            };
            arg_vals.push(val);
        }
        let mut any_permission = Vec::new();
        for &pi in perms_for_act {
            let perm = &self.spec.permissions[pi];
            let mut env = Env::new();
            env.push(&perm.param_names[0], Val::Int(LinExpr::constant(0)));
            for (k, val) in arg_vals.iter().enumerate() {
                env.push(&perm.param_names[k + 1], val.clone());
            }
            any_permission.push(self.eval_expr(&mut env, &perm.body).into_bool());
        }
        self.solver.assert(BoolExpr::or(any_permission));
        let result = self.solver.check_sat();
        self.solver.pop();
        result
    }

    fn actor_has_authority_over(&self, actor: usize, ridx: usize, row: usize) -> BoolExpr {
        let mut grants = Vec::new();
        for (rel_i, rel) in self.spec.relations.iter().enumerate() {
            if rel.left_type == ValueType::Actor
                && matches!(rel.right_type, ValueType::Resource { res_idx: Some(ri), .. } if ri == ridx)
            {
                grants.push(BoolExpr::Var(self.rel_holds[rel_i][actor][row]));
            }
        }
        for (fidx, field) in self.spec.resources[ridx].fields.iter().enumerate() {
            if field.ty != ValueType::Actor {
                continue;
            }
            let Val::Int(field_actor) = self.pre[ridx].fields[fidx][row].clone() else { continue };
            grants.push(BoolExpr::eq_lin(&field_actor, &LinExpr::constant(actor as i64)));
            for (rel_i, rel) in self.spec.relations.iter().enumerate() {
                if rel.left_type != ValueType::Actor || rel.right_type != ValueType::Actor {
                    continue;
                }
                for other in 0..self.actor_count {
                    grants.push(BoolExpr::and(vec![
                        BoolExpr::eq_lin(&field_actor, &LinExpr::constant(other as i64)),
                        BoolExpr::Var(self.rel_holds[rel_i][actor][other]),
                    ]));
                }
            }
        }
        BoolExpr::or(grants)
    }
}

fn count_expr_ref_projections(spec: &Spec, e: &Expr, counts: &mut [usize]) {
    match &e.kind {
        ExprKind::Field { target, field_idx: Some(fidx), res_idx: Some(ridx), .. } => {
            if let Some(referenced) = summary_ref_target(spec, *ridx, *fidx) {
                counts[referenced] += 1;
            }
            count_expr_ref_projections(spec, target, counts);
        }
        ExprKind::Field { target, .. } => count_expr_ref_projections(spec, target, counts),
        ExprKind::Unary { operand, .. } => count_expr_ref_projections(spec, operand, counts),
        ExprKind::Binary { lhs, rhs, .. } => {
            count_expr_ref_projections(spec, lhs, counts);
            count_expr_ref_projections(spec, rhs, counts);
        }
        ExprKind::RelCall { arg0, arg1, .. } => {
            count_expr_ref_projections(spec, arg0, counts);
            count_expr_ref_projections(spec, arg1, counts);
        }
        ExprKind::InGroup { actor, .. } => count_expr_ref_projections(spec, actor, counts),
        ExprKind::Quant { res_idx: Some(r), body, .. } => {
            counts[*r] += 1;
            count_expr_ref_projections(spec, body, counts);
        }
        _ => {}
    }
}

fn expr_quantifies_res(e: &Expr, ridx: usize) -> bool {
    match &e.kind {
        ExprKind::Quant { res_idx: Some(qr), body, .. } => *qr == ridx || expr_quantifies_res(body, ridx),
        ExprKind::Field { target, .. } => expr_quantifies_res(target, ridx),
        ExprKind::Unary { operand, .. } => expr_quantifies_res(operand, ridx),
        ExprKind::Binary { lhs, rhs, .. } => expr_quantifies_res(lhs, ridx) || expr_quantifies_res(rhs, ridx),
        ExprKind::RelCall { arg0, arg1, .. } => expr_quantifies_res(arg0, ridx) || expr_quantifies_res(arg1, ridx),
        ExprKind::InGroup { actor, .. } => expr_quantifies_res(actor, ridx),
        _ => false,
    }
}

fn created_row_mentions_ident(c: &CreatedRow, ident: &str) -> bool {
    c.state_init.as_ref().is_some_and(|e| Verifier::expr_mentions_ident(e, ident))
        || c.field_inits.iter().any(|(_, e)| Verifier::expr_mentions_ident(e, ident))
}

fn created_row_quantifies_res(c: &CreatedRow, ridx: usize) -> bool {
    c.state_init.as_ref().is_some_and(|e| expr_quantifies_res(e, ridx))
        || c.field_inits.iter().any(|(_, e)| expr_quantifies_res(e, ridx))
}

fn used_created_rows(
    created_rows: &[CreatedRow],
    target: &str,
    value: &Expr,
    conditions: &[&(Expr, bool)],
) -> Vec<bool> {
    let mut used = vec![false; created_rows.len()];
    for i in (0..created_rows.len()).rev() {
        let c = &created_rows[i];
        let by_name = c.var_name.as_deref().is_some_and(|v| {
            v == target
                || Verifier::expr_mentions_ident(value, v)
                || conditions.iter().any(|(cond, _)| Verifier::expr_mentions_ident(cond, v))
                || ((i + 1)..created_rows.len()).any(|j| used[j] && created_row_mentions_ident(&created_rows[j], v))
        });
        let by_quant = expr_quantifies_res(value, c.ridx)
            || conditions.iter().any(|(cond, _)| expr_quantifies_res(cond, c.ridx))
            || ((i + 1)..created_rows.len()).any(|j| used[j] && created_row_quantifies_res(&created_rows[j], c.ridx));
        used[i] = by_name || by_quant;
    }
    used
}
