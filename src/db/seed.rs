//! Built-in layered banking specification seeded into newly created Studio databases.

use super::schema::SEED_EXAMPLE_KEY;
use super::{BindVal, Db};

impl Db {
    /// Stores the banking example in a DB the studio starts on for the first time, unless
    /// something was already stored in it (e.g. by `load`). Only once per DB: a user who
    /// deleted every layer gets an empty spec after a restart, not the example back.
    pub fn seed_if_new(&self) -> Result<(), String> {
        self.in_transaction(|| {
            let pending = self
                .query(
                    "SELECT value FROM meta WHERE key = ?",
                    &[BindVal::Text(SEED_EXAMPLE_KEY)],
                    |r| r.text(0),
                )?
                .first()
                .is_some_and(|value| value == "pending");
            if !pending {
                return Ok(());
            }
            if self.layer_count()? == 0 {
                self.insert_banking_example()?;
            }
            self.execute(
                "UPDATE meta SET value = 'done' WHERE key = ?",
                &[BindVal::Text(SEED_EXAMPLE_KEY)],
            )?;
            Ok(())
        })
    }

    pub fn reset_to_banking_example(&self) -> Result<(), String> {
        self.in_transaction(|| self.insert_banking_example())
    }

    fn insert_banking_example(&self) -> Result<(), String> {
        self.exec("DELETE FROM layers;")?;

        // 1. Product Owner layer
        let prod = self.execute(
            "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES (?, NULL, 'Payments', 0)",
            &[BindVal::Text("product")],
        )?;
        self.execute("INSERT INTO groups (layer_id, name, parents_csv) VALUES (?, 'Customer', '')", &[BindVal::Int(prod)])?;
        self.execute("INSERT INTO groups (layer_id, name, parents_csv) VALUES (?, 'Staff', '')", &[BindVal::Int(prod)])?;
        self.execute("INSERT INTO groups (layer_id, name, parents_csv) VALUES (?, 'InternalSystem', '')", &[BindVal::Int(prod)])?;
        self.execute("INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, 'Ledger', 'InternalSystem')", &[BindVal::Int(prod)])?;
        self.execute("INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, 'Payments', 'InternalSystem')", &[BindVal::Int(prod)])?;

        let acc_p = self.execute(
            "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, 'Account', 0, 'Active')",
            &[BindVal::Int(prod)],
        )?;
        for st in ["Active", "Frozen", "Closed"] {
            self.execute("INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, '')", &[BindVal::Int(acc_p), BindVal::Text(st)])?;
        }
        self.execute("INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, 'balance', 'int')", &[BindVal::Int(acc_p)])?;

        let tr_p = self.execute(
            "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, 'Transfer', 0, 'Pending')",
            &[BindVal::Int(prod)],
        )?;
        for st in ["Pending", "Settled", "Failed"] {
            self.execute("INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, '')", &[BindVal::Int(tr_p), BindVal::Text(st)])?;
        }
        for (fnm, fty) in [("src", "ref Account"), ("dst", "ref Account"), ("amount", "int"), ("initiator", "ref Actor")] {
            self.execute("INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, ?, ?)", &[BindVal::Int(tr_p), BindVal::Text(fnm), BindVal::Text(fty)])?;
        }

        self.execute("INSERT INTO relations (layer_id, name, left_type, right_type) VALUES (?, 'owner', 'Actor', 'Account')", &[BindVal::Int(prod)])?;
        self.execute("INSERT INTO relations (layer_id, name, left_type, right_type) VALUES (?, 'signatory', 'Actor', 'Account')", &[BindVal::Int(prod)])?;

        self.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, 'R_ACTIVE_NON_NEGATIVE', 'forall a: Account => a.state == Active -> a.balance >= 0')",
            &[BindVal::Int(prod)],
        )?;
        self.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, 'R_TRANSFER_POSITIVE', 'forall t: Transfer => t.amount > 0 and t.src != t.dst')",
            &[BindVal::Int(prod)],
        )?;

        self.execute(
            "INSERT INTO permissions (layer_id, name, action_name, params_csv, body) VALUES (?, 'P_INITIATE_TRANSFER', 'InitiateTransfer', 'actor, src, dst, amount, req_id', '(actor in Customer and (owner(actor, src) or signatory(actor, src))) or (actor in Staff)')",
            &[BindVal::Int(prod)],
        )?;

        self.execute(
            "INSERT INTO permissions (layer_id, name, action_name, params_csv, body) VALUES (?, 'P_LEDGER_POST', 'Ledger.PostTransfer', 'actor, src, dst, amount, req_id', 'actor == Payments or actor in Staff')",
            &[BindVal::Int(prod)],
        )?;
        let act_ledger = self.execute(
            "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, params_decl, faults_csv, calls_csv) VALUES (?, 'Ledger', 'Ledger.PostTransfer', 0, 1, 'req_id', 'src: Account, dst: Account, amount: int, req_id: key', '', '')",
            &[BindVal::Int(prod)],
        )?;
        // A branch without a subcode stores NULL: '' would render as `on X("")`, a different
        // outcome than `on X` (see DATA_VERSION 2 and 3).
        for (ord, cat, sub) in [
            (0, "Unauthorized", None),
            (1, "NotFound", None),
            (2, "InvalidState", None),
            (3, "RuleViolation", Some("insufficient_funds")),
            (4, "DuplicateRequest", None),
            (5, "ResourceUnavailable", None),
            (6, "Timeout", None),
            (7, "Ok", None),
        ] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode) VALUES (?, ?, ?, ?)",
                &[BindVal::Int(act_ledger), BindVal::Int(ord), BindVal::Text(cat), BindVal::OptText(sub)],
            )?;
        }

        let act_p = self.execute(
            "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, params_decl, return_type, faults_csv, calls_csv) VALUES (?, 'Payments', 'InitiateTransfer', 0, 1, 'req_id', 'src: Account, dst: Account, amount: int, req_id: key', '', '', '')",
            &[BindVal::Int(prod)],
        )?;
        let prod_ok_flow = "tx \"DebitAccount\" locks(src) {\n    assume src.state == Active and amount > 0 and src.balance >= amount\n    src.balance = src.balance - amount\n}\ncall Ledger.PostTransfer(src, dst, amount, req_id) {\n    on Timeout {\n        tx \"RefundOnTimeout\" locks(src) {\n            assume src.state == Active and amount >= 0\n            src.balance = src.balance + amount\n        }\n    }\n}";
        for (ord, cat, sub, body) in [
            (0, "Unauthorized", None, ""),
            (1, "NotFound", None, ""),
            (2, "InvalidState", None, ""),
            (3, "RuleViolation", Some("bad_amount"), ""),
            (4, "RuleViolation", Some("insufficient_funds"), ""),
            (5, "ConcurrencyConflict", None, ""),
            (6, "DuplicateRequest", None, ""),
            (7, "ResourceUnavailable", None, ""),
            (8, "Timeout", None, ""),
            (9, "Ok", None, prod_ok_flow),
        ] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode, body_txt) VALUES (?, ?, ?, ?, ?)",
                &[BindVal::Int(act_p), BindVal::Int(ord), BindVal::Text(cat), BindVal::OptText(sub), BindVal::Text(body)],
            )?;
        }

        // 2. Analyst layer
        let anal = self.execute(
            "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES ('analysis', 'product', 'Payments', 1)",
            &[],
        )?;
        self.execute("INSERT INTO groups (layer_id, name, parents_csv) VALUES (?, 'Compliance', 'Staff')", &[BindVal::Int(anal)])?;
        self.execute("INSERT INTO systems (layer_id, name, groups_csv) VALUES (?, 'FraudEngine', 'InternalSystem')", &[BindVal::Int(anal)])?;
        self.execute(
            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, 'product', 'action', 'InitiateTransfer', 'Unauthorized, NotFound, InvalidState, RuleViolation, ConcurrencyConflict, DuplicateRequest, ResourceUnavailable, Timeout, Ok')",
            &[BindVal::Int(anal)],
        )?;

        let acc_a = self.execute(
            "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, 'Account', 1, '')",
            &[BindVal::Int(anal)],
        )?;
        self.execute("INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, 'Overdrawn', 'Frozen')", &[BindVal::Int(acc_a)])?;
        self.execute("INSERT INTO resource_fields (resource_id, name, field_type) VALUES (?, 'reserved', 'int')", &[BindVal::Int(acc_a)])?;

        let tr_a = self.execute(
            "INSERT INTO resources (layer_id, name, is_refinement, initial_state) VALUES (?, 'Transfer', 1, '')",
            &[BindVal::Int(anal)],
        )?;
        self.execute("INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, 'Reconciling', 'Pending')", &[BindVal::Int(tr_a)])?;
        self.execute("INSERT INTO resource_indexes (resource_id, is_unique, columns_csv) VALUES (?, 0, 'src, state')", &[BindVal::Int(tr_a)])?;

        self.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, 'R_RESERVED_BOUNDS', 'forall a: Account => a.state == Active -> (a.reserved >= 0 and a.reserved <= a.balance)')",
            &[BindVal::Int(anal)],
        )?;
        self.execute(
            "INSERT INTO rules (layer_id, name, body) VALUES (?, 'R_OVERDRAWN_NEGATIVE', 'forall a: Account => a.state == Overdrawn -> a.balance < 0')",
            &[BindVal::Int(anal)],
        )?;
        self.execute(
            "INSERT INTO liveness_rules (layer_id, name, res_name, from_state, targets_pipe) VALUES (?, 'L_RECONCILIATION_PROGRESS', 'Transfer', 'Reconciling', 'Settled | Failed')",
            &[BindVal::Int(anal)],
        )?;

        self.execute(
            "INSERT INTO permissions (layer_id, name, action_name, params_csv, body) VALUES (?, 'P_FRAUD_CHECK', 'FraudEngine.CheckRisk', 'actor, src, amount', 'actor == Payments or actor in Compliance')",
            &[BindVal::Int(anal)],
        )?;
        let act_fraud = self.execute(
            "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, params_decl, return_type, faults_csv, calls_csv) VALUES (?, 'FraudEngine', 'FraudEngine.CheckRisk', 0, 1, 'src: Account, amount: int', 'int', '', '')",
            &[BindVal::Int(anal)],
        )?;
        for (ord, cat, body) in [
            (0, "Unauthorized", ""),
            (1, "NotFound", ""),
            (2, "ResourceUnavailable", ""),
            (3, "Timeout", ""),
            (4, "Ok", "return 0"),
        ] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode, body_txt) VALUES (?, ?, ?, NULL, ?)",
                &[BindVal::Int(act_fraud), BindVal::Int(ord), BindVal::Text(cat), BindVal::Text(body)],
            )?;
        }

        let act_a = self.execute(
            "INSERT INTO actions (layer_id, name, is_refinement, params_decl, faults_csv) VALUES (?, 'InitiateTransfer', 1, '', '')",
            &[BindVal::Int(anal)],
        )?;
        self.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, 0, 'PaymentRailTimeout', NULL, '', '')",
            &[BindVal::Int(act_a)],
        )?;
        let ok_flow = "let risk = call FraudEngine.CheckRisk(src, amount)\nif risk > 80 {\n    tx \"FlagHighRisk\" locks(src) {\n        src.state = Frozen\n        spawn CollectionsAlert(src)\n    }\n} else {\n    tx \"ReserveFunds\" locks(src) {\n        assume src.state == Active and amount > 0 and src.reserved + amount <= src.balance and src != dst\n        src.reserved = src.reserved + amount\n        let t = create Transfer { src: src, dst: dst, amount: amount }\n    }\n    call Ledger.PostTransfer(src, dst, amount, req_id) {\n        on PaymentRailTimeout {\n            tx \"ScheduleReconciliation\" {\n                assume amount > 0 and src != dst\n                let rec = create Transfer { src: src, dst: dst, amount: amount, state: Reconciling }\n                spawn ReconciliationRequired(rec)\n            }\n        }\n    }\n}";
        self.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, 1, 'Ok', NULL, '', ?)",
            &[BindVal::Int(act_a), BindVal::Text(ok_flow)],
        )?;

        let ev_rec = self.execute(
            "INSERT INTO events (layer_id, system_name, name, idempotent, params_decl, calls_csv) VALUES (?, 'Payments', 'ReconciliationRequired', 1, 't: Transfer', '')",
            &[BindVal::Int(anal)],
        )?;
        let rec_flow = "call Ledger.PostTransfer\ntx \"MarkSettled\" locks(t) {\n    assume t.state == Reconciling\n    t.state = Settled\n}";
        for (ord, st, body) in [
            (0, "Pending", ""),
            (1, "Reconciling", rec_flow),
            (2, "Settled", ""),
            (3, "Failed", ""),
        ] {
            self.execute(
                "INSERT INTO event_handlers (event_id, sort_order, state_name, calls_csv, spawns_csv, body_txt) VALUES (?, ?, ?, '', '', ?)",
                &[BindVal::Int(ev_rec), BindVal::Int(ord), BindVal::Text(st), BindVal::Text(body)],
            )?;
        }

        let ev_col = self.execute(
            "INSERT INTO events (layer_id, system_name, name, params_decl, calls_csv) VALUES (?, 'Payments', 'CollectionsAlert', 'acc: Account', '')",
            &[BindVal::Int(anal)],
        )?;
        for (ord, st) in [(0, "Active"), (1, "Overdrawn"), (2, "Frozen"), (3, "Closed")] {
            self.execute(
                "INSERT INTO event_handlers (event_id, sort_order, state_name, calls_csv, spawns_csv, body_txt) VALUES (?, ?, ?, '', '', '')",
                &[BindVal::Int(ev_col), BindVal::Int(ord), BindVal::Text(st)],
            )?;
        }

        let ev_a = self.execute(
            "INSERT INTO events (layer_id, system_name, name, params_decl, calls_csv) VALUES (?, 'Payments', 'ChargebackReceived', 'acc: Account, amount: int', '')",
            &[BindVal::Int(anal)],
        )?;
        for (ord, st, body) in [
            (0, "Active", ""),
            (1, "Overdrawn", "spawn CollectionsAlert(acc)"),
            (2, "Frozen", ""),
            (3, "Closed", "spawn CollectionsAlert(acc)"),
        ] {
            self.execute(
                "INSERT INTO event_handlers (event_id, sort_order, state_name, calls_csv, spawns_csv, body_txt) VALUES (?, ?, ?, '', '', ?)",
                &[BindVal::Int(ev_a), BindVal::Int(ord), BindVal::Text(st), BindVal::Text(body)],
            )?;
        }

        // 3. Engineering layer: manually defines infrastructure faults
        let eng = self.execute(
            "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES ('engineering', 'analysis', 'Payments', 2)",
            &[],
        )?;
        self.execute(
            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, 'analysis', 'action', 'InitiateTransfer', 'PaymentRailTimeout')",
            &[BindVal::Int(eng)],
        )?;
        self.execute(
            "INSERT INTO delegations (from_layer_id, target_layer, item_kind, item_name, categories) VALUES (?, 'analysis', 'event', 'ChargebackReceived', '')",
            &[BindVal::Int(eng)],
        )?;

        let act_e = self.execute(
            "INSERT INTO actions (layer_id, name, is_refinement, params_decl, faults_csv) VALUES (?, 'InitiateTransfer', 1, '', 'PaymentRailDown, PaymentRailTimeout, PaymentRailRejected')",
            &[BindVal::Int(eng)],
        )?;
        for (ord, cat) in [(0, "PaymentRailDown"), (1, "PaymentRailRejected")] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode) VALUES (?, ?, ?, NULL)",
                &[BindVal::Int(act_e), BindVal::Int(ord), BindVal::Text(cat)],
            )?;
        }

        Ok(())
    }
}
