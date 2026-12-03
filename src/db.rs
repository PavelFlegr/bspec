use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};
use std::ptr;

use crate::ast::*;

/* ---- Minimal FFI to system libsqlite3.so (zero external crates) ---- */

enum Sqlite3 {}
enum Sqlite3Stmt {}

const SQLITE_OK: c_int = 0;
const SQLITE_ROW: c_int = 100;
const SQLITE_DONE: c_int = 101;
const SQLITE_TRANSIENT: isize = -1;

#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open(filename: *const c_char, pp_db: *mut *mut Sqlite3) -> c_int;
    fn sqlite3_close(db: *mut Sqlite3) -> c_int;
    fn sqlite3_errmsg(db: *mut Sqlite3) -> *const c_char;
    fn sqlite3_exec(
        db: *mut Sqlite3,
        sql: *const c_char,
        cb: *const c_void,
        arg: *mut c_void,
        errmsg: *mut *mut c_char,
    ) -> c_int;
    fn sqlite3_free(ptr: *mut c_void);
    fn sqlite3_prepare_v2(
        db: *mut Sqlite3,
        sql: *const c_char,
        n_byte: c_int,
        pp_stmt: *mut *mut Sqlite3Stmt,
        pz_tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_bind_int64(stmt: *mut Sqlite3Stmt, idx: c_int, val: i64) -> c_int;
    fn sqlite3_bind_text(
        stmt: *mut Sqlite3Stmt,
        idx: c_int,
        val: *const c_char,
        n: c_int,
        destructor: isize,
    ) -> c_int;
    fn sqlite3_bind_null(stmt: *mut Sqlite3Stmt, idx: c_int) -> c_int;
    fn sqlite3_step(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_finalize(stmt: *mut Sqlite3Stmt) -> c_int;
    fn sqlite3_column_int64(stmt: *mut Sqlite3Stmt, col: c_int) -> i64;
    fn sqlite3_column_text(stmt: *mut Sqlite3Stmt, col: c_int) -> *const u8;
    fn sqlite3_column_bytes(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_last_insert_rowid(db: *mut Sqlite3) -> i64;
    fn sqlite3_changes(db: *mut Sqlite3) -> c_int;
}

/// Upper bound on layers per spec. Every layer view re-parses the whole spec, so the
/// cost of verifying grows with the square of the layer count.
pub const MAX_LAYERS: usize = 64;

pub enum BindVal<'a> {
    Int(i64),
    Text(&'a str),
    OptText(Option<&'a str>),
}

pub struct Db {
    handle: *mut Sqlite3,
}

impl Drop for Db {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { sqlite3_close(self.handle) };
        }
    }
}

impl Db {
    pub fn open(path: &str) -> Result<Self, String> {
        let cpath = CString::new(path).map_err(|_| "invalid db path".to_string())?;
        let mut handle: *mut Sqlite3 = ptr::null_mut();
        let rc = unsafe { sqlite3_open(cpath.as_ptr(), &mut handle) };
        if rc != SQLITE_OK {
            let msg = if handle.is_null() {
                "sqlite3_open failed".to_string()
            } else {
                let s = unsafe { CStr::from_ptr(sqlite3_errmsg(handle)) }
                    .to_string_lossy()
                    .into_owned();
                unsafe { sqlite3_close(handle) };
                s
            };
            return Err(msg);
        }
        let db = Self { handle };
        db.exec("PRAGMA foreign_keys = ON;")?;
        db.init_schema()?;
        Ok(db)
    }

    pub fn exec(&self, sql: &str) -> Result<(), String> {
        let csql = CString::new(sql).map_err(|_| "invalid sql".to_string())?;
        let mut errmsg: *mut c_char = ptr::null_mut();
        let rc = unsafe {
            sqlite3_exec(
                self.handle,
                csql.as_ptr(),
                ptr::null(),
                ptr::null_mut(),
                &mut errmsg,
            )
        };
        if rc != SQLITE_OK {
            let msg = if errmsg.is_null() {
                self.last_error()
            } else {
                let s = unsafe { CStr::from_ptr(errmsg) }.to_string_lossy().into_owned();
                unsafe { sqlite3_free(errmsg as *mut c_void) };
                s
            };
            return Err(msg);
        }
        Ok(())
    }

    fn last_error(&self) -> String {
        unsafe { CStr::from_ptr(sqlite3_errmsg(self.handle)) }
            .to_string_lossy()
            .into_owned()
    }

    pub fn execute(&self, sql: &str, params: &[BindVal<'_>]) -> Result<i64, String> {
        let stmt = self.prepare_and_bind(sql, params)?;
        let rc = unsafe { sqlite3_step(stmt) };
        unsafe { sqlite3_finalize(stmt) };
        if rc != SQLITE_DONE && rc != SQLITE_ROW {
            return Err(self.last_error());
        }
        Ok(unsafe { sqlite3_last_insert_rowid(self.handle) })
    }

    pub fn query<T, F>(&self, sql: &str, params: &[BindVal<'_>], mut f: F) -> Result<Vec<T>, String>
    where
        F: FnMut(&Row) -> T,
    {
        let stmt = self.prepare_and_bind(sql, params)?;
        let mut rows = Vec::new();
        loop {
            let rc = unsafe { sqlite3_step(stmt) };
            if rc == SQLITE_ROW {
                rows.push(f(&Row { stmt }));
            } else if rc == SQLITE_DONE {
                break;
            } else {
                unsafe { sqlite3_finalize(stmt) };
                return Err(self.last_error());
            }
        }
        unsafe { sqlite3_finalize(stmt) };
        Ok(rows)
    }

    fn prepare_and_bind(&self, sql: &str, params: &[BindVal<'_>]) -> Result<*mut Sqlite3Stmt, String> {
        let csql = CString::new(sql).map_err(|_| "invalid sql".to_string())?;
        let mut stmt: *mut Sqlite3Stmt = ptr::null_mut();
        let rc = unsafe {
            sqlite3_prepare_v2(self.handle, csql.as_ptr(), -1, &mut stmt, ptr::null_mut())
        };
        if rc != SQLITE_OK {
            return Err(self.last_error());
        }
        for (i, p) in params.iter().enumerate() {
            let idx = (i + 1) as c_int;
            let brc = match p {
                BindVal::Int(v) => unsafe { sqlite3_bind_int64(stmt, idx, *v) },
                BindVal::Text(s) => unsafe {
                    sqlite3_bind_text(
                        stmt,
                        idx,
                        s.as_ptr() as *const c_char,
                        s.len() as c_int,
                        SQLITE_TRANSIENT,
                    )
                },
                BindVal::OptText(Some(s)) => unsafe {
                    sqlite3_bind_text(
                        stmt,
                        idx,
                        s.as_ptr() as *const c_char,
                        s.len() as c_int,
                        SQLITE_TRANSIENT,
                    )
                },
                BindVal::OptText(None) => unsafe { sqlite3_bind_null(stmt, idx) },
            };
            if brc != SQLITE_OK {
                unsafe { sqlite3_finalize(stmt) };
                return Err(self.last_error());
            }
        }
        Ok(stmt)
    }

    fn init_schema(&self) -> Result<(), String> {
        self.exec(
            r#"
            CREATE TABLE IF NOT EXISTS layers (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                name        TEXT NOT NULL UNIQUE,
                parent_name TEXT,
                subsystem   TEXT NOT NULL DEFAULT 'Payments',
                sort_order  INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS systems (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                groups_csv  TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS groups (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                parents_csv TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resources (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name          TEXT NOT NULL,
                is_refinement INTEGER NOT NULL DEFAULT 0,
                initial_state TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resource_states (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                mapped_to   TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resource_fields (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                field_type  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS resource_indexes (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                is_unique   INTEGER NOT NULL DEFAULT 0,
                columns_csv TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS relations (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                left_type   TEXT NOT NULL,
                right_type  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS rules (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                body        TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS liveness_rules (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name          TEXT NOT NULL,
                res_name      TEXT NOT NULL,
                from_state    TEXT NOT NULL,
                targets_pipe  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS permissions (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                action_name TEXT NOT NULL,
                params_csv  TEXT NOT NULL,
                body        TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS actions (
                id               INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id         INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                system_name      TEXT NOT NULL DEFAULT '',
                name             TEXT NOT NULL,
                is_refinement    INTEGER NOT NULL DEFAULT 0,
                idempotent       INTEGER NOT NULL DEFAULT 0,
                idempotency_key  TEXT NOT NULL DEFAULT '',
                distributed_lock TEXT NOT NULL DEFAULT '',
                timeout_ms       INTEGER NOT NULL DEFAULT 0,
                best_effort      INTEGER NOT NULL DEFAULT 0,
                params_decl      TEXT NOT NULL DEFAULT '',
                return_type      TEXT NOT NULL DEFAULT '',
                faults_csv       TEXT NOT NULL DEFAULT '',
                calls_csv        TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS action_branches (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                action_id   INTEGER NOT NULL REFERENCES actions(id) ON DELETE CASCADE,
                sort_order  INTEGER NOT NULL DEFAULT 0,
                category    TEXT NOT NULL,
                subcode     TEXT NOT NULL DEFAULT '',
                spawns_csv  TEXT NOT NULL DEFAULT '',
                body_txt    TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS events (
                id              INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id        INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                system_name     TEXT NOT NULL DEFAULT '',
                name            TEXT NOT NULL,
                idempotent      INTEGER NOT NULL DEFAULT 0,
                idempotency_key TEXT NOT NULL DEFAULT '',
                distributed_lock TEXT NOT NULL DEFAULT '',
                params_decl     TEXT NOT NULL,
                calls_csv       TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS event_handlers (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                event_id    INTEGER NOT NULL REFERENCES events(id) ON DELETE CASCADE,
                sort_order  INTEGER NOT NULL DEFAULT 0,
                state_name  TEXT NOT NULL,
                calls_csv   TEXT NOT NULL DEFAULT '',
                spawns_csv  TEXT NOT NULL DEFAULT '',
                body_txt    TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS delegations (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                from_layer_id INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                target_layer  TEXT NOT NULL,
                item_kind     TEXT NOT NULL,
                item_name     TEXT NOT NULL,
                categories    TEXT NOT NULL DEFAULT ''
            );
            "#,
        )?;
        self.add_missing_columns()
    }

    /// Upgrades databases created before a column existed: `CREATE TABLE IF NOT EXISTS`
    /// leaves an old table untouched, so newer columns are added here.
    fn add_missing_columns(&self) -> Result<(), String> {
        const ADDED_COLUMNS: [(&str, &str, &str); 2] = [
            ("actions", "best_effort", "INTEGER NOT NULL DEFAULT 0"),
            ("events", "distributed_lock", "TEXT NOT NULL DEFAULT ''"),
        ];
        for (table, column, declaration) in ADDED_COLUMNS {
            let present = self.query(
                &format!("SELECT COUNT(*) FROM pragma_table_info('{}') WHERE name = ?", table),
                &[BindVal::Text(column)],
                |r| r.int(0),
            )?[0] > 0;
            if !present {
                self.exec(&format!("ALTER TABLE {} ADD COLUMN {} {};", table, column, declaration))?;
            }
        }
        Ok(())
    }

    pub fn seed_if_empty(&self) -> Result<(), String> {
        let count = self.query("SELECT COUNT(*) FROM layers", &[], |r| r.int(0))?[0];
        if count == 0 {
            self.reset_to_banking_example()?;
        }
        Ok(())
    }

    pub fn reset_to_banking_example(&self) -> Result<(), String> {
        self.in_transaction(|| self.insert_banking_example())
    }

    /// Runs `body` in a transaction; any error, including a failed commit, rolls back
    /// so the connection is never left inside an open transaction. Uses a savepoint so
    /// calls nest: the web server wraps each write request in one, and an import inside
    /// it opens another.
    pub fn in_transaction<T>(&self, body: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        self.exec("SAVEPOINT bspec_tx;")?;
        let result = body().and_then(|value| self.exec("RELEASE bspec_tx;").map(|_| value));
        if result.is_err() {
            let _ = self.exec("ROLLBACK TO bspec_tx; RELEASE bspec_tx;");
        }
        result
    }

    /// Rows changed by the last INSERT/UPDATE/DELETE (rows matched, for an UPDATE).
    pub fn changes(&self) -> i64 {
        unsafe { sqlite3_changes(self.handle) as i64 }
    }

    pub fn layer_count(&self) -> Result<usize, String> {
        Ok(self.query("SELECT COUNT(*) FROM layers", &[], |r| r.int(0))?[0] as usize)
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
        for (ord, cat, sub) in [
            (0, "Unauthorized", ""),
            (1, "NotFound", ""),
            (2, "InvalidState", ""),
            (3, "RuleViolation", "insufficient_funds"),
            (4, "DuplicateRequest", ""),
            (5, "ResourceUnavailable", ""),
            (6, "Timeout", ""),
            (7, "Ok", ""),
        ] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode) VALUES (?, ?, ?, ?)",
                &[BindVal::Int(act_ledger), BindVal::Int(ord), BindVal::Text(cat), BindVal::Text(sub)],
            )?;
        }

        let act_p = self.execute(
            "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, params_decl, return_type, faults_csv, calls_csv) VALUES (?, 'Payments', 'InitiateTransfer', 0, 1, 'req_id', 'src: Account, dst: Account, amount: int, req_id: key', '', '', '')",
            &[BindVal::Int(prod)],
        )?;
        let prod_ok_flow = "tx \"DebitAccount\" locks(src) {\n    assume src.state == Active and amount > 0 and src.balance >= amount\n    src.balance = src.balance - amount\n}\ncall Ledger.PostTransfer(src, dst, amount, req_id)";
        let prod_timeout_flow = "tx \"RefundOnTimeout\" locks(src) {\n    assume src.state == Active and amount >= 0\n    src.balance = src.balance + amount\n}";
        for (ord, cat, sub, body) in [
            (0, "Unauthorized", "", ""),
            (1, "NotFound", "", ""),
            (2, "InvalidState", "", ""),
            (3, "RuleViolation", "bad_amount", ""),
            (4, "RuleViolation", "insufficient_funds", ""),
            (5, "ConcurrencyConflict", "", ""),
            (6, "DuplicateRequest", "", ""),
            (7, "ResourceUnavailable", "", ""),
            (8, "Timeout", "", prod_timeout_flow),
            (9, "Ok", "", prod_ok_flow),
        ] {
            self.execute(
                "INSERT INTO action_branches (action_id, sort_order, category, subcode, body_txt) VALUES (?, ?, ?, ?, ?)",
                &[BindVal::Int(act_p), BindVal::Int(ord), BindVal::Text(cat), BindVal::Text(sub), BindVal::Text(body)],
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
                "INSERT INTO action_branches (action_id, sort_order, category, subcode, body_txt) VALUES (?, ?, ?, '', ?)",
                &[BindVal::Int(act_fraud), BindVal::Int(ord), BindVal::Text(cat), BindVal::Text(body)],
            )?;
        }

        let act_a = self.execute(
            "INSERT INTO actions (layer_id, name, is_refinement, params_decl, faults_csv) VALUES (?, 'InitiateTransfer', 1, '', '')",
            &[BindVal::Int(anal)],
        )?;
        let timeout_flow = "tx \"ScheduleReconciliation\" {\n    spawn ReconciliationRequired\n}";
        self.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, 0, 'PaymentRailTimeout', '', '', ?)",
            &[BindVal::Int(act_a), BindVal::Text(timeout_flow)],
        )?;
        let ok_flow = "let risk = call FraudEngine.CheckRisk(src, amount)\nif risk > 80 {\n    tx \"FlagHighRisk\" locks(src) {\n        src.state = Frozen\n        spawn CollectionsAlert(src)\n    }\n} else {\n    tx \"ReserveFunds\" locks(src) {\n        assume src.state == Active and amount > 0 and src.reserved + amount <= src.balance and src != dst\n        src.reserved = src.reserved + amount\n        let t = create Transfer { src: src, dst: dst, amount: amount }\n    }\n    call Ledger.PostTransfer(src, dst, amount, req_id)\n}";
        self.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, 1, 'Ok', '', '', ?)",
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
                "INSERT INTO action_branches (action_id, sort_order, category, subcode) VALUES (?, ?, ?, '')",
                &[BindVal::Int(act_e), BindVal::Int(ord), BindVal::Text(cat)],
            )?;
        }

        Ok(())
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

    /// Imports a parsed spec, replacing all data, but only if it is valid: every layer view
    /// of the input must pass layer resolution and sema (`parse_fresh` re-parses the same
    /// input), and the stored copy must render back into a spec that passes them too.
    /// Storing an invalid spec would silently "fix" it, e.g. by dropping a `map` of a typo.
    pub fn import_checked(
        &self,
        label: &str,
        spec: &Spec,
        parse_fresh: impl Fn() -> Result<Spec, String>,
    ) -> Result<(), String> {
        let explicit_layers = spec.layers.iter().filter(|l| !l.is_implicit).count();
        if explicit_layers > MAX_LAYERS {
            return Err(format!("spec has {} layers; at most {} are supported", explicit_layers, MAX_LAYERS));
        }
        check_layer_views(label, parse_fresh, ViewCheck::Semantics).map_err(|e| format!("spec rejected: {}", e))?;
        self.replace_from_spec_if(spec, || {
            let stored = self.render_all_bspec()?;
            check_layer_views("stored spec", || parse_source("stored.bspec", &stored), ViewCheck::Semantics)
                .map_err(|e| format!("internal error: the stored spec no longer checks: {}", e))
        })
    }

    fn replace_from_spec_inner(&self, spec: &Spec) -> Result<(), String> {
        self.exec("DELETE FROM layers;")?;

        let default_sub = spec
            .subsystems
            .first()
            .map(|s| s.as_str())
            .unwrap_or("Main");

        let mut layer_ids: Vec<i64> = Vec::new();
        if spec.layers.is_empty() {
            let lid = self.execute(
                "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES ('default', NULL, ?, 0)",
                &[BindVal::Text(default_sub)],
            )?;
            layer_ids.push(lid);
        } else {
            for (i, l) in spec.layers.iter().enumerate() {
                let lid = self.execute(
                    "INSERT INTO layers (name, parent_name, subsystem, sort_order) VALUES (?, ?, ?, ?)",
                    &[
                        BindVal::Text(&l.name),
                        BindVal::OptText(l.parent_name.as_deref()),
                        BindVal::Text(default_sub),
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
            for st in &rr.added_states {
                let mapped = rr
                    .state_maps
                    .iter()
                    .find(|m| &m.child_state == st)
                    .map(|m| m.parent_state.as_str())
                    .unwrap_or("");
                self.execute(
                    "INSERT INTO resource_states (resource_id, name, mapped_to) VALUES (?, ?, ?)",
                    &[BindVal::Int(rid), BindVal::Text(st), BindVal::Text(mapped)],
                )?;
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

        for act in &spec.actions {
            let sys_name = act
                .system_idx
                .and_then(|i| spec.systems.get(i))
                .map(|s| s.name.as_str())
                .unwrap_or("");
            let params = format_params(&act.params);
            let ret_ty = act
                .return_type
                .as_ref()
                .map(format_param_type)
                .unwrap_or_default();
            let fcsv = act.declared_faults.join(", ");
            let ccsv = act.calls.join(", ");
            let ikey = act.idempotency_key.as_deref().unwrap_or("");
            let dlock = act.distributed_lock.as_deref().unwrap_or("");
            let tms = act.timeout_ms.unwrap_or(0) as i64;
            let aid = self.execute(
                "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, params_decl, return_type, faults_csv, calls_csv) VALUES (?, ?, ?, 0, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(act.layer_idx)),
                    BindVal::Text(sys_name),
                    BindVal::Text(&act.name),
                    BindVal::Int(if act.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::Text(dlock),
                    BindVal::Int(tms),
                    BindVal::Int(if act.best_effort { 1 } else { 0 }),
                    BindVal::Text(&params),
                    BindVal::Text(&ret_ty),
                    BindVal::Text(&fcsv),
                    BindVal::Text(&ccsv),
                ],
            )?;
            for (ord, br) in act.branches.iter().enumerate() {
                let sub = br.subcode.as_deref().unwrap_or("");
                let sp = br.spawns.join(", ");
                let body = format_stmts(&br.body, 0);
                self.execute(
                    "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
                    &[
                        BindVal::Int(aid),
                        BindVal::Int(ord as i64),
                        BindVal::Text(br.category.as_str()),
                        BindVal::Text(sub),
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
            let dlock = ra.distributed_lock.as_deref().unwrap_or("");
            let tms = ra.timeout_ms.unwrap_or(0) as i64;
            let aid = self.execute(
                "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, params_decl, return_type, faults_csv, calls_csv) VALUES (?, '', ?, 1, ?, ?, ?, ?, ?, '', '', ?, ?)",
                &[
                    BindVal::Int(lid_for(ra.layer_idx)),
                    BindVal::Text(&ra.name),
                    BindVal::Int(if ra.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::Text(dlock),
                    BindVal::Int(tms),
                    BindVal::Int(if ra.best_effort { 1 } else { 0 }),
                    BindVal::Text(&fcsv),
                    BindVal::Text(&ccsv),
                ],
            )?;
            for (ord, br) in ra.branches.iter().enumerate() {
                let sub = br.subcode.as_deref().unwrap_or("");
                let sp = br.spawns.join(", ");
                let body = format_stmts(&br.body, 0);
                self.execute(
                    "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, ?, ?, ?, ?, ?)",
                    &[
                        BindVal::Int(aid),
                        BindVal::Int(ord as i64),
                        BindVal::Text(br.category.as_str()),
                        BindVal::Text(sub),
                        BindVal::Text(&sp),
                        BindVal::Text(&body),
                    ],
                )?;
            }
        }

        for ev in &spec.events {
            let sys_name = ev
                .system_idx
                .and_then(|i| spec.systems.get(i))
                .map(|s| s.name.as_str())
                .unwrap_or("");
            let params = format_params(&ev.params);
            let ccsv = ev.calls.join(", ");
            let ikey = ev.idempotency_key.as_deref().unwrap_or("");
            let dlock = ev.distributed_lock.as_deref().unwrap_or("");
            let eid = self.execute(
                "INSERT INTO events (layer_id, system_name, name, idempotent, idempotency_key, distributed_lock, params_decl, calls_csv) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                &[
                    BindVal::Int(lid_for(ev.layer_idx)),
                    BindVal::Text(sys_name),
                    BindVal::Text(&ev.name),
                    BindVal::Int(if ev.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::Text(dlock),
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
                    DelegateItem::ActionCategories {
                        action_name,
                        categories,
                        ..
                    } => {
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
                    DelegateItem::State {
                        res_name,
                        state_name,
                        ..
                    } => {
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
        // Systems (also usable as Actors in permissions)
        let systems = self.query(
            "SELECT name, groups_csv FROM systems WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.text(0), r.text(1)),
        )?;
        for (name, grps) in systems {
            if grps.trim().is_empty() {
                out.push_str(&format!("system {}\n", name));
            } else {
                out.push_str(&format!("system {} in {}\n", name, grps));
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
            let states = self.query(
                "SELECT name, mapped_to FROM resource_states WHERE resource_id = ? ORDER BY id",
                &[BindVal::Int(rid)],
                |r| (r.text(0), r.text(1)),
            )?;
            if !states.is_empty() {
                let names: Vec<&str> = states.iter().map(|(n, _)| n.as_str()).collect();
                out.push_str(&format!("    states {{ {} }}\n", names.join(", ")));
            }
            if !is_ref && !init_st.is_empty() {
                out.push_str(&format!("    initial {}\n", init_st));
            }
            for (sn, mapped) in &states {
                if !mapped.trim().is_empty() {
                    out.push_str(&format!("    map {} -> {}\n", sn, mapped));
                }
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

        // Actions & Refinements
        let actions = self.query(
            "SELECT id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, params_decl, return_type, faults_csv, calls_csv, best_effort FROM actions WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0, r.int(4) != 0, r.text(5), r.text(6), r.int(7), r.text(8), r.text(9), r.text(10), r.text(11), r.int(12) != 0),
        )?;
        for (aid, sys_name, name, is_ref, is_idem, idem_key, dlock, timeout_ms, params, ret_ty, faults_csv, calls_csv, best_effort) in actions {
            if !sys_name.trim().is_empty() {
                out.push_str(&format!("system {}\n", sys_name.trim()));
            }
            let idem_clause = if is_idem {
                if idem_key.trim().is_empty() {
                    " idempotent".to_string()
                } else {
                    format!(" idempotent by({})", idem_key.trim())
                }
            } else {
                String::new()
            };
            let ser_clause = serialized_clause(&name, &dlock);
            let best_effort_clause = if best_effort { " best_effort" } else { "" };
            let to_clause = if timeout_ms > 0 {
                format!(" timeout {}ms", timeout_ms)
            } else {
                String::new()
            };
            let ret_clause = if ret_ty.trim().is_empty() {
                String::new()
            } else {
                format!(" -> {}", ret_ty.trim())
            };
            let faults_clause = if faults_csv.trim().is_empty() {
                String::new()
            } else {
                format!(" faults {{ {} }}", faults_csv.trim())
            };
            let calls_clause = if calls_csv.trim().is_empty() {
                String::new()
            } else {
                format!(" calls {}", calls_csv.trim())
            };
            if is_ref {
                out.push_str(&format!("refine action {}{}{}{}{}{}{} {{\n", name, idem_clause, ser_clause, best_effort_clause, to_clause, faults_clause, calls_clause));
            } else {
                out.push_str(&format!("action {}({}){}{}{}{}{}{}{} {{\n", name, params, ret_clause, idem_clause, ser_clause, best_effort_clause, to_clause, faults_clause, calls_clause));
            }
            let branches = self.query(
                "SELECT category, subcode, spawns_csv, body_txt FROM action_branches WHERE action_id = ? ORDER BY sort_order, id",
                &[BindVal::Int(aid)],
                |r| (r.text(0), r.text(1), r.text(2), r.text(3)),
            )?;
            for (cat, sub, sp, body_txt) in branches {
                out.push_str(&format!("    on {}", cat));
                if !sub.trim().is_empty() {
                    out.push_str(&format!("(\"{}\")", sub));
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

        // Events
        let events = self.query(
            "SELECT id, system_name, name, idempotent, idempotency_key, params_decl, calls_csv, distributed_lock FROM events WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer.id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0, r.text(4), r.text(5), r.text(6), r.text(7)),
        )?;
        for (eid, sys_name, name, is_idem, idem_key, params, calls_csv, dlock) in events {
            if !sys_name.trim().is_empty() {
                out.push_str(&format!("system {}\n", sys_name.trim()));
            }
            let idem_clause = if is_idem {
                if idem_key.trim().is_empty() {
                    " idempotent".to_string()
                } else {
                    format!(" idempotent by({})", idem_key.trim())
                }
            } else {
                String::new()
            };
            let calls_clause = if calls_csv.trim().is_empty() {
                String::new()
            } else {
                format!(" calls {}", calls_csv.trim())
            };
            let ser_clause = serialized_clause(&name, &dlock);
            out.push_str(&format!("event {}({}){}{}{} {{\n", name, params, idem_clause, ser_clause, calls_clause));
            let handlers = self.query(
                "SELECT state_name, calls_csv, spawns_csv, body_txt FROM event_handlers WHERE event_id = ? ORDER BY sort_order, id",
                &[BindVal::Int(eid)],
                |r| (r.text(0), r.text(1), r.text(2), r.text(3)),
            )?;
            for (st, cl, sp, body_txt) in handlers {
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

        Ok(out)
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

/// Checks every layer view of a spec. `parse_fresh` must return a newly parsed spec on
/// each call because layer resolution rewrites the spec it is given.
pub fn check_layer_views(
    label: &str,
    parse_fresh: impl Fn() -> Result<Spec, String>,
    depth: ViewCheck,
) -> Result<(), String> {
    let views = layer_views(&parse_fresh()?);
    for view in views {
        let mut spec = parse_fresh()?;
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

/// Parses rendered or imported source text into a fresh spec.
pub fn parse_source(label: &str, source: &str) -> Result<Spec, String> {
    let mut spec = Spec::default();
    crate::parser::parse_into_spec(label, source, &mut spec)?;
    Ok(spec)
}

pub struct Row {
    stmt: *mut Sqlite3Stmt,
}

impl Row {
    pub fn int(&self, col: c_int) -> i64 {
        unsafe { sqlite3_column_int64(self.stmt, col) }
    }

    /// Reads the full stored text. The length comes from `sqlite3_column_bytes` rather than
    /// a NUL terminator, so text containing NUL reads back exactly as it was written.
    pub fn opt_text(&self, col: c_int) -> Option<String> {
        // Per the SQLite docs, call column_text before column_bytes so the length refers
        // to the UTF-8 representation.
        let ptr = unsafe { sqlite3_column_text(self.stmt, col) };
        if ptr.is_null() {
            return None;
        }
        let len = unsafe { sqlite3_column_bytes(self.stmt, col) }.max(0) as usize;
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
        Some(String::from_utf8_lossy(bytes).into_owned())
    }

    pub fn text(&self, col: c_int) -> String {
        self.opt_text(col).unwrap_or_default()
    }
}

#[derive(Debug, Clone)]
pub struct LayerRow {
    pub id: i64,
    pub name: String,
    pub parent_name: Option<String>,
    pub subsystem: String,
    pub _sort_order: i64,
}

/// Renders a stored `distributed_lock`. The parser stores a bare `serialized` as
/// `self:<name>`, so only that exact value may be written back in the bare form.
fn serialized_clause(decl_name: &str, distributed_lock: &str) -> String {
    let lock = distributed_lock.trim();
    if lock.is_empty() {
        String::new()
    } else if lock == format!("self:{}", decl_name) {
        " serialized".to_string()
    } else {
        format!(" serialized(\"{}\")", lock)
    }
}

fn format_value_type(ty: &ValueType) -> String {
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
        _ => "int".to_string(),
    }
}

fn format_params(params: &[ParamDecl]) -> String {
    params
        .iter()
        .map(|p| format!("{}: {}", p._name, format_param_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_stmts(stmts: &[Stmt], indent: usize) -> String {
    let mut lines = Vec::new();
    let pad = "    ".repeat(indent);
    for st in stmts {
        match &st.kind {
            StmtKind::LetCall { var_name, callee, args, retries, best_effort, has_arg_list } => {
                let t_pfx = if *best_effort { "try " } else { "" };
                let r_sfx = if *retries > 0 { format!(" retries {}", retries) } else { String::new() };
                if !has_arg_list {
                    lines.push(format!("{}let {} = {}call {}{}", pad, var_name, t_pfx, callee, r_sfx));
                } else {
                    let a: Vec<String> = args.iter().map(format_expr).collect();
                    lines.push(format!("{}let {} = {}call {}({}){}", pad, var_name, t_pfx, callee, a.join(", "), r_sfx));
                }
            }
            StmtKind::Call { callee, args, retries, best_effort, has_arg_list } => {
                let t_pfx = if *best_effort { "try " } else { "" };
                let r_sfx = if *retries > 0 { format!(" retries {}", retries) } else { String::new() };
                if !has_arg_list {
                    lines.push(format!("{}{}call {}{}", pad, t_pfx, callee, r_sfx));
                } else {
                    let a: Vec<String> = args.iter().map(format_expr).collect();
                    lines.push(format!("{}{}call {}({}){}", pad, t_pfx, callee, a.join(", "), r_sfx));
                }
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
            StmtKind::Delete { target_name, by_key } => {
                match by_key {
                    Some(k) => lines.push(format!("{}delete {} by({})", pad, target_name, format_expr(k))),
                    None => lines.push(format!("{}delete {}", pad, target_name)),
                }
            }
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
            StmtKind::Tx { label, locks, body } => {
                let lock_clause = if locks.is_empty() {
                    String::new()
                } else {
                    format!(" locks({})", locks.join(", "))
                };
                let hdr = match label {
                    Some(lbl) => format!("{}tx \"{}\"{} {{\n", pad, lbl, lock_clause),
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
fn format_expr(e: &Expr) -> String {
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
    fn text_with_nul_reads_back_in_full() {
        let db = Db::open(":memory:").unwrap();
        let stored = "true /* \u{0} */ tail";
        let read = db
            .query("SELECT ?", &[BindVal::Text(stored)], |r| r.text(0))
            .unwrap();
        assert_eq!(read, vec![stored.to_string()]);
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

    /// Findings (kind, subject) of one view, or the first resolution/sema error.
    fn check_view(source: &str, view: Option<&str>) -> ViewOutcome {
        let mut spec = parse_source("spec.bspec", source)?;
        crate::layers::resolve_layers("spec.bspec", &mut spec, view).map_err(|e| e.join("; "))?;
        crate::sema::sema_check("spec.bspec", &mut spec).map_err(|e| e.join("; "))?;
        let options = crate::verify::VerifyOptions { scope: 3, json_mode: false };
        let mut findings: Vec<(String, String)> = crate::verify::verify_spec_collect("spec.bspec", &spec, options)
            .into_iter()
            .map(|f| (f.kind, f.subject))
            .collect();
        findings.sort();
        Ok(findings)
    }

    /// Outcomes keyed by view; an unlayered spec is stored as one layer named `default`.
    fn check_all_views(source: &str) -> Vec<(String, ViewOutcome)> {
        let spec = parse_source("spec.bspec", source).expect("parses");
        layer_views(&spec)
            .into_iter()
            .map(|view| {
                let key = view.clone().unwrap_or_else(|| "default".to_string());
                (key, check_view(source, view.as_deref()))
            })
            .collect()
    }

    fn round_trip(path: &Path) -> Result<(), String> {
        let source = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
        let Ok(spec) = parse_source("spec.bspec", &source) else { return Ok(()) };
        if !spec.imports.is_empty() {
            return Ok(()); // imports are resolved relative to the file by the CLI, not here
        }
        let original = check_all_views(&source);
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
        let after = check_all_views(&rendered);
        if after != original {
            return Err(format!("outcome changed\n  before: {:?}\n  after:  {:?}\n--- rendered ---\n{}", original, after, rendered));
        }
        Ok(())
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
}
