use std::cell::Cell;
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};
use std::ptr;

use crate::ast::*;

mod stored_copy;

/* ---- Minimal FFI to system libsqlite3.so (zero external crates) ---- */

enum Sqlite3 {}
enum Sqlite3Stmt {}

const SQLITE_OK: c_int = 0;
const SQLITE_ROW: c_int = 100;
const SQLITE_DONE: c_int = 101;
const SQLITE_TRANSIENT: isize = -1;
const SQLITE_NULL: c_int = 5;
/// Primary result codes of lock contention: another connection holds a lock this statement
/// needs (`BUSY`), or a shared-cache table lock (`LOCKED`).
const SQLITE_BUSY: c_int = 5;
const SQLITE_LOCKED: c_int = 6;

#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open(filename: *const c_char, pp_db: *mut *mut Sqlite3) -> c_int;
    fn sqlite3_close(db: *mut Sqlite3) -> c_int;
    fn sqlite3_errmsg(db: *mut Sqlite3) -> *const c_char;
    fn sqlite3_errcode(db: *mut Sqlite3) -> c_int;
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
    fn sqlite3_column_type(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_column_text(stmt: *mut Sqlite3Stmt, col: c_int) -> *const u8;
    fn sqlite3_column_bytes(stmt: *mut Sqlite3Stmt, col: c_int) -> c_int;
    fn sqlite3_last_insert_rowid(db: *mut Sqlite3) -> i64;
    fn sqlite3_changes(db: *mut Sqlite3) -> c_int;
}

/// Upper bound on layers per spec. Every layer view re-parses the whole spec, so the
/// cost of verifying grows with the square of the layer count.
pub const MAX_LAYERS: usize = 64;

/// The current schema as (table, column definitions), parents before children. Old DBs are
/// upgraded to it on open (see `Db::init_schema`), so a column is added or changed here only.
const SCHEMA: &[(&str, &str)] = &[
    (
        "layers",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         name        TEXT NOT NULL UNIQUE, \
         parent_name TEXT, \
         subsystem   TEXT NOT NULL DEFAULT 'Payments', \
         sort_order  INTEGER NOT NULL DEFAULT 0",
    ),
    (
        "systems",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         groups_csv  TEXT NOT NULL DEFAULT ''",
    ),
    (
        "groups",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         parents_csv TEXT NOT NULL DEFAULT ''",
    ),
    (
        "resources",
        "id            INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name          TEXT NOT NULL, \
         is_refinement INTEGER NOT NULL DEFAULT 0, \
         initial_state TEXT NOT NULL DEFAULT ''",
    ),
    (
        "resource_states",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         mapped_to   TEXT NOT NULL DEFAULT ''",
    ),
    (
        "resource_fields",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         field_type  TEXT NOT NULL",
    ),
    (
        "resource_indexes",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE, \
         is_unique   INTEGER NOT NULL DEFAULT 0, \
         columns_csv TEXT NOT NULL",
    ),
    (
        "relations",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         left_type   TEXT NOT NULL, \
         right_type  TEXT NOT NULL",
    ),
    (
        "rules",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         body        TEXT NOT NULL",
    ),
    (
        "liveness_rules",
        "id            INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name          TEXT NOT NULL, \
         res_name      TEXT NOT NULL, \
         from_state    TEXT NOT NULL, \
         targets_pipe  TEXT NOT NULL",
    ),
    (
        "permissions",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         name        TEXT NOT NULL, \
         action_name TEXT NOT NULL, \
         params_csv  TEXT NOT NULL, \
         body        TEXT NOT NULL",
    ),
    (
        "actions",
        "id               INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id         INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         system_name      TEXT NOT NULL DEFAULT '', \
         name             TEXT NOT NULL, \
         is_refinement    INTEGER NOT NULL DEFAULT 0, \
         idempotent       INTEGER NOT NULL DEFAULT 0, \
         idempotency_key  TEXT NOT NULL DEFAULT '', \
         distributed_lock TEXT, \
         timeout_ms       INTEGER, \
         best_effort      INTEGER NOT NULL DEFAULT 0, \
         http_method      TEXT, \
         http_path        TEXT, \
         params_decl      TEXT NOT NULL DEFAULT '', \
         return_type      TEXT NOT NULL DEFAULT '', \
         faults_csv       TEXT NOT NULL DEFAULT '', \
         calls_csv        TEXT NOT NULL DEFAULT ''",
    ),
    (
        "action_branches",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         action_id   INTEGER NOT NULL REFERENCES actions(id) ON DELETE CASCADE, \
         sort_order  INTEGER NOT NULL DEFAULT 0, \
         category    TEXT NOT NULL, \
         subcode     TEXT, \
         spawns_csv  TEXT NOT NULL DEFAULT '', \
         body_txt    TEXT NOT NULL DEFAULT ''",
    ),
    (
        "events",
        "id              INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id        INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         system_name     TEXT NOT NULL DEFAULT '', \
         name            TEXT NOT NULL, \
         idempotent      INTEGER NOT NULL DEFAULT 0, \
         idempotency_key TEXT NOT NULL DEFAULT '', \
         distributed_lock TEXT, \
         params_decl     TEXT NOT NULL, \
         calls_csv       TEXT NOT NULL DEFAULT ''",
    ),
    (
        "event_handlers",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         event_id    INTEGER NOT NULL REFERENCES events(id) ON DELETE CASCADE, \
         sort_order  INTEGER NOT NULL DEFAULT 0, \
         state_name  TEXT NOT NULL, \
         calls_csv   TEXT NOT NULL DEFAULT '', \
         spawns_csv  TEXT NOT NULL DEFAULT '', \
         body_txt    TEXT NOT NULL DEFAULT ''",
    ),
    (
        "delegations",
        "id            INTEGER PRIMARY KEY AUTOINCREMENT, \
         from_layer_id INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         target_layer  TEXT NOT NULL, \
         item_kind     TEXT NOT NULL, \
         item_name     TEXT NOT NULL, \
         categories    TEXT NOT NULL DEFAULT ''",
    ),
    (
        "meta",
        "key   TEXT PRIMARY KEY, \
         value TEXT NOT NULL",
    ),
];

/// Indexes on the columns rendering and cascading deletes look rows up by. Without them every
/// per-resource or per-action query scans its whole table, and rendering a large spec (2560
/// resources) took a second instead of a few milliseconds.
const INDEXES: &[(&str, &str, &str)] = &[
    ("systems_by_layer", "systems", "layer_id"),
    ("groups_by_layer", "groups", "layer_id"),
    ("resources_by_layer", "resources", "layer_id"),
    ("resource_states_by_resource", "resource_states", "resource_id"),
    ("resource_fields_by_resource", "resource_fields", "resource_id"),
    ("resource_indexes_by_resource", "resource_indexes", "resource_id"),
    ("relations_by_layer", "relations", "layer_id"),
    ("rules_by_layer", "rules", "layer_id"),
    ("liveness_rules_by_layer", "liveness_rules", "layer_id"),
    ("permissions_by_layer", "permissions", "layer_id"),
    ("actions_by_layer", "actions", "layer_id"),
    ("action_branches_by_action", "action_branches", "action_id"),
    ("events_by_layer", "events", "layer_id"),
    ("event_handlers_by_event", "event_handlers", "event_id"),
    ("delegations_by_layer", "delegations", "from_layer_id"),
];

/// `meta` key whose value is `pending` from the creation of a DB until the studio first
/// starts on it (see `Db::seed_if_new`).
const SEED_EXAMPLE_KEY: &str = "seed_example";

/// Stored-data format version, kept in `PRAGMA user_version`.
/// 1: `actions.timeout_ms` is NULL when no timeout is declared (earlier versions stored 0,
///    which made `timeout 0ms` indistinguishable from no timeout).
/// 2: `distributed_lock` and `action_branches.subcode` are NULL when absent (earlier versions
///    stored '', which made `serialized("")` and `on X("")` indistinguishable from none).
/// 3: the subcode half of that conversion again, once: the seeded banking example (and
///    `/api/reset`) still stored '' subcodes in DBs already stamped version 2, so those showed
///    `on X("")`. Locks are left alone: the seed never stored a '' lock, so in a version-2 DB
///    '' is a deliberate `serialized("")`. An `on X("")` is kept where the action also has a
///    plain `on X` (converting it would make two identical branches).
///
/// The first release of version 3 converted '' locks too, and also subcodes next to a plain
/// branch of the same category. DBs it already upgraded cannot be told apart from correct
/// ones (the '' is gone), so nothing is done about them; only fresh upgrades are correct.
/// 4: a qualified action or event (`S.H`) is owned by the system its qualifier names.
///    Earlier versions stored the system of the `system` line before it, so after
///    `system T` an `action S.H` showed as T's (and kept `DELETE /api/systems/<T>` refused).
const DATA_VERSION: i64 = 4;

/// Sets the stored owner of qualified actions and events to their qualifier (version 4).
/// Refinements keep '' (they are rendered as `refine action`, never owned).
const QUALIFIED_OWNERS_FROM_QUALIFIER: &str = "UPDATE actions SET system_name = substr(name, 1, instr(name, '.') - 1)
     WHERE is_refinement = 0 AND instr(name, '.') > 0;
     UPDATE events SET system_name = substr(name, 1, instr(name, '.') - 1)
     WHERE instr(name, '.') > 0;";

/// Before version 2, '' was stored for "no lock"; turns it into NULL.
const EMPTY_LOCKS_TO_NULL: &str = "UPDATE actions SET distributed_lock = NULL WHERE distributed_lock = '';
     UPDATE events SET distributed_lock = NULL WHERE distributed_lock = '';";

/// Turns '' subcodes ("no subcode" in older versions and in the version-2 seed) into NULL,
/// except where the action already has a branch of that category without a subcode: there
/// the '' was written as `on X("")` next to `on X`, and NULL would duplicate the branch.
const EMPTY_SUBCODES_TO_NULL: &str = "UPDATE action_branches SET subcode = NULL
     WHERE subcode = ''
       AND NOT EXISTS (
         SELECT 1 FROM action_branches AS plain
         WHERE plain.action_id = action_branches.action_id
           AND plain.category = action_branches.category
           AND plain.subcode IS NULL);";

fn create_table_sql(table: &str, columns: &str) -> String {
    format!("CREATE TABLE IF NOT EXISTS {} (\n    {}\n);", table, columns)
}

/// One row of `pragma_table_info`.
struct ColumnInfo {
    name: String,
    decl_type: String,
    not_null: bool,
    /// The default as SQL text, e.g. `''` or `0`.
    default_sql: Option<String>,
    primary_key: bool,
}

pub enum BindVal<'a> {
    Int(i64),
    Text(&'a str),
    OptText(Option<&'a str>),
    OptInt(Option<i64>),
}

pub struct Db {
    handle: *mut Sqlite3,
    /// Set when a statement failed because another connection held a lock it needed (see
    /// `take_contention`). Kept beside the error rather than in its message: messages echo
    /// user input, so a marker in the text could be forged by a request.
    contention: Cell<bool>,
}

impl Drop for Db {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { sqlite3_close(self.handle) };
        }
    }
}

impl Db {
    /// Opens (or creates) the DB at `path` and upgrades it to the current schema.
    pub fn open(path: &str) -> Result<Self, String> {
        let db = Self::connect(path)?;
        // Another process (`load` while the studio runs) may hold the file's lock for a
        // moment; wait for it rather than failing the statement with SQLITE_BUSY.
        db.exec("PRAGMA foreign_keys = ON; PRAGMA busy_timeout = 5000;")?;
        db.init_schema()?;
        Ok(db)
    }

    /// A plain connection, schema untouched.
    fn connect(path: &str) -> Result<Self, String> {
        let cpath = CString::new(path).map_err(|_| "invalid db path".to_string())?;
        let mut handle: *mut Sqlite3 = ptr::null_mut();
        let rc = unsafe { sqlite3_open(cpath.as_ptr(), &mut handle) };
        // Dropping the wrapper closes a handle that was allocated despite the error.
        let db = Self { handle, contention: Cell::new(false) };
        if rc != SQLITE_OK {
            return Err(if handle.is_null() { "sqlite3_open failed".to_string() } else { db.last_error() });
        }
        Ok(db)
    }

    /// A connection to an empty in-memory DB holding just the current schema: the reference
    /// that `upgrade_table` compares an existing DB against.
    fn open_schema_reference() -> Result<Self, String> {
        let db = Self::connect(":memory:")?;
        for (table, columns) in SCHEMA {
            db.exec(&create_table_sql(table, columns))?;
        }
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
                self.note_contention(rc);
                s
            };
            return Err(msg);
        }
        Ok(())
    }

    fn last_error(&self) -> String {
        let message = unsafe { CStr::from_ptr(sqlite3_errmsg(self.handle)) }.to_string_lossy().into_owned();
        self.note_contention(unsafe { sqlite3_errcode(self.handle) });
        message
    }

    /// Records that a statement failed with result code `code` if lock contention caused it.
    fn note_contention(&self, code: c_int) {
        if matches!(code & 0xff, SQLITE_BUSY | SQLITE_LOCKED) {
            self.contention.set(true);
        }
    }

    /// Whether a statement failed because another connection held a lock it needed (it gave
    /// up after `busy_timeout`) since the last call; clears the record. Such a statement
    /// changed nothing, so a caller that rolls back what it began may tell its client to
    /// retry. Call it before a unit of work to forget older failures, and after it fails to
    /// tell contention from other errors.
    pub fn take_contention(&self) -> bool {
        self.contention.replace(false)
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

    /// Runs `sql`, whose first column is a parent row's id, and groups the rows `f` reads by
    /// that id, keeping their order. One query for all children instead of one per parent:
    /// a spec with 19 500 actions made rendering run as many queries for their branches.
    pub fn query_grouped<T, F>(&self, sql: &str, params: &[BindVal<'_>], mut f: F) -> Result<HashMap<i64, Vec<T>>, String>
    where
        F: FnMut(&Row) -> T,
    {
        let mut grouped: HashMap<i64, Vec<T>> = HashMap::new();
        for (parent, item) in self.query(sql, params, |r| (r.int(0), f(r)))? {
            grouped.entry(parent).or_default().push(item);
        }
        Ok(grouped)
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
                BindVal::OptInt(Some(v)) => unsafe { sqlite3_bind_int64(stmt, idx, *v) },
                BindVal::OptText(None) | BindVal::OptInt(None) => unsafe { sqlite3_bind_null(stmt, idx) },
            };
            if brc != SQLITE_OK {
                unsafe { sqlite3_finalize(stmt) };
                return Err(self.last_error());
            }
        }
        Ok(stmt)
    }

    /// Creates missing tables and upgrades tables of DBs written by older versions:
    /// `CREATE TABLE IF NOT EXISTS` leaves an existing table as it is, so every column the
    /// current `SCHEMA` has and the table lacks is added with its default, and a table whose
    /// column became nullable is rebuilt. Expected columns come from `SCHEMA` itself (via an
    /// in-memory reference DB), so a new column needs no separate migration entry.
    fn init_schema(&self) -> Result<(), String> {
        let is_new_db = !self.table_exists("layers")?;
        let reference = Self::open_schema_reference()?;
        for (table, columns) in SCHEMA {
            if self.table_exists(table)? {
                self.upgrade_table(table, columns, &reference.table_columns(table)?)
                    .map_err(|e| format!("cannot upgrade table '{}' of this database: {}", table, e))?;
            } else {
                self.exec(&create_table_sql(table, columns))?;
            }
        }
        for (index, table, column) in INDEXES {
            self.exec(&format!("CREATE INDEX IF NOT EXISTS {} ON {} ({});", index, table, column))?;
        }
        if is_new_db {
            self.execute("INSERT INTO meta (key, value) VALUES (?, 'pending')", &[BindVal::Text(SEED_EXAMPLE_KEY)])?;
        }
        let data_version = if is_new_db { DATA_VERSION } else { self.query("PRAGMA user_version", &[], |r| r.int(0))?[0] };
        if data_version < 1 {
            self.exec("UPDATE actions SET timeout_ms = NULL WHERE timeout_ms = 0;")?;
        }
        if data_version < 2 {
            self.exec(EMPTY_LOCKS_TO_NULL)?;
        }
        // Versions 2 and 3 convert subcodes the same way; a DB older than 2 needs it only
        // once. Version 3 also rewrites a lone deliberately imported `on X("")` of a version-2
        // DB as `on X`: such DBs cannot tell it from the seed's '' (and it is rarely meant).
        if data_version < 3 {
            self.exec(EMPTY_SUBCODES_TO_NULL)?;
        }
        if data_version < 4 {
            self.exec(QUALIFIED_OWNERS_FROM_QUALIFIER)?;
        }
        self.exec(&format!("PRAGMA user_version = {};", DATA_VERSION))
    }

    fn table_exists(&self, table: &str) -> Result<bool, String> {
        let count = self.query(
            "SELECT COUNT(*) FROM sqlite_master WHERE type = 'table' AND name = ?",
            &[BindVal::Text(table)],
            |r| r.int(0),
        )?[0];
        Ok(count > 0)
    }

    fn table_columns(&self, table: &str) -> Result<Vec<ColumnInfo>, String> {
        self.query(
            "SELECT name, type, \"notnull\", dflt_value, pk FROM pragma_table_info(?) ORDER BY cid",
            &[BindVal::Text(table)],
            |r| ColumnInfo {
                name: r.text(0),
                decl_type: r.text(1),
                not_null: r.int(2) != 0,
                default_sql: r.opt_text(3),
                primary_key: r.int(4) != 0,
            },
        )
    }

    fn upgrade_table(&self, table: &str, columns: &str, expected: &[ColumnInfo]) -> Result<(), String> {
        let actual = self.table_columns(table)?;
        let find = |name: &str| actual.iter().find(|c| c.name == name);
        for column in expected {
            if find(&column.name).is_none() {
                self.add_column(table, column)?;
            }
        }
        // SQLite cannot drop NOT NULL from a column in place.
        let relaxed = expected.iter().any(|c| !c.not_null && find(&c.name).is_some_and(|old| old.not_null && !old.primary_key));
        if relaxed {
            self.rebuild_table(table, columns, expected)?;
        }
        Ok(())
    }

    fn add_column(&self, table: &str, column: &ColumnInfo) -> Result<(), String> {
        if column.primary_key {
            return Err(format!("missing primary key column '{}'", column.name));
        }
        // Existing rows need a value: a NOT NULL column without a declared default gets
        // the empty value of its type.
        let default_sql = match (&column.default_sql, column.not_null) {
            (Some(d), _) => format!(" DEFAULT {}", d),
            (None, true) if column.decl_type.eq_ignore_ascii_case("INTEGER") => " DEFAULT 0".to_string(),
            (None, true) => " DEFAULT ''".to_string(),
            (None, false) => String::new(),
        };
        let not_null = if column.not_null { " NOT NULL" } else { "" };
        self.exec(&format!(
            "ALTER TABLE {} ADD COLUMN {} {}{}{};",
            table, column.name, column.decl_type, not_null, default_sql
        ))
        .map_err(|e| format!("cannot add column '{}': {}", column.name, e))
    }

    /// Recreates `table` with the current definition, keeping its rows and ids (SQLite's
    /// documented procedure for schema changes ALTER TABLE cannot make). Foreign keys are
    /// off meanwhile so dropping the old table does not cascade into its child tables.
    ///
    /// The AUTOINCREMENT counter (`sqlite_sequence`) is carried over too: the copy would
    /// otherwise restart it at the largest id still present, and ids of deleted rows would be
    /// handed out again (a client holding an old id could then edit an unrelated row).
    fn rebuild_table(&self, table: &str, columns: &str, expected: &[ColumnInfo]) -> Result<(), String> {
        let column_list = expected.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ");
        let staging = format!("{}__upgrade", table);
        self.exec("PRAGMA foreign_keys = OFF;")?;
        let result = self.in_transaction(|| {
            let sequence = self.autoincrement_sequence(table)?;
            self.exec(&create_table_sql(&staging, columns))?;
            self.exec(&format!(
                "INSERT INTO {staging} ({cols}) SELECT {cols} FROM {table}; DROP TABLE {table}; ALTER TABLE {staging} RENAME TO {table};",
                staging = staging,
                cols = column_list,
                table = table
            ))?;
            if let Some(sequence) = sequence {
                self.execute(
                    "UPDATE sqlite_sequence SET seq = MAX(seq, ?) WHERE name = ?",
                    &[BindVal::Int(sequence), BindVal::Text(table)],
                )?;
                if self.changes() == 0 {
                    self.execute(
                        "INSERT INTO sqlite_sequence (name, seq) VALUES (?, ?)",
                        &[BindVal::Text(table), BindVal::Int(sequence)],
                    )?;
                }
            }
            Ok(())
        });
        self.exec("PRAGMA foreign_keys = ON;")?;
        result
    }

    /// The last id AUTOINCREMENT handed out for `table`, if it ever handed one out.
    fn autoincrement_sequence(&self, table: &str) -> Result<Option<i64>, String> {
        if !self.table_exists("sqlite_sequence")? {
            return Ok(None);
        }
        Ok(self
            .query("SELECT seq FROM sqlite_sequence WHERE name = ?", &[BindVal::Text(table)], |r| r.int(0))?
            .into_iter()
            .next())
    }

    /// Stores the banking example in a DB the studio starts on for the first time, unless
    /// something was already stored in it (e.g. by `load`). Only once per DB: a user who
    /// deleted every layer gets an empty spec after a restart, not the example back.
    pub fn seed_if_new(&self) -> Result<(), String> {
        self.in_transaction(|| {
            let pending = self.query("SELECT value FROM meta WHERE key = ?", &[BindVal::Text(SEED_EXAMPLE_KEY)], |r| r.text(0))?
                .first()
                .is_some_and(|value| value == "pending");
            if !pending {
                return Ok(());
            }
            if self.layer_count()? == 0 {
                self.insert_banking_example()?;
            }
            self.execute("UPDATE meta SET value = 'done' WHERE key = ?", &[BindVal::Text(SEED_EXAMPLE_KEY)])?;
            Ok(())
        })
    }

    pub fn reset_to_banking_example(&self) -> Result<(), String> {
        self.in_transaction(|| self.insert_banking_example())
    }

    /// Runs `body` in a transaction; any error, including a failed commit, rolls back
    /// so the connection is never left inside an open transaction. Uses a savepoint so
    /// calls nest: inside the web server's `begin_write` transaction it undoes just the
    /// failed part (a write that broke a layer view), and an import nested in it opens
    /// another.
    pub fn in_transaction<T>(&self, body: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        self.exec("SAVEPOINT bspec_tx;")?;
        let result = body().and_then(|value| self.exec("RELEASE bspec_tx;").map(|_| value));
        if result.is_err() {
            let _ = self.exec("ROLLBACK TO bspec_tx; RELEASE bspec_tx;");
        }
        result
    }

    /// Starts the outermost transaction of a request that writes. `BEGIN IMMEDIATE` takes the
    /// write lock now, so from here until `commit` no other connection can commit: what the
    /// request reads (and checks its write against) is what it writes over. A plain
    /// `SAVEPOINT` only locks at its first read, and a check made before that could be
    /// overtaken by another process's commit. `in_transaction` savepoints nest inside.
    pub fn begin_write(&self) -> Result<(), String> {
        self.exec("BEGIN IMMEDIATE;")
    }

    /// Starts the outermost transaction of a request that only reads. Its first read fixes
    /// the DB version it sees until `commit`, so a response built from several queries
    /// never mixes two versions.
    pub fn begin_read(&self) -> Result<(), String> {
        self.exec("BEGIN DEFERRED;")
    }

    /// Commits the transaction `begin_write`/`begin_read` started. On an error (e.g. the
    /// commit waited too long for another process's readers) the transaction is still open:
    /// the caller must `rollback`.
    pub fn commit(&self) -> Result<(), String> {
        self.exec("COMMIT;")
    }

    /// Rolls back the open transaction, if any; there is nothing to report if none is open.
    pub fn rollback(&self) {
        let _ = self.exec("ROLLBACK;");
    }

    /// SQLite's `PRAGMA data_version`: it differs from the value this connection read last
    /// time if another connection (e.g. `bspec-rs load`) committed in between.
    pub fn data_version(&self) -> Result<i64, String> {
        Ok(self.query("PRAGMA data_version", &[], |r| r.int(0))?[0])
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
        let prod_ok_flow = "tx \"DebitAccount\" locks(src) {\n    assume src.state == Active and amount > 0 and src.balance >= amount\n    src.balance = src.balance - amount\n}\ncall Ledger.PostTransfer(src, dst, amount, req_id)";
        let prod_timeout_flow = "tx \"RefundOnTimeout\" locks(src) {\n    assume src.state == Active and amount >= 0\n    src.balance = src.balance + amount\n}";
        for (ord, cat, sub, body) in [
            (0, "Unauthorized", None, ""),
            (1, "NotFound", None, ""),
            (2, "InvalidState", None, ""),
            (3, "RuleViolation", Some("bad_amount"), ""),
            (4, "RuleViolation", Some("insufficient_funds"), ""),
            (5, "ConcurrencyConflict", None, ""),
            (6, "DuplicateRequest", None, ""),
            (7, "ResourceUnavailable", None, ""),
            (8, "Timeout", None, prod_timeout_flow),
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
        let timeout_flow = "tx \"ScheduleReconciliation\" {\n    assume amount > 0 and src != dst\n    let t = create Transfer { src: src, dst: dst, amount: amount, state: Reconciling }\n    spawn ReconciliationRequired(t)\n}";
        self.execute(
            "INSERT INTO action_branches (action_id, sort_order, category, subcode, spawns_csv, body_txt) VALUES (?, 0, 'PaymentRailTimeout', NULL, '', ?)",
            &[BindVal::Int(act_a), BindVal::Text(timeout_flow)],
        )?;
        let ok_flow = "let risk = call FraudEngine.CheckRisk(src, amount)\nif risk > 80 {\n    tx \"FlagHighRisk\" locks(src) {\n        src.state = Frozen\n        spawn CollectionsAlert(src)\n    }\n} else {\n    tx \"ReserveFunds\" locks(src) {\n        assume src.state == Active and amount > 0 and src.reserved + amount <= src.balance and src != dst\n        src.reserved = src.reserved + amount\n        let t = create Transfer { src: src, dst: dst, amount: amount }\n    }\n    call Ledger.PostTransfer(src, dst, amount, req_id)\n}";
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
                "INSERT INTO actions (layer_id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, best_effort, params_decl, return_type, faults_csv, calls_csv) VALUES (?, '', ?, 1, ?, ?, ?, ?, ?, '', '', ?, ?)",
                &[
                    BindVal::Int(lid_for(ra.layer_idx)),
                    BindVal::Text(&ra.name),
                    BindVal::Int(if ra.idempotent { 1 } else { 0 }),
                    BindVal::Text(ikey),
                    BindVal::OptText(dlock),
                    BindVal::OptInt(timeout_ms),
                    BindVal::Int(if ra.best_effort { 1 } else { 0 }),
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

        // A `system X` line makes X the owner of every action and event after it, up to the
        // next `layer` line; nothing ends that. So the actions and events no system owns come
        // first, then every system of the layer is declared, then the owned ones (each after
        // its own `system X` line). Declaring the systems at the top would hand the unowned
        // ones to the last system declared.
        self.render_actions(layer.id, Ownership::Unowned, &mut out)?;
        self.render_events(layer.id, Ownership::Unowned, &mut out)?;
        self.render_systems(layer.id, &mut out)?;
        self.render_actions(layer.id, Ownership::OwnedBySystem, &mut out)?;
        self.render_events(layer.id, Ownership::OwnedBySystem, &mut out)?;

        Ok(out)
    }

    /// The `system` lines of a layer (systems also act as actors in permissions).
    fn render_systems(&self, layer_id: i64, out: &mut String) -> Result<(), String> {
        let systems = self.query(
            "SELECT name, groups_csv FROM systems WHERE layer_id = ? ORDER BY id",
            &[BindVal::Int(layer_id)],
            |r| (r.text(0), r.text(1)),
        )?;
        for (name, grps) in &systems {
            if grps.trim().is_empty() {
                out.push_str(&format!("system {}\n", name));
            } else {
                out.push_str(&format!("system {} in {}\n", name, grps));
            }
        }
        if !systems.is_empty() {
            out.push('\n');
        }
        Ok(())
    }

    /// The layer's actions and action refinements of the given ownership.
    fn render_actions(&self, layer_id: i64, ownership: Ownership, out: &mut String) -> Result<(), String> {
        let actions = self.query(
            &format!("SELECT id, system_name, name, is_refinement, idempotent, idempotency_key, distributed_lock, timeout_ms, params_decl, return_type, faults_csv, calls_csv, best_effort, http_method, http_path FROM actions WHERE layer_id = ? AND {} ORDER BY id", ownership.sql_condition()),
            &[BindVal::Int(layer_id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0, r.int(4) != 0, r.text(5), r.opt_text(6), r.opt_int(7), r.text(8), r.text(9), r.text(10), r.text(11), r.int(12) != 0, r.opt_text(13), r.opt_text(14)),
        )?;
        let mut branches_of = self.query_grouped(
            &format!("SELECT b.action_id, b.category, b.subcode, b.spawns_csv, b.body_txt FROM action_branches b JOIN actions a ON a.id = b.action_id WHERE a.layer_id = ? AND {} ORDER BY b.sort_order, b.id", ownership.sql_condition()),
            &[BindVal::Int(layer_id)],
            |r| (r.text(1), r.opt_text(2), r.text(3), r.text(4)),
        )?;
        for (aid, sys_name, name, is_ref, is_idem, idem_key, dlock, timeout_ms, params, ret_ty, faults_csv, calls_csv, best_effort, http_method, http_path) in actions {
            push_owner_line(&sys_name, &name, out);
            let idem_clause = if is_idem {
                if idem_key.trim().is_empty() {
                    " idempotent".to_string()
                } else {
                    format!(" idempotent by({})", idem_key.trim())
                }
            } else {
                String::new()
            };
            let ser_clause = serialized_clause(&name, dlock.as_deref());
            let best_effort_clause = if best_effort { " best_effort" } else { "" };
            let to_clause = match timeout_ms {
                Some(ms) => format!(" timeout {}ms", ms),
                None => String::new(),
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
            let http_clause = match (http_method, http_path) {
                (Some(m), Some(p)) => format!(" http {} {}", m, string_literal(&p)),
                _ => String::new(),
            };
            if is_ref {
                out.push_str(&format!("refine action {}{}{}{}{}{}{} {{\n", name, idem_clause, ser_clause, best_effort_clause, to_clause, faults_clause, calls_clause));
            } else {
                out.push_str(&format!("action {}({}){}{}{}{}{}{}{}{} {{\n", name, params, ret_clause, idem_clause, ser_clause, best_effort_clause, to_clause, http_clause, faults_clause, calls_clause));
            }
            for (cat, sub, sp, body_txt) in branches_of.remove(&aid).unwrap_or_default() {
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

        Ok(())
    }

    /// The layer's events of the given ownership.
    fn render_events(&self, layer_id: i64, ownership: Ownership, out: &mut String) -> Result<(), String> {
        let events = self.query(
            &format!("SELECT id, system_name, name, idempotent, idempotency_key, params_decl, calls_csv, distributed_lock FROM events WHERE layer_id = ? AND {} ORDER BY id", ownership.sql_condition()),
            &[BindVal::Int(layer_id)],
            |r| (r.int(0), r.text(1), r.text(2), r.int(3) != 0, r.text(4), r.text(5), r.text(6), r.opt_text(7)),
        )?;
        let mut handlers_of = self.query_grouped(
            &format!("SELECT h.event_id, h.state_name, h.calls_csv, h.spawns_csv, h.body_txt FROM event_handlers h JOIN events e ON e.id = h.event_id WHERE e.layer_id = ? AND {} ORDER BY h.sort_order, h.id", ownership.sql_condition()),
            &[BindVal::Int(layer_id)],
            |r| (r.text(1), r.text(2), r.text(3), r.text(4)),
        )?;
        for (eid, sys_name, name, is_idem, idem_key, params, calls_csv, dlock) in events {
            push_owner_line(&sys_name, &name, out);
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
            let ser_clause = serialized_clause(&name, dlock.as_deref());
            out.push_str(&format!("event {}({}){}{}{} {{\n", name, params, idem_clause, ser_clause, calls_clause));
            for (st, cl, sp, body_txt) in handlers_of.remove(&eid).unwrap_or_default() {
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

        Ok(())
    }

    /// The row ids of a layer's actions, `refine action`s, events and permissions, each list
    /// in the order `render_layer_bspec` writes them: the n-th action parsed from the layer's
    /// rendering is the n-th id (unowned ones first, see `render_layer_bspec`).
    pub fn rendered_declaration_ids(&self, layer_id: i64) -> Result<RenderedDeclarationIds, String> {
        let in_render_order = "ORDER BY TRIM(system_name) <> '', id";
        let actions = self.query(
            &format!("SELECT id, is_refinement FROM actions WHERE layer_id = ? {}", in_render_order),
            &[BindVal::Int(layer_id)],
            |r| (r.int(0), r.int(1) != 0),
        )?;
        let events = self.query(
            &format!("SELECT id FROM events WHERE layer_id = ? {}", in_render_order),
            &[BindVal::Int(layer_id)],
            |r| r.int(0),
        )?;
        let permissions = self.query("SELECT id FROM permissions WHERE layer_id = ? ORDER BY id", &[BindVal::Int(layer_id)], |r| r.int(0))?;
        Ok(RenderedDeclarationIds {
            actions: actions.iter().filter(|(_, is_refinement)| !is_refinement).map(|(id, _)| *id).collect(),
            refinements: actions.iter().filter(|(_, is_refinement)| *is_refinement).map(|(id, _)| *id).collect(),
            events,
            permissions,
        })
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

/// Which actions or events of a layer to render: see `render_layer_bspec`.
#[derive(Clone, Copy)]
enum Ownership {
    Unowned,
    OwnedBySystem,
}

impl Ownership {
    fn sql_condition(self) -> &'static str {
        match self {
            Ownership::Unowned => "TRIM(system_name) = ''",
            Ownership::OwnedBySystem => "TRIM(system_name) <> ''",
        }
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

/// The `system` line that gives an unqualified action or event its owner. A qualified one
/// (`S.H`) names its owner itself and gets none: the line would declare `S` in this layer
/// even when only an ancestor declares it.
fn push_owner_line(owner: &str, decl_name: &str, out: &mut String) {
    if !owner.trim().is_empty() && !decl_name.contains('.') {
        out.push_str(&format!("system {}\n", owner.trim()));
    }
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

pub struct Row {
    stmt: *mut Sqlite3Stmt,
}

impl Row {
    pub fn int(&self, col: c_int) -> i64 {
        unsafe { sqlite3_column_int64(self.stmt, col) }
    }

    /// `None` for SQL NULL, which `int` would read as 0.
    pub fn opt_int(&self, col: c_int) -> Option<i64> {
        if unsafe { sqlite3_column_type(self.stmt, col) } == SQLITE_NULL {
            None
        } else {
            Some(self.int(col))
        }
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

/// See `Db::rendered_declaration_ids`.
#[derive(Debug, Default)]
pub struct RenderedDeclarationIds {
    pub actions: Vec<i64>,
    pub refinements: Vec<i64>,
    pub events: Vec<i64>,
    pub permissions: Vec<i64>,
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
    let body: String = text.chars().map(|c| if c == '"' || c == '\n' || c == '\r' { '?' } else { c }).collect();
    format!("\"{}\"", body)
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
}
