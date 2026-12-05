//! SQLite schema definition, indexes, and atomic transactional schema/data upgrades.

use super::{BindVal, Db};

/// The current schema as (table, column definitions), parents before children. Old DBs are
/// upgraded to it on open (see `Db::init_schema`), so a column is added or changed here only.
pub(super) const SCHEMA: &[(&str, &str)] = &[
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
         mapped_to   TEXT NOT NULL DEFAULT '', \
         is_state    INTEGER NOT NULL DEFAULT 1, \
         map_order   INTEGER",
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
        "policies",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         res_name    TEXT NOT NULL, \
         field_name  TEXT NOT NULL, \
         cond_txt    TEXT NOT NULL",
    ),
    (
        "functions",
        "id          INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         system_name TEXT NOT NULL DEFAULT '', \
         name        TEXT NOT NULL, \
         params_decl TEXT NOT NULL DEFAULT '', \
         body_txt    TEXT NOT NULL DEFAULT ''",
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
        "id               INTEGER PRIMARY KEY AUTOINCREMENT, \
         layer_id         INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE, \
         system_name      TEXT NOT NULL DEFAULT '', \
         name             TEXT NOT NULL, \
         idempotent       INTEGER NOT NULL DEFAULT 0, \
         idempotency_key  TEXT NOT NULL DEFAULT '', \
         distributed_lock TEXT, \
         params_decl      TEXT NOT NULL, \
         calls_csv        TEXT NOT NULL DEFAULT ''",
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
    ("policies_by_layer", "policies", "layer_id"),
    ("functions_by_layer", "functions", "layer_id"),
    ("actions_by_layer", "actions", "layer_id"),
    ("action_branches_by_action", "action_branches", "action_id"),
    ("events_by_layer", "events", "layer_id"),
    ("event_handlers_by_event", "event_handlers", "event_id"),
    ("delegations_by_layer", "delegations", "from_layer_id"),
];

/// `meta` key whose value is `pending` from the creation of a DB until the studio first
/// starts on it (see `Db::seed_if_new`).
pub(super) const SEED_EXAMPLE_KEY: &str = "seed_example";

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
pub(super) const DATA_VERSION: i64 = 4;

/// Sets the stored owner of qualified actions and events to their qualifier (version 4).
/// Refinements keep '' (they are rendered as `refine action`, never owned).
const QUALIFIED_OWNERS_FROM_QUALIFIER: &str =
    "UPDATE actions SET system_name = substr(name, 1, instr(name, '.') - 1)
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

pub(super) fn create_table_sql(table: &str, columns: &str) -> String {
    format!("CREATE TABLE IF NOT EXISTS {} (\n    {}\n);", table, columns)
}

/// One row of `pragma_table_info`.
pub(super) struct ColumnInfo {
    pub(super) name: String,
    pub(super) decl_type: String,
    pub(super) not_null: bool,
    /// The default as SQL text, e.g. `''` or `0`.
    pub(super) default_sql: Option<String>,
    pub(super) primary_key: bool,
}

impl Db {
    /// A connection to an empty in-memory DB holding just the current schema: the reference
    /// that `upgrade_table` compares an existing DB against.
    fn open_schema_reference() -> Result<Self, String> {
        let db = Self::connect(":memory:")?;
        for (table, columns) in SCHEMA {
            db.exec(&create_table_sql(table, columns))?;
        }
        Ok(db)
    }

    /// Creates missing tables and upgrades tables of DBs written by older versions inside a
    /// single `BEGIN IMMEDIATE ... COMMIT` transaction, rolling back on any failure so an
    /// interrupted upgrade or `SQLITE_BUSY` can never leave a partially migrated schema with
    /// an outdated `PRAGMA user_version`.
    ///
    /// `PRAGMA foreign_keys` is disabled before beginning the transaction because SQLite makes
    /// `PRAGMA foreign_keys` a no-op inside an active transaction, and `rebuild_table` drops
    /// and replaces parent tables whose rows must not cascade-delete child tables. It is
    /// unconditionally restored to `ON` once the transaction has committed or rolled back
    /// (or if `begin_write` itself failed), so callers never inherit a connection with
    /// foreign-key enforcement silently turned off.
    pub(super) fn init_schema(&self) -> Result<(), String> {
        let reference = Self::open_schema_reference()?;
        self.exec("PRAGMA foreign_keys = OFF;")?;
        let outcome = self.begin_write().and_then(|()| {
            let result = (|| {
                let is_new_db = !self.table_exists("layers")?;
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
                    self.execute(
                        "INSERT INTO meta (key, value) VALUES (?, 'pending')",
                        &[BindVal::Text(SEED_EXAMPLE_KEY)],
                    )?;
                }
                let data_version = if is_new_db {
                    DATA_VERSION
                } else {
                    self.query("PRAGMA user_version", &[], |r| r.int(0))?[0]
                };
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
            })()
            .and_then(|()| self.commit());
            if result.is_err() {
                self.rollback();
            }
            result
        });
        let restore = self.exec("PRAGMA foreign_keys = ON;");
        outcome.and(restore)
    }

    pub(super) fn table_exists(&self, table: &str) -> Result<bool, String> {
        let count = self.query(
            "SELECT COUNT(*) FROM sqlite_master WHERE type = 'table' AND name = ?",
            &[BindVal::Text(table)],
            |r| r.int(0),
        )?[0];
        Ok(count > 0)
    }

    pub(super) fn table_columns(&self, table: &str) -> Result<Vec<ColumnInfo>, String> {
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
        let relaxed = expected
            .iter()
            .any(|c| !c.not_null && find(&c.name).is_some_and(|old| old.not_null && !old.primary_key));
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
    /// documented procedure for schema changes ALTER TABLE cannot make). Called inside
    /// `init_schema`'s write transaction with `PRAGMA foreign_keys = OFF`, so dropping the
    /// old table does not cascade into its child tables.
    ///
    /// The AUTOINCREMENT counter (`sqlite_sequence`) is carried over too: the copy would
    /// otherwise restart it at the largest id still present, and ids of deleted rows would be
    /// handed out again (a client holding an old id could then edit an unrelated row).
    fn rebuild_table(&self, table: &str, columns: &str, expected: &[ColumnInfo]) -> Result<(), String> {
        let column_list = expected.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ");
        let staging = format!("{}__upgrade", table);
        self.in_transaction(|| {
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
        })
    }

    /// The last id AUTOINCREMENT handed out for `table`, if it ever handed one out.
    pub(super) fn autoincrement_sequence(&self, table: &str) -> Result<Option<i64>, String> {
        if !self.table_exists("sqlite_sequence")? {
            return Ok(None);
        }
        Ok(self
            .query(
                "SELECT seq FROM sqlite_sequence WHERE name = ?",
                &[BindVal::Text(table)],
                |r| r.int(0),
            )?
            .into_iter()
            .next())
    }
}
