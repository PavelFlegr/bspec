//! Regression tests for `bspec-rs migrate`: 3-stage PostgreSQL expand/migrate/contract plans,
//! identifier quoting, snake_case matching `codegen_zig`, topological FK ordering, unique index
//! upgrades, stateless <-> stateful transitions, safe column casts, `--layer`, and stdout errors.

use std::path::PathBuf;
use std::process::Command;

struct MigrateRun {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn run_migrate_with_args(case: &str, args: &[&str], old_src: &str, new_src: &str) -> MigrateRun {
    let dir = std::env::temp_dir().join(format!("bspec-migrate-{}-{}", std::process::id(), case));
    std::fs::create_dir_all(&dir).unwrap();
    let old_path: PathBuf = dir.join("old.bspec");
    let new_path: PathBuf = dir.join("new.bspec");
    std::fs::write(&old_path, old_src).unwrap();
    std::fs::write(&new_path, new_src).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("migrate")
        .args(args)
        .arg(&old_path)
        .arg(&new_path)
        .output()
        .expect("failed to run bspec-rs");
    let _ = std::fs::remove_dir_all(&dir);
    MigrateRun {
        exit_code: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn run_migrate(case: &str, old_src: &str, new_src: &str) -> MigrateRun {
    run_migrate_with_args(case, &[], old_src, new_src)
}

#[test]
fn snake_case_sql_quoting_version_default_idempotency_and_system_col_guards() {
    let old = "resource Seed { states { Ready } initial Ready }\n";
    let new = r#"
resource Seed { states { Ready } initial Ready }
resource FXOrder {
    states { Pending, Settled }
    initial Pending
    ID : int
    version : int
    order : int
    limit : key
    user : ref User
    unique index(limit)
}
resource User {
    email : key
}
action Place() idempotent {
    on DuplicateRequest
    on Ok
}
"#;
    let run = run_migrate("idents-and-topo", old, new);
    assert_eq!(run.exit_code, Some(0), "{}{}", run.stdout, run.stderr);
    let sql = &run.stdout;

    // Explicit non-transactional header because CREATE/DROP INDEX CONCURRENTLY is emitted.
    assert!(sql.contains("-- transactional: false"), "{sql}");
    // Acronym-aware snake_case + quoting (`FXOrder` -> `"fx_order"`, reserved words quoted).
    assert!(sql.contains("CREATE TABLE IF NOT EXISTS \"fx_order\""), "{sql}");
    assert!(sql.contains("\"order\" BIGINT NOT NULL DEFAULT 0,"), "{sql}");
    assert!(sql.contains("\"limit\" TEXT NOT NULL DEFAULT '',"), "{sql}");
    assert!(sql.contains("\"user\" TEXT NOT NULL CONSTRAINT \"fk_fx_order_user\" REFERENCES \"user\"(\"id\"),"), "{sql}");
    // Matches schema.sql's `version BIGINT NOT NULL DEFAULT 1`.
    assert!(sql.contains("\"version\" BIGINT NOT NULL DEFAULT 1"), "{sql}");
    // Guard against duplicate `"id"` and `"version"` columns when fields collide with system cols,
    // and ensure commas in CREATE TABLE are never swallowed by `--` comments!
    let fx_block = sql
        .split("CREATE TABLE IF NOT EXISTS \"fx_order\"")
        .nth(1)
        .unwrap()
        .split(");")
        .next()
        .unwrap();
    assert_eq!(fx_block.matches("\"id\" TEXT PRIMARY KEY,").count(), 1, "{fx_block}");
    assert!(!fx_block.contains("\"id\" BIGINT"), "user field ID must not duplicate PK: {fx_block}");
    assert_eq!(fx_block.matches("\"version\" BIGINT").count(), 1, "{fx_block}");
    for line in fx_block.lines().skip(1) {
        assert!(!line.trim_start().starts_with("--"), "comment inside CREATE TABLE could swallow commas: {fx_block}");
    }
    // Topological order: referenced table `"user"` is created before `"fx_order"`.
    let user_pos = sql.find("CREATE TABLE IF NOT EXISTS \"user\"").expect("user table");
    let fx_pos = sql.find("CREATE TABLE IF NOT EXISTS \"fx_order\"").expect("fx_order table");
    assert!(user_pos < fx_pos, "expected user before fx_order:\n{sql}");
    // Bare `idempotent` emits `idempotency_keys` table matching `codegen_zig/schema.rs` byte-for-byte.
    let expected_idem_ddl = "CREATE TABLE IF NOT EXISTS \"idempotency_keys\" (\n\
    \x20   \"scope_name\" TEXT NOT NULL,\n\
    \x20   \"idem_key\"   TEXT NOT NULL,\n\
    \x20   \"status\"     TEXT NOT NULL DEFAULT 'inflight',\n\
    \x20   \"outcome\"    TEXT NOT NULL DEFAULT '',\n\
    \x20   \"value_json\" TEXT,\n\
    \x20   \"created_at\" TIMESTAMPTZ NOT NULL DEFAULT NOW(),\n\
    \x20   PRIMARY KEY (\"scope_name\", \"idem_key\")\n\
    );";
    assert!(sql.contains(expected_idem_ddl), "{sql}");

    // Reverse migration drops `"fx_order"` BEFORE `"user"` in Stage 3 so FK dependencies don't block DROP TABLE.
    let rev = run_migrate("reverse-topo-drop", new, old);
    assert_eq!(rev.exit_code, Some(0), "{}{}", rev.stdout, rev.stderr);
    let drop_fx = rev.stdout.find("DROP TABLE IF EXISTS \"fx_order\"").expect("drop fx_order");
    let drop_user = rev.stdout.find("DROP TABLE IF EXISTS \"user\"").expect("drop user");
    assert!(drop_fx < drop_user, "expected fx_order dropped before user:\n{}", rev.stdout);
}

#[test]
fn unique_index_upgrade_keeps_new_unique_index_and_drops_old_non_unique() {
    let old = "resource U { states { A } initial A  email : key  index(email) }\n";
    let new = "resource U { states { A } initial A  email : key  unique index(email) }\n";
    let run = run_migrate("idx-upgrade", old, new);
    assert_eq!(run.exit_code, Some(0), "{}{}", run.stdout, run.stderr);
    let stages: Vec<&str> = run.stdout.split("-- STAGE ").collect();
    assert!(stages[1].contains("CREATE UNIQUE INDEX CONCURRENTLY IF NOT EXISTS \"uidx_u_email\""), "{}", run.stdout);
    assert!(stages[3].contains("DROP INDEX CONCURRENTLY IF EXISTS \"idx_u_email\""), "{}", run.stdout);
    assert!(!stages[3].contains("uidx_u_email"), "must not drop newly created unique index:\n{}", run.stdout);
}

#[test]
fn adding_ref_column_uses_three_stage_not_valid_fk_flow() {
    let old = "resource Owner { states { Live } initial Live }\n\
               resource Item { states { Open } initial Open }\n";
    let new = "resource Owner { states { Live } initial Live }\n\
               resource Item { states { Open } initial Open  owner : ref Owner }\n";
    let run = run_migrate("add-ref-col", old, new);
    assert_eq!(run.exit_code, Some(0), "{}{}", run.stdout, run.stderr);
    let stages: Vec<&str> = run.stdout.split("-- STAGE ").collect();
    // Stage 1 adds nullable/defaulted column without immediate FK failure on existing rows.
    assert!(stages[1].contains("ALTER TABLE \"item\" ADD COLUMN IF NOT EXISTS \"owner\" TEXT NOT NULL DEFAULT '';"), "{}", run.stdout);
    assert!(!stages[1].contains("REFERENCES"), "Stage 1 must not enforce FK before backfill:\n{}", stages[1]);
    // Stage 2 backfills existing rows before FK validation.
    assert!(stages[2].contains("Backfill new reference column \"item\".\"owner\""), "{}", stages[2]);
    // Stage 3 drops temporary default, adds NOT VALID FK, and validates it.
    assert!(stages[3].contains("ALTER TABLE \"item\" ALTER COLUMN \"owner\" DROP DEFAULT;"), "{}", stages[3]);
    assert!(stages[3].contains("ADD CONSTRAINT \"fk_item_owner\" FOREIGN KEY (\"owner\") REFERENCES \"owner\"(\"id\") NOT VALID;"), "{}", stages[3]);
    assert!(stages[3].contains("ALTER TABLE \"item\" VALIDATE CONSTRAINT \"fk_item_owner\";"), "{}", stages[3]);
}

#[test]
fn stateless_and_stateful_transitions_and_safe_column_casts() {
    let stateless = "resource Ticket { code : key  index(code) }\n";
    let stateful = "resource Ticket { states { Open, Closed } initial Open  code : int  index(code) }\n";

    let to_stateful = run_migrate("to-stateful", stateless, stateful);
    assert_eq!(to_stateful.exit_code, Some(0), "{}{}", to_stateful.stdout, to_stateful.stderr);
    let stages: Vec<&str> = to_stateful.stdout.split("-- STAGE ").collect();
    // Stateless -> stateful adds `state` with `initial Open` (not hardcoded 'Active') and check constraint.
    assert!(stages[1].contains("ADD COLUMN IF NOT EXISTS \"state\" TEXT NOT NULL DEFAULT 'Open'"), "{}", stages[1]);
    assert!(stages[1].contains("ADD CONSTRAINT \"ticket_state_check\" CHECK (\"state\" IN ('Open', 'Closed'))"), "{}", stages[1]);
    // Safe TEXT -> BIGINT cast via 1..19 digit guard + NUMERIC range check + NOT NULL/DEFAULT + index rebuild.
    assert!(stages[1].contains("ADD COLUMN IF NOT EXISTS \"code_v2\" BIGINT;"), "{}", stages[1]);
    assert!(stages[2].contains("CASE WHEN BTRIM(\"code\") ~ '^-?[0-9]{1,19}$' THEN CASE WHEN BTRIM(\"code\")::NUMERIC BETWEEN -9223372036854775808 AND 9223372036854775807 THEN BTRIM(\"code\")::BIGINT ELSE 0 END ELSE 0 END"), "{}", stages[2]);
    // Stage 3 re-runs shadow backfill BEFORE dropping old `"code"` column!
    let stage3_backfill = stages[3].find("UPDATE \"ticket\" SET \"code_v2\" = CASE WHEN BTRIM(\"code\")").expect("Stage 3 shadow backfill");
    let stage3_drop_old = stages[3].find("DROP COLUMN IF EXISTS \"code\";").expect("Stage 3 drop old col");
    assert!(stage3_backfill < stage3_drop_old, "Stage 3 must backfill shadow col before dropping old col:\n{}", stages[3]);
    assert!(stages[3].contains("RENAME COLUMN \"code_v2\" TO \"code\""), "{}", stages[3]);
    assert!(stages[3].contains("ALTER COLUMN \"code\" SET DEFAULT 0"), "{}", stages[3]);
    assert!(stages[3].contains("ALTER COLUMN \"code\" SET NOT NULL"), "{}", stages[3]);
    assert!(stages[3].contains("CREATE INDEX CONCURRENTLY IF NOT EXISTS \"idx_ticket_code\" ON \"ticket\" (\"code\")"), "{}", stages[3]);

    // Stateful -> stateless drops state check constraint and `state` column in Stage 3.
    let to_stateless = run_migrate("to-stateless", stateful, stateless);
    assert_eq!(to_stateless.exit_code, Some(0), "{}{}", to_stateless.stdout, to_stateless.stderr);
    let rev_stages: Vec<&str> = to_stateless.stdout.split("-- STAGE ").collect();
    assert!(rev_stages[3].contains("DROP CONSTRAINT IF EXISTS \"ticket_state_check\""), "{}", rev_stages[3]);
    assert!(rev_stages[3].contains("DROP COLUMN IF EXISTS \"state\""), "{}", rev_stages[3]);
}

#[test]
fn migrate_supports_layer_flag_and_fails_on_full_disk_stdout() {
    let old = "layer base\nresource R { states { A } initial A }\n\
               layer l1 refines base\n\
               layer l2 refines base\n";
    let new = "layer base\nresource R { states { A } initial A }\n\
               layer l1 refines base\nrefine resource R { n : int }\n\
               layer l2 refines base\n";
    // Multi-leaf without `--layer` requires choosing a leaf.
    let no_flag = run_migrate("multileaf-no-flag", old, new);
    assert_eq!(no_flag.exit_code, Some(2), "{}{}", no_flag.stdout, no_flag.stderr);
    // `--layer l1` succeeds and emits `n` migration.
    let with_flag = run_migrate_with_args("multileaf-l1", &["--layer", "l1"], old, new);
    assert_eq!(with_flag.exit_code, Some(0), "{}{}", with_flag.stdout, with_flag.stderr);
    assert!(with_flag.stdout.contains("ADD COLUMN IF NOT EXISTS \"n\" BIGINT"), "{}", with_flag.stdout);

    // Writing migration SQL to `/dev/full` MUST exit 2 instead of silently succeeding with exit 0!
    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
        let dir = std::env::temp_dir().join(format!("bspec-migrate-full-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p1 = dir.join("old.bspec");
        let p2 = dir.join("new.bspec");
        std::fs::write(&p1, "resource R { states { A } initial A }\n").unwrap();
        std::fs::write(&p2, "resource R { states { A, B } initial A }\n").unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["migrate", p1.to_str().unwrap(), p2.to_str().unwrap()])
            .stdout(full)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(out.status.code(), Some(2), "migrate > /dev/full must fail with exit 2");
    }
}

#[test]
fn migrate_63_byte_fnv1a_capping_cyclic_deferrable_fks_snake_case_identity_and_new_layer() {
    // 1. Overlong index and constraint names are deterministically capped to 63 bytes via FNV-1a.
    let old_empty = "resource Seed { states { A } initial A }\n";
    let new_long = r#"
resource Seed { states { A } initial A }
resource VeryLongEnterpriseFinancialSettlementLedgerRecordEntryTable {
    states { PendingApproval }
    initial PendingApproval
    counterparty_reference_identifier_alpha_one : key
    counterparty_reference_identifier_alpha_two : key
    parent_ref_column_with_very_long_descriptive_suffix : ref Seed
    index(counterparty_reference_identifier_alpha_one)
    index(counterparty_reference_identifier_alpha_two)
}
"#;
    let long_run = run_migrate("fnv1a-cap", old_empty, new_long);
    assert_eq!(long_run.exit_code, Some(0), "{}{}", long_run.stdout, long_run.stderr);
    for quoted in long_run.stdout.split('"').skip(1).step_by(2) {
        if quoted.starts_with("idx_") || quoted.starts_with("fk_") || quoted.ends_with("_check") || quoted.contains("_state_") {
            assert!(quoted.len() <= 63, "identifier exceeded 63 bytes ({}): {quoted}", quoted.len());
        }
    }
    // Distinct long index names do not collide after 63-byte FNV-1a capping.
    let idx_lines: Vec<&str> = long_run
        .stdout
        .lines()
        .filter(|l| l.starts_with("CREATE INDEX IF NOT EXISTS"))
        .collect();
    assert_eq!(idx_lines.len(), 2, "{}", long_run.stdout);
    assert_ne!(idx_lines[0], idx_lines[1], "capped index names collided!");

    // 2. Mutual FK cycle (`Chicken` <-> `Egg`) emits `DEFERRABLE INITIALLY DEFERRED`.
    let cyclic_new = r#"
resource Seed { states { A } initial A }
resource Chicken { egg : ref Egg }
resource Egg { chicken : ref Chicken }
"#;
    let cyc_run = run_migrate("cyclic-fk", old_empty, cyclic_new);
    assert_eq!(cyc_run.exit_code, Some(0), "{}{}", cyc_run.stdout, cyc_run.stderr);
    assert_eq!(
        cyc_run.stdout.matches("DEFERRABLE INITIALLY DEFERRED").count(),
        2,
        "{}",
        cyc_run.stdout
    );

    // 3. `user_id` -> `userId` shares SQL column `"user_id"` and must NOT drop `"user_id"` or its index!
    let old_snake = "resource Acct { user_id : key  index(user_id) }\n";
    let new_camel = "resource Acct { userId : key  index(userId) }\n";
    let rename_run = run_migrate("snake-camel", old_snake, new_camel);
    assert_eq!(rename_run.exit_code, Some(0), "{}{}", rename_run.stdout, rename_run.stderr);
    assert!(!rename_run.stdout.contains("DROP COLUMN"), "must not drop user_id:\n{}", rename_run.stdout);
    assert!(!rename_run.stdout.contains("DROP INDEX"), "must not drop idx_acct_user_id:\n{}", rename_run.stdout);

    // 4. `migrate --layer new_leaf` when `new_leaf` only exists in `new.bspec` resolves `old.bspec`
    //    at `new_leaf`'s nearest ancestor (`base`).
    let old_layered = "layer base\nresource R { states { A } initial A }\nlayer existing_leaf refines base\n";
    let new_layered = "layer base\nresource R { states { A } initial A }\nlayer existing_leaf refines base\n\
                       layer new_leaf refines base\nrefine resource R { extra : int }\n";
    let new_layer_run = run_migrate_with_args("new-layer", &["--layer", "new_leaf"], old_layered, new_layered);
    assert_eq!(new_layer_run.exit_code, Some(0), "{}{}", new_layer_run.stdout, new_layer_run.stderr);
    assert!(new_layer_run.stdout.contains("ADD COLUMN IF NOT EXISTS \"extra\" BIGINT"), "{}", new_layer_run.stdout);
}
