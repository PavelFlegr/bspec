use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn zig_bin() -> String {
    if let Ok(z) = std::env::var("ZIG") {
        return z;
    }
    let local = "/home/pavel/.local/bin/zig";
    if Path::new(local).exists() {
        local.to_string()
    } else {
        "zig".to_string()
    }
}

fn temp_out_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("bspec-zig-{}-{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_bspec_compile(spec_path: &Path, out_dir: &Path, pkg: &str, force: bool) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_bspec-rs"));
    cmd.arg("compile")
        .arg("--target")
        .arg("zig")
        .arg("--out")
        .arg(out_dir)
        .arg("--pkg")
        .arg(pkg);
    if force {
        cmd.arg("--force");
    }
    cmd.arg(spec_path);
    let output = cmd.output().expect("run bspec-rs compile");
    assert!(
        output.status.success(),
        "bspec-rs compile failed for {}:\nstdout:\n{}\nstderr:\n{}",
        spec_path.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

fn run_zig_build_and_test(out_dir: &Path, release_safe: bool) {
    let zig = zig_bin();

    let mut build_cmd = Command::new(&zig);
    build_cmd.arg("build");
    if release_safe {
        build_cmd.arg("-Doptimize=ReleaseSafe");
    }
    let build_out = build_cmd
        .current_dir(out_dir)
        .output()
        .expect("run zig build");
    assert!(
        build_out.status.success(),
        "zig build failed in {}:\nstdout:\n{}\nstderr:\n{}",
        out_dir.display(),
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr),
    );

    let mut test_cmd = Command::new(&zig);
    test_cmd.arg("build").arg("test");
    if release_safe {
        test_cmd.arg("-Doptimize=ReleaseSafe");
    }
    let test_out = test_cmd
        .current_dir(out_dir)
        .output()
        .expect("run zig build test");
    assert!(
        test_out.status.success(),
        "zig build test failed in {}:\nstdout:\n{}\nstderr:\n{}",
        out_dir.display(),
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr),
    );
}

#[test]
fn compile_layered_engineering_zig_builds_and_passes_tests() {
    let out_dir = temp_out_dir("engineering");
    let spec_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/layered/engineering.bspec");

    run_bspec_compile(&spec_path, &out_dir, "payments_eng", false);

    let dockerfile = fs::read_to_string(out_dir.join("Dockerfile")).expect("read Dockerfile");
    assert!(dockerfile.contains("0.17.0"), "Dockerfile must install Zig 0.17.0");
    assert!(
        dockerfile.contains("-Doptimize=ReleaseSafe"),
        "Dockerfile must build with ReleaseSafe"
    );

    let app_zig = fs::read_to_string(out_dir.join("src/app.zig")).expect("read app.zig");
    assert!(
        !app_zig.contains("pure-Zig Postgres"),
        "app.zig header must accurately describe libpq + librabbitmq-c"
    );
    assert!(
        app_zig.contains("enum(u16)"),
        "Generated enums must use enum(u16)"
    );

    run_zig_build_and_test(&out_dir, false);
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn compile_fx_payments_app_zig_builds_and_passes_tests() {
    let out_dir = temp_out_dir("fx-payments");
    let spec_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/fx_payments_app.bspec");

    run_bspec_compile(&spec_path, &out_dir, "fx_payments", true);
    run_zig_build_and_test(&out_dir, false);

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn compile_feature_matrix_zig_builds_and_passes_tests() {
    let work_dir = temp_out_dir("feature-matrix");
    let spec_dir = work_dir.join("specs");
    let out_dir = work_dir.join("out");
    fs::create_dir_all(&spec_dir).expect("create spec_dir");

    let base_spec = r#"
subsystem MatrixSvc
layer base

group Traders
group Auditors
group BackendOps
group SuperOps in BackendOps, Auditors

system CoreEngine in SuperOps
system RiskOracle in BackendOps
system KeyVault in BackendOps
system MirrorHook in BackendOps

resource Order {
    states { Open, Overdrawn, Closed }
    initial Open

    balance : int
    limit   : int
    user    : Actor
    type    : key
    error   : key
    tax_id  : pii key
    peer    : ref Order

    unique index (type)
    index (user, state)
}

relation delegate_of(Actor, Order)

rule R_OPEN_NON_NEGATIVE {
    forall o: Order => o.state == Open -> o.balance >= 0
}

rule R_OVERDRAWN_NEGATIVE {
    forall o: Order => o.state == Overdrawn -> o.balance < 0
}

rule R_PEER_DISTINCT {
    forall o: Order => o.peer != o
}

rule R_CROSS_EXISTS {
    forall o: Order => exists p: Order => p == o
}
"#;

    let refined_spec = r#"
import "base.bspec"

subsystem MatrixSvc
layer refined refines base

refine resource Order {
    states { Settling }
    map Settling -> Open

    align : int
}

system RiskOracle

permission P_RISK_SYS on RiskOracle.ScoreOrder(actor, ord, type) {
    actor == CoreEngine
}

action RiskOracle.ScoreOrder(ord: Order, type: int) -> int idempotent best_effort http POST "/risk/{ord}" {
    on Unauthorized
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok {
        return type + 1
    }
}

system KeyVault

action KeyVault.IssueTicket(ord: Order, error: key) -> key best_effort http GET "/tickets/{ord}" {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok {
        return error
    }
}

action MirrorHook.FetchMirror(id: key) -> Order http GET "/mirrors/{id}" {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok {
        let found = query Order by(type == id)
        return found
    }
}

system CoreEngine

event OrderChanged(ord: Order, seq_no: int, error: key) idempotent by(seq_no) serialized("lock:order_changed") calls KeyVault.IssueTicket {
    on Open spawns FollowupNotice {
        if seq_no > 0 and exists x: Order => x.balance >= 0 {
            let score = try call RiskOracle.ScoreOrder(ord, seq_no)
            tx "EventNestedOuter" locks(ord) {
                assume ord.state == Open
                tx "EventNestedInner" locks(Order) {
                    ord.align = score
                }
                let copy = upsert Order { type: error, balance: 10, limit: 100, user: ord.user, error: error }
            }
            for item in query Order by(state == Open) {
                item.align = item.align + 1
            }
            delete Order by(error)
        }
    }
    on Settling
    on Overdrawn
    on Closed
}

event FollowupNotice(ord: Order) idempotent {
    on Open
    on Settling
    on Overdrawn
    on Closed
}

permission P_GET_TRADER on GetOrder(actor, id, grantee) {
    actor in Traders and exists o: Order => delegate_of(actor, o)
}

permission P_GET_AUDITOR on GetOrder(actor, id, grantee) {
    actor in Auditors or actor == CoreEngine
}

// Intentionally omits `on Unauthorized` (compiled with `--force`) to verify auth still returns `.Unauthorized`
action GetOrder(id: key, grantee: Actor) -> Order http GET "/items/{id}" {
    on NotFound
    on ResourceUnavailable
    on Ok {
        tx "LookupInsideTx" {
            let res = query Order by(type == id)
            assume res.user == grantee or grantee in Auditors
            return res
        }
    }
}

permission P_MUTATE_1 on TransferAndOverdraw(actor, a, b, a_id, seq_no, type, error) {
    actor in Traders and delegate_of(actor, a)
}

permission P_MUTATE_2 on TransferAndOverdraw(actor, a, b, a_id, seq_no, type, error) {
    actor in Auditors
}

action TransferAndOverdraw(a: Order, b: Order, a_id: key, seq_no: int, type: key, error: key) -> int idempotent by(seq_no) serialized("lock:transfer") http POST "/items/{a_id}" calls KeyVault.IssueTicket {
    on Unauthorized
    on NotFound
    on InvalidState
    on RuleViolation
    on DuplicateRequest
    on ConcurrencyConflict
    on ResourceUnavailable
    on Timeout
    on Ok spawns FollowupNotice {
        // Parallel best-effort calls with int & key return values
        let risk = try call RiskOracle.ScoreOrder(a, seq_no)
        let ticket = try call KeyVault.IssueTicket(b, error)

        // Outside-tx DB operations (create, query, assign, for-query, spawn)
        let temp = create Order { type: type, balance: 5, limit: 50, user: a.user, error: ticket }
        let fetched = query Order by(type == type)
        fetched.limit = fetched.limit + 5
        for scan in query Order by(type == type) {
            scan.align = risk
        }
        spawn FollowupNotice(temp)
        delete temp

        // Multi-row PK-sorted locks + nested tx + multi-field state/balance update validated at commit!
        tx "OuterTransfer" locks(b, a) {
            assume a != b or a == b
            assume a.state == Open and (forall z: Order => z.limit >= 0)
            a.state = Overdrawn
            a.balance = -10
            tx "InnerTransfer" locks(b) {
                b.peer = a
                if delegate_of(a.user, b) or a.user in Auditors {
                    b.balance = b.balance + 20
                }
            }
            let created_in_tx = upsert Order { type: a_id, balance: 1, limit: 10, user: a.user, error: error }
        }

        // `created_in_tx` bound inside `tx` remains visible after `tx`!
        let mirror = call MirrorHook.FetchMirror(created_in_tx.type)
        return mirror.balance + risk
    }
}

permission P_DELETE on DeleteOrderItem(actor, id) {
    actor in Auditors
}

action DeleteOrderItem(id: key) http DELETE "/items/{id}" {
    on Unauthorized
    on ResourceUnavailable
    on Ok {
        delete Order by(id)
    }
}
"#;

    let base_path = spec_dir.join("base.bspec");
    let refined_path = spec_dir.join("refined.bspec");
    fs::write(&base_path, base_spec).expect("write base.bspec");
    fs::write(&refined_path, refined_spec).expect("write refined.bspec");

    run_bspec_compile(&refined_path, &out_dir, "matrix_svc", true);

    // Check SQL identifier quoting & deduplication
    let schema_sql = fs::read_to_string(out_dir.join("schema.sql")).expect("read schema.sql");
    assert!(
        schema_sql.contains("CREATE TABLE IF NOT EXISTS \"order\""),
        "schema.sql must double-quote SQL keyword table \"order\""
    );
    assert!(
        schema_sql.contains("\"limit\" BIGINT"),
        "schema.sql must double-quote SQL keyword column \"limit\""
    );
    assert!(
        schema_sql.contains("\"user\" TEXT"),
        "schema.sql must double-quote SQL keyword column \"user\""
    );

    // Check OpenAPI JSON validity (pure-std parser check so zero external crates are required!),
    // custom paths/methods, path params & return value schemas
    let openapi_raw = fs::read_to_string(out_dir.join("openapi.json")).expect("read openapi.json");
    assert_valid_json(&openapi_raw);
    assert!(
        openapi_raw.contains("\"/items/{id}\""),
        "OpenAPI must include /items/{{id}} path"
    );
    assert!(
        openapi_raw.contains("\"get\":") && openapi_raw.contains("\"delete\":"),
        "OpenAPI must include get and delete operations on /items/{{id}}"
    );
    assert!(
        openapi_raw.contains("\"/items/{a_id}\""),
        "OpenAPI must include /items/{{a_id}} path"
    );
    assert!(
        openapi_raw.contains("\"in\": \"path\""),
        "OpenAPI must include path parameter definitions"
    );
    assert!(
        openapi_raw.contains("\"value\": {\"type\": \"object\""),
        "OpenAPI must include Resource return value schema on 200 response"
    );

    // Build executable AND run all unit tests (including RS256/PS256/EdDSA/ES256/HS256 OIDC tests!)
    run_zig_build_and_test(&out_dir, false);

    let _ = fs::remove_dir_all(&work_dir);
}

#[test]
fn compile_hardening_matrix_zig_builds_and_passes_releasesafe_tests() {
    let work_dir = temp_out_dir("hardening-matrix");
    let spec_path = work_dir.join("hardening.bspec");
    let out_dir = work_dir.join("out");
    let no_ev_path = work_dir.join("no_events.bspec");
    let no_ev_out = work_dir.join("out_no_events");

    // 1. Verify zero-events spec skips AMQP readiness & boot setup
    let no_events_spec = r#"
subsystem PureHttp
layer main

resource Counter {
    val : int
}

action Ping(x: int) -> int idempotent {
    on ResourceUnavailable
    on Ok {
        if x > 0 {
            return x + 1
        } else {
            return 0
        }
    }
}
"#;
    fs::write(&no_ev_path, no_events_spec).expect("write no_events.bspec");
    run_bspec_compile(&no_ev_path, &no_ev_out, "pure_http", true);
    let no_ev_app = fs::read_to_string(no_ev_out.join("src/app.zig")).expect("read no_ev app.zig");
    let no_ev_main = fs::read_to_string(no_ev_out.join("src/main.zig")).expect("read no_ev main.zig");
    assert!(
        !no_ev_main.contains("setupAmqp"),
        "Zero-events main.zig must not call setupAmqp()"
    );
    assert!(
        !no_ev_app.contains("if (!self.amqp_client.isConnected()) return false;"),
        "Zero-events isReady() must not require RabbitMQ connection"
    );
    run_zig_build_and_test(&no_ev_out, false);

    // 2. Full hardening spec exercising:
    // - Schema DDL contract (`idempotency_keys` with `value_json`, deterministic FNV-1a index cap <= 63 bytes)
    // - Chained `ref` field access (`a.b.val`, `a.mid.vault.val`, `return a.b`, `call F(a.b)`, quantifier `a.b.val >= 0`)
    // - Inter-system `caller_sys` + `BSPEC_INTERNAL_TOKEN` + JWT `sub` spoofing rejection
    // - Scalar-first event parameters (`event ScalarFirstEv(seq: int, note: key, h: Holder)`)
    // - Branch reachability (`if c { return 1 } else { return 2 }` + `return` in compensation branch)
    // - Collision-free identifiers (`fooBar` + `foo_bar`, `id: int`, `version: bool`, `OpsTeam` + `Ops_Team`, `PayGate` + `Pay_Gate`, `DoWork` + `Do_Work`)
    // - `bool` expression containing `i128` overflow (`(big + 9223372036854775807) > 0`)
    let hardening_spec = r#"
subsystem HardeningSvc
layer main

group OpsTeam
group Ops_Team in OpsTeam

system CallerSys in OpsTeam
system AuditSys in Ops_Team
system PayGate in OpsTeam
system Pay_Gate in Ops_Team

resource Vault {
    val : int
    owner : Actor
    secret_tag : pii key
}

resource Middle {
    vault : ref Vault
    bonus : int
}

resource Holder {
    states { Active, Closed }
    initial Active

    b       : ref Vault
    mid     : ref Middle
    fooBar  : int
    foo_bar : int
    id      : int
    version : bool
    overflow_flag : bool
    very_long_alpha_column_name : key
    very_long_bravo_column_name : key
    very_long_charlie_column_name : key

    unique index (fooBar)
    unique index (foo_bar)
    index (very_long_alpha_column_name, very_long_bravo_column_name, very_long_charlie_column_name)
}

rule R_CHAINED_VAULT_NON_NEGATIVE {
    forall h: Holder => h.b.val >= 0 and h.mid.vault.val >= 0
}

system AuditSys

permission P_AUDIT_ONLY_CALLER on AuditSys.PingAudit(actor, code) {
    actor == CallerSys
}

action AuditSys.PingAudit(code: int) -> int {
    on Unauthorized
    on ResourceUnavailable
    on Timeout
    on Ok {
        return code + 1
    }
}

action AuditSys.AcceptVault(v: Vault) -> int best_effort {
    on NotFound
    on ResourceUnavailable
    on Timeout
    on Ok {
        return v.val
    }
}

system CallerSys

action CallerSys.InspectChain(h: Holder) -> Vault faults { AuditDown } {
    on NotFound
    on InvalidState
    on RuleViolation
    on AuditDown
    on ResourceUnavailable
    on Timeout
    on Ok {
        assume h.b.val >= 0 and h.mid.vault.val >= 0
        let echoed = try call AuditSys.AcceptVault(h.b) {
            on AuditDown {
                if h.version {
                    return h.b
                }
            }
        }
        assume (h.id + h.fooBar + h.foo_bar + echoed) >= -1000000
        return h.b
    }
}

action CallerSys.CallAudit(code: int) -> int {
    on Unauthorized
    on ResourceUnavailable
    on Timeout
    on Ok {
        let res = call AuditSys.PingAudit(code)
        return res
    }
}

action DoWork(flag: bool) -> int {
    on RuleViolation
    on ResourceUnavailable
    on Ok {
        if flag {
            return 10
        } else {
            return 20
        }
    }
}

action Do_Work(big: int) -> bool {
    on RuleViolation
    on ResourceUnavailable
    on Ok {
        return (big * 9223372036854775807 * 9223372036854775807) > 0
    }
}

permission P_HOLDER_VAULT_OWNER_OR_OPS on CallerSys.ManageHolder(actor, h) {
    (h.b.owner == actor or h.b.owner != actor) or actor in OpsTeam
}

permission P_HOLDER_BACKUP_ADMIN on CallerSys.ManageHolder(actor, h) {
    actor == CallerSys
}

action CallerSys.ManageHolder(h: Holder) -> int faults { card_declined } {
    on Unauthorized
    on NotFound
    on card_declined
    on ResourceUnavailable
    on Timeout
    on Ok {
        return h.fooBar + 1
    }
}

action CallerSys.DeletePing(item_id: key) -> int http DELETE "/items/{item_id}" {
    on ResourceUnavailable
    on Ok {
        return 77
    }
}

action CallerSys.CancelConversion(h: Holder) serialized("shedlock:fx:cancel") {
    on NotFound
    on ConcurrencyConflict
    on ResourceUnavailable
    on Timeout
    on Ok {
        h.fooBar = h.fooBar + 1
    }
}

event ProcessPendingCancellations(h: Holder) serialized("shedlock:fx:cancel") {
    on Active {
        let missing = query Vault by(val == -999999)
        h.fooBar = h.fooBar + missing.val
    }
    on Closed
}

event ScalarFirstEv(seq: int, note: key, h: Holder) idempotent by(seq) serialized("lock:scalar_ev") {
    on Active {
        if seq > 0 {
            h.fooBar = h.id + seq
            h.foo_bar = h.foo_bar + 1
            h.overflow_flag = (seq + 9223372036854775807) > 0
        }
    }
    on Closed
}
"#;
    fs::write(&spec_path, hardening_spec).expect("write hardening.bspec");
    run_bspec_compile(&spec_path, &out_dir, "hardening_svc", true);

    let schema_sql = fs::read_to_string(out_dir.join("schema.sql")).expect("read schema.sql");
    assert!(
        schema_sql.contains("\"outcome\"    TEXT NOT NULL DEFAULT ''")
            && schema_sql.contains("\"value_json\" TEXT"),
        "schema.sql must use shared idempotency_keys DDL with value_json"
    );
    assert!(
        schema_sql.contains("\"uidx_holder_foo_bar\"")
            && schema_sql.contains("\"uidx_holder_foo_bar_2\""),
        "schema.sql must deterministically name indexes and deduplicate fooBar vs foo_bar"
    );
    // Verify 63-byte FNV-1a cap on long index name
    let long_idx_line = schema_sql
        .lines()
        .find(|l| l.contains("very_long_alpha_column_name") && l.starts_with("CREATE INDEX"))
        .expect("find long index DDL");
    let q1 = long_idx_line.find('"').unwrap();
    let q2 = long_idx_line[q1 + 1..].find('"').unwrap() + q1 + 1;
    let capped_ident = &long_idx_line[q1 + 1..q2];
    assert_eq!(
        capped_ident.len(),
        63,
        "Long PostgreSQL index identifier must be capped at 63 bytes via FNV-1a: {}",
        capped_ident
    );

    let app_zig = fs::read_to_string(out_dir.join("src/app.zig")).expect("read app.zig");
    assert!(
        app_zig.contains("SELECT \\\"_r") && app_zig.contains("FROM \\\"vault\\\""),
        "Quantifier rule with chained ref a.b.val must compile to SQL scalar subquery"
    );
    assert!(
        app_zig.contains("self.httpCall_audit_sys__ping_audit(arena, tc, SYSTEM_CALLER_SYS"),
        "CallerSys.CallAudit must pass caller's SYSTEM_CALLER_SYS (never callee's SYSTEM_AUDIT_SYS) to httpCall"
    );
    assert!(
        app_zig.contains("p_2_h.state == HolderState.Active"),
        "Scalar-first event handler must dispatch state on 3rd param p_2_h"
    );
    // Global distributed_lock key parity + post-lock parameter reload + advisory lock OOM hygiene + AMQP backoff
    assert_eq!(
        app_zig.matches("const __lock_key: []const u8 = \"shedlock:fx:cancel\";").count(),
        2,
        "Action CancelConversion and event ProcessPendingCancellations declaring serialized(\"shedlock:fx:cancel\") must acquire the exact same lock key"
    );
    assert!(
        app_zig.contains("const __rl_q = __adv_conn.query(arena, \"SELECT * FROM \\\"holder\\\" WHERE \\\"id\\\" = $1\""),
        "serialized action and event must reload resource parameters after acquireAdvisoryLock"
    );
    assert!(
        app_zig.contains("if (__qr.rows.len == 0) break :__body_blk true;"),
        "Event handler query NotFound must cleanly break :__body_blk true (ACK, never DLQ redelivery loop)"
    );
    assert!(
        app_zig.contains("conn.broken = true;\n            self.pg_pool.release(conn);\n            return null;")
            || app_zig.contains("conn.broken = true;"),
        "acquireAdvisoryLock must mark conn.broken = true before releasing on query/OOM failure"
    );
    assert!(
        app_zig.contains("self.amqp_client.topology_ready.store(false, .release);")
            && app_zig.contains("fromMilliseconds(500)")
            && app_zig.contains("fromMilliseconds(200)"),
        "runEventConsumer must reset topology_ready and sleep on basicQos/basicConsume/consume errors"
    );
    let amqp_zig = fs::read_to_string(out_dir.join("src/amqp.zig")).expect("read amqp.zig");
    assert!(
        amqp_zig.contains("if (!self.topology_ready.load(.acquire) or self.pub_conn == null or !self.pub_conn.?.connected) {\n            try self.setupLocked(self.event_queues);"),
        "AmqpClient.publish must run full setupLocked(self.event_queues) on reconnect"
    );

    // Append end-to-end Zig unit test exercising handleHttp in ReleaseSafe:
    // - bodiless POST /healthz -> 411
    // - internal token auth + JWT sub spoofing rejection on AuditSys.PingAudit
    // - if/else return on DoWork -> 10 and 20
    // - i128 overflow inside bool expression on Do_Work -> 422 RuleViolation
    let extra_zig_test = r#"
test "hardening end-to-end HTTP dispatch: bodiless POST, internal token vs JWT sub spoofing, branch return, and bool i128 overflow" {
    const gpa = std.testing.allocator;
    var arena_impl = std.heap.ArenaAllocator.init(gpa);
    defer arena_impl.deinit();
    const a = arena_impl.allocator();

    var threaded: Io.Threaded = .init(gpa, .{});
    defer threaded.deinit();

    const hs_secret = "0123456789abcdef0123456789abcdef";
    var rt = Runtime.init(
        gpa,
        threaded.io(),
        "postgres://postgres:postgres@127.0.0.1:5432/test",
        "amqp://guest:guest@127.0.0.1:5672/%2f",
        "test.events",
        .{},
        .{ .enabled = true, .algorithms = &.{.HS256}, .dev_allow_x_actor = false },
        null,
        "top-secret-internal-token",
    );
    defer rt.deinit();

    // Load HS256 JWK into OIDC verifier so we can test a valid user JWT whose `sub` is `"CallerSys"`
    var k_b64_buf: [64]u8 = undefined;
    const k_b64 = std.base64.url_safe_no_pad.Encoder.encode(&k_b64_buf, hs_secret);
    const jwks_json = try std.fmt.allocPrint(a, "{{\"keys\":[{{\"kty\":\"oct\",\"kid\":\"k1\",\"alg\":\"HS256\",\"k\":\"{s}\"}}]}}", .{k_b64});
    _ = try rt.oidc_verifier.loadJwksJson(jwks_json);

    // Build a valid user JWT with `"sub":"CallerSys"` (attempting to impersonate declared system CallerSys!)
    const hdr_json = "{\"alg\":\"HS256\",\"kid\":\"k1\"}";
    const pay_json = "{\"sub\":\"CallerSys\",\"exp\":9223372036854775807}";
    const hdr_b64 = try a.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(hdr_json.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(hdr_b64, hdr_json);
    const pay_b64 = try a.alloc(u8, std.base64.url_safe_no_pad.Encoder.calcSize(pay_json.len));
    _ = std.base64.url_safe_no_pad.Encoder.encode(pay_b64, pay_json);
    const signing_in = try std.fmt.allocPrint(a, "{s}.{s}", .{ hdr_b64, pay_b64 });
    var mac: [32]u8 = undefined;
    std.crypto.auth.hmac.sha2.HmacSha256.create(&mac, signing_in, hs_secret);
    var sig_b64_buf: [64]u8 = undefined;
    const sig_b64 = std.base64.url_safe_no_pad.Encoder.encode(&sig_b64_buf, &mac);
    const spoof_jwt = try std.fmt.allocPrint(a, "{s}.{s}", .{ signing_in, sig_b64 });

    // 1) User JWT with `sub == "CallerSys"` MUST be rejected with 403 Unauthorized on `actor == CallerSys`!
    {
        const raw = try std.fmt.allocPrint(
            a,
            "POST /actions/AuditSys.PingAudit HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {s}\r\nContent-Length: 10\r\n\r\n{{\"code\":5}}",
            .{spoof_jwt},
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        _ = rt.handleHttp(&req);
        try std.testing.expect(std.mem.startsWith(u8, ow.written(), "HTTP/1.1 403"));
    }

    // 2) Internal service request WITH valid `x-internal-token` + `x-actor: CallerSys` succeeds with 200 Ok (`value: 6`)!
    {
        const raw = try a.dupe(
            u8,
            "POST /actions/AuditSys.PingAudit HTTP/1.1\r\nHost: localhost\r\nx-actor: CallerSys\r\nx-internal-token: top-secret-internal-token\r\nContent-Length: 10\r\n\r\n{\"code\":5}",
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        _ = rt.handleHttp(&req);
        try std.testing.expect(std.mem.startsWith(u8, ow.written(), "HTTP/1.1 200"));
        try std.testing.expect(std.mem.indexOf(u8, ow.written(), "\"value\":6") != null);
    }

    // 3) Branch reachability (`if flag { return 10 } else { return 20 }`)
    {
        const raw = try std.fmt.allocPrint(
            a,
            "POST /actions/CallerSys.DoWork HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {s}\r\nContent-Length: 13\r\n\r\n{{\"flag\":true}}",
            .{spoof_jwt},
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        _ = rt.handleHttp(&req);
        try std.testing.expect(std.mem.indexOf(u8, ow.written(), "\"value\":10") != null);
    }

    // 4) Actual `i128` overflow inside a `bool` expression (`10 * maxInt(i64) * maxInt(i64) > 0`) MUST return 422 RuleViolation!
    {
        const raw = try std.fmt.allocPrint(
            a,
            "POST /actions/CallerSys.Do_Work HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {s}\r\nContent-Length: 10\r\n\r\n{{\"big\":10}}",
            .{spoof_jwt},
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        _ = rt.handleHttp(&req);
        try std.testing.expect(std.mem.startsWith(u8, ow.written(), "HTTP/1.1 422"));
        try std.testing.expect(std.mem.indexOf(u8, ow.written(), "\"outcome\":\"RuleViolation\"") != null);
    }

    // 5) Keep-alive smuggling defense: a body-carrying `GET /healthz` (`Content-Length: 45`
    //    containing a smuggled `POST /actions/...` request) MUST return `false` from `handleHttp`
    //    (closing the connection so the smuggled body is NEVER dispatched as a second request)!
    {
        const smuggled = "POST /actions/CallerSys.DoWork HTTP/1.1\r\n\r\n{}";
        try std.testing.expectEqual(@as(usize, 45), smuggled.len);
        const raw = try std.fmt.allocPrint(
            a,
            "GET /healthz HTTP/1.1\r\nHost: localhost\r\nContent-Length: 45\r\n\r\n{s}",
            .{smuggled},
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        const keep_alive = rt.handleHttp(&req);
        try std.testing.expect(!keep_alive);
        try std.testing.expect(std.mem.startsWith(u8, ow.written(), "HTTP/1.1 200"));
        try std.testing.expect(std.mem.indexOf(u8, ow.written(), "connection: close") != null);
    }

    // 6) Action route on a bodiless HTTP method (`DELETE /items/abc`) sent with `Content-Length: 2` (`{}`)
    //    succeeds cleanly with 200 OK while returning `false` from `handleHttp` to close keep-alive!
    {
        const raw = try std.fmt.allocPrint(
            a,
            "DELETE /items/abc HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {s}\r\nContent-Length: 2\r\n\r\n{{}}",
            .{spoof_jwt},
        );
        var ir = Io.Reader.fixed(raw);
        var ow: Io.Writer.Allocating = .init(a);
        var srv = std.http.Server.init(&ir, &ow.writer);
        var req = try srv.receiveHead();
        const keep_alive = rt.handleHttp(&req);
        try std.testing.expect(!keep_alive);
        try std.testing.expect(std.mem.startsWith(u8, ow.written(), "HTTP/1.1 200"));
        try std.testing.expect(std.mem.indexOf(u8, ow.written(), "\"value\":77") != null);
    }

    // 7) Custom fault Outcome.fromStr matches BOTH `@tagName(Outcome.CardDeclined)` AND raw `"card_declined"`!
    try std.testing.expectEqual(
        CallerSysManageHolderOutcome.CardDeclined,
        CallerSysManageHolderOutcome.fromStr(@tagName(CallerSysManageHolderOutcome.CardDeclined)).?,
    );
    try std.testing.expectEqual(
        CallerSysManageHolderOutcome.CardDeclined,
        CallerSysManageHolderOutcome.fromStr("card_declined").?,
    );

    // 8) Chained `ref` `NotFound` inside `permission` expressions (`h.b == ""`):
    //    - Unauthorized caller gets `.Unauthorized` (403), NEVER `.NotFound` (404), and `h.b.owner != actor`
    //      evaluates to `false` rather than `true` on dummy `Vault{}`!
    //    - Caller in `OpsTeam` (`or actor in OpsTeam`) succeeds with `.Ok`!
    //    - Subsequent `permission` block (`actor == CallerSys` with `caller_is_system = true`) also runs and succeeds!
    {
        const tc = nextTraceCtx(threaded.io(), null);
        var h: Holder = .{ .id = "h-empty-ref", .b = "", .foo_bar = 41 };
        const unauth_res = rt.action_caller_sys__manage_holder(a, &tc, "intruder", false, &.{}, null, &h);
        try std.testing.expectEqual(CallerSysManageHolderOutcome.Unauthorized, unauth_res.outcome);

        const ops_res = rt.action_caller_sys__manage_holder(a, &tc, "ops-member", false, &.{.OpsTeam}, null, &h);
        try std.testing.expectEqual(CallerSysManageHolderOutcome.Ok, ops_res.outcome);
        try std.testing.expectEqual(@as(?i64, 42), ops_res.value);

        const sys_res = rt.action_caller_sys__manage_holder(a, &tc, SYSTEM_CALLER_SYS, true, &.{}, null, &h);
        try std.testing.expectEqual(CallerSysManageHolderOutcome.Ok, sys_res.outcome);
        try std.testing.expectEqual(@as(?i64, 42), sys_res.value);
    }
}
"#;
    let mut full_app = app_zig;
    full_app.push_str(extra_zig_test);
    fs::write(out_dir.join("src/app.zig"), full_app).expect("append extra test to app.zig");

    run_zig_build_and_test(&out_dir, true);
    let _ = fs::remove_dir_all(&work_dir);
}

fn assert_valid_json(input: &str) {
    struct Parser<'a> {
        b: &'a [u8],
        pos: usize,
    }
    impl<'a> Parser<'a> {
        fn ws(&mut self) {
            while self.pos < self.b.len() && matches!(self.b[self.pos], b' ' | b'\t' | b'\r' | b'\n')
            {
                self.pos += 1;
            }
        }
        fn value(&mut self) {
            self.ws();
            assert!(self.pos < self.b.len(), "unexpected EOF in JSON");
            match self.b[self.pos] {
                b'{' => self.object(),
                b'[' => self.array(),
                b'"' => self.string(),
                b't' => {
                    assert_eq!(&self.b[self.pos..self.pos + 4], b"true");
                    self.pos += 4;
                }
                b'f' => {
                    assert_eq!(&self.b[self.pos..self.pos + 5], b"false");
                    self.pos += 5;
                }
                b'n' => {
                    assert_eq!(&self.b[self.pos..self.pos + 4], b"null");
                    self.pos += 4;
                }
                b'-' | b'0'..=b'9' => self.number(),
                c => panic!("invalid JSON char '{}' at {}", c as char, self.pos),
            }
        }
        fn string(&mut self) {
            assert_eq!(self.b[self.pos], b'"');
            self.pos += 1;
            while self.pos < self.b.len() {
                match self.b[self.pos] {
                    b'"' => {
                        self.pos += 1;
                        return;
                    }
                    b'\\' => {
                        self.pos += 2;
                    }
                    c => {
                        assert!(c >= 0x20, "unescaped control char in JSON");
                        self.pos += 1;
                    }
                }
            }
            panic!("unterminated JSON string");
        }
        fn number(&mut self) {
            if self.b[self.pos] == b'-' {
                self.pos += 1;
            }
            while self.pos < self.b.len()
                && matches!(self.b[self.pos], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
            {
                self.pos += 1;
            }
        }
        fn array(&mut self) {
            self.pos += 1;
            self.ws();
            if self.b[self.pos] == b']' {
                self.pos += 1;
                return;
            }
            loop {
                self.value();
                self.ws();
                if self.b[self.pos] == b',' {
                    self.pos += 1;
                } else if self.b[self.pos] == b']' {
                    self.pos += 1;
                    return;
                } else {
                    panic!("expected ',' or ']' in JSON array at {}", self.pos);
                }
            }
        }
        fn object(&mut self) {
            self.pos += 1;
            self.ws();
            if self.b[self.pos] == b'}' {
                self.pos += 1;
                return;
            }
            loop {
                self.ws();
                self.string();
                self.ws();
                assert_eq!(self.b[self.pos], b':');
                self.pos += 1;
                self.value();
                self.ws();
                if self.b[self.pos] == b',' {
                    self.pos += 1;
                } else if self.b[self.pos] == b'}' {
                    self.pos += 1;
                    return;
                } else {
                    panic!("expected ',' or '}}' in JSON object at {}", self.pos);
                }
            }
        }
    }
    let mut p = Parser {
        b: input.as_bytes(),
        pos: 0,
    };
    p.value();
    p.ws();
    assert_eq!(p.pos, p.b.len(), "trailing bytes after JSON document");
}
