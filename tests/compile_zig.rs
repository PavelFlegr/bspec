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

fn run_zig_build_and_test(out_dir: &Path) {
    let zig = zig_bin();

    let build_out = Command::new(&zig)
        .arg("build")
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

    let test_out = Command::new(&zig)
        .arg("build")
        .arg("test")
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

    run_zig_build_and_test(&out_dir);
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn compile_fx_payments_app_zig_builds_and_passes_tests() {
    let out_dir = temp_out_dir("fx-payments");
    let spec_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/fx_payments_app.bspec");

    run_bspec_compile(&spec_path, &out_dir, "fx_payments", true);
    run_zig_build_and_test(&out_dir);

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
    run_zig_build_and_test(&out_dir);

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
