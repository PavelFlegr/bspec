//! CLI regression tests for the zero-dependency OpenAPI 3.0 / 3.1 importer (`import-openapi`),
//! verifying both YAML and JSON inputs and checking that generated `.bspec` specs always pass
//! `bspec-rs check` cleanly.

use std::process::Command;

#[test]
fn import_openapi_yaml_features_and_generated_bspec_passes_check() {
    let dir = std::env::temp_dir().join(format!("bspec-openapi-yaml-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let yaml_path = dir.join("payments.yaml");
    let out_bspec = dir.join("payments.bspec");

    let yaml = r##"
# OpenAPI 3.1 spec exercising anchors, merge keys, block scalars, flow collections, and $ref chains
openapi: "3.1.0"
info:
  title: |
    Payments Service
    Line Two
  version: "2.0"
components:
  parameters:
    BaseId: &base_id
      name: item-id
      in: path
      required: true
      schema: { type: string }
    PathLimit:
      name: limit
      in: query
      schema: { type: string }
    RefToId:
      $ref: "#/components/parameters/BaseId"
    IdempKey:
      name: Idempotency-Key
      in: header
      schema: { type: string }
    NonIdempHeader:
      name: X-Idempotency-Hint
      in: header
      schema: { type: string }
  schemas:
    Payload Body:
      type: object
      properties:
        layer:
          type: ["integer", "null"]
        Pay:
          type: boolean
        actor:
          type: string
        user-id:
          type: string
        user_id:
          type: integer
  pathItems:
    ItemEndpoint:
      parameters:
        - $ref: "#/components/parameters/RefToId"
        - $ref: "#/components/parameters/PathLimit"
      get:
        operationId: get-item
        description: >-
          Fetches an item
          by key.
        parameters:
          # Overrides path-level `limit: string` with `integer`
          - name: limit
            in: query
            schema: { type: integer }
          - $ref: "#/components/parameters/NonIdempHeader"
        responses:
          "200":
            content:
              application/json:
                schema: { type: string }
          "404": { description: Not found }
      delete:
        operationId: delete-item
        responses:
          "204": { description: Deleted }
          "401": { description: Unauthorized }
paths:
  /v1/orders:
    post:
      operationId: createOrder
      parameters:
        - $ref: "#/components/parameters/IdempKey"
      requestBody:
        content:
          application/json:
            schema:
              $ref: "#/components/schemas/Payload%20Body"
      responses:
        "201":
          content:
            application/json:
              schema: { type: integer }
        "409": { description: Conflict }
        "503": { description: Unavailable }
  /v1/items/{item-id}:
    $ref: "#/components/pathItems/ItemEndpoint"
"##;
    std::fs::write(&yaml_path, yaml).unwrap();

    let import = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "import-openapi",
            "--system",
            "Pay",
            yaml_path.to_str().unwrap(),
            "--out",
            out_bspec.to_str().unwrap(),
        ])
        .output()
        .expect("run import-openapi");
    assert_eq!(
        import.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&import.stdout),
        String::from_utf8_lossy(&import.stderr)
    );

    let generated = std::fs::read_to_string(&out_bspec).unwrap();
    // Multiline info.title was sanitized onto a single `// Service:` header line.
    assert!(generated.contains("// Service: Payments Service Line Two (v2.0)"), "{generated}");
    // Reserved keyword `layer`, built-in `actor`, and colliding `user-id`/`user_id` sanitized & deduped.
    assert!(generated.contains("layer_val: int"), "{generated}");
    assert!(generated.contains("actor_val: key"), "{generated}");
    assert!(generated.contains("user_id: key, user_id_2: int"), "{generated}");
    // Specific `Idempotency-Key` matched on CreateOrder (`idempotent by(idempotency_key)`),
    // while `X-Idempotency-Hint` did NOT become `by(x_idempotency_hint)` on GetItem.
    assert!(generated.contains("http POST \"/v1/orders\" idempotent by(idempotency_key)"), "{generated}");
    assert!(!generated.contains("by(x_idempotency_hint)"), "{generated}");
    assert!(generated.contains("action Pay.GetItem(item_id: key, limit: int, x_idempotency_hint: key) -> key http GET \"/v1/items/{item_id}\""), "{generated}");
    assert!(generated.contains("http DELETE \"/v1/items/{item_id}\""), "{generated}");

    // Most importantly: `bspec-rs check` on the generated `.bspec` file MUST exit 0!
    let check = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(&out_bspec)
        .output()
        .expect("run check");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        check.status.code(),
        Some(0),
        "generated bspec failed check:\n{}\n---\nstdout:\n{}\nstderr:\n{}",
        generated,
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
}

#[test]
fn import_openapi_json_key_return_without_key_param_still_passes_check() {
    let dir = std::env::temp_dir().join(format!("bspec-openapi-json-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let json_path = dir.join("token.json");
    let out_bspec = dir.join("token.bspec");

    let json = r#"{
        "openapi": "3.1.0",
        "info": { "title": "Token API" },
        "paths": {
            "/v1/token": {
                "post": {
                    "operationId": "issueToken",
                    "requestBody": {
                        "content": {
                            "application/json": {
                                "schema": {
                                    "type": "object",
                                    "properties": {
                                        "ttl": { "type": ["null", "integer"] }
                                    }
                                }
                            }
                        }
                    },
                    "responses": {
                        "200": {
                            "content": {
                                "application/json": {
                                    "schema": { "type": "string" }
                                }
                            }
                        }
                    }
                }
            }
        }
    }"#;
    std::fs::write(&json_path, json).unwrap();

    let import = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "import-openapi",
            "--system",
            "Auth",
            json_path.to_str().unwrap(),
            "--out",
            out_bspec.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(import.status.code(), Some(0), "{}", String::from_utf8_lossy(&import.stderr));

    let check = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(&out_bspec)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        check.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
}

#[test]
fn import_openapi_rejects_invalid_system_names_and_cyclic_refs() {
    let dir = std::env::temp_dir().join(format!("bspec-openapi-err-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let cyclic_path = dir.join("cyclic.yaml");
    std::fs::write(
        &cyclic_path,
        "openapi: '3.0.0'\npaths:\n  /a:\n    $ref: '#/paths/~1b'\n  /b:\n    $ref: '#/paths/~1a'\n",
    )
    .unwrap();

    let cyclic = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["import-openapi", "--system", "Pay", cyclic_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(cyclic.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&cyclic.stderr).contains("cyclic"), "{}", String::from_utf8_lossy(&cyclic.stderr));

    let valid_path = dir.join("ok.json");
    std::fs::write(&valid_path, r#"{"openapi":"3.0.0","paths":{}}"#).unwrap();
    for bad_sys in ["Actor", "layer", "Bad-Name"] {
        let out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
            .args(["import-openapi", "--system", bad_sys, valid_path.to_str().unwrap()])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2), "bad system {bad_sys} should exit 2");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn import_openapi_handles_colliding_path_shapes_flow_merges_and_rejects_alias_bombs() {
    let dir = std::env::temp_dir().join(format!("bspec-openapi-collide-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let yaml_path = dir.join("collide.yaml");
    let out_bspec = dir.join("collide.bspec");

    let yaml = r#"
openapi: "3.1.0"
components:
  parameters:
    IdBase: &id_base
      in: path
      schema: { allOf: [{ type: string }] }
paths:
  /v1/items/{id}:
    get:
      operationId: getItemById
      parameters:
        - { <<: *id_base, name: id }
      responses:
        "200": { description: ok }
  /v1/items/{item_id}:
    get:
      operationId: getItemByAltId
      parameters:
        - &alt_p name: item_id
          <<: *id_base
      responses:
        "200": { description: ok }
    delete:
      operationId: deleteItemByAltId
      parameters:
        - *alt_p
      responses:
        "204": { description: deleted }
"#;
    std::fs::write(&yaml_path, yaml).unwrap();

    let import = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "import-openapi",
            "--system",
            "Shop",
            yaml_path.to_str().unwrap(),
            "--out",
            out_bspec.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(import.status.code(), Some(0), "{}", String::from_utf8_lossy(&import.stderr));

    let generated = std::fs::read_to_string(&out_bspec).unwrap();
    assert!(generated.contains("// note: omitted duplicate http GET \"/v1/items/{item_id}\""), "{generated}");

    let check = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(&out_bspec)
        .output()
        .unwrap();
    assert_eq!(
        check.status.code(),
        Some(0),
        "generated bspec failed check:\n{generated}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    // Billion Laughs YAML alias bomb exits 2 cleanly in milliseconds.
    let bomb_path = dir.join("bomb.yaml");
    let mut bomb = String::from("a0: &a0 [x, x]\n");
    for i in 1..=22 {
        bomb.push_str(&format!("a{i}: &a{i} [*a{}, *a{}]\n", i - 1, i - 1));
    }
    std::fs::write(&bomb_path, bomb).unwrap();
    let bomb_out = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args(["import-openapi", "--system", "Shop", bomb_path.to_str().unwrap()])
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(bomb_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bomb_out.stderr).contains("node limit"));
}

#[test]
fn import_openapi_post_with_idempotency_key_and_only_200_emits_duplicate_request_and_passes_check() {
    let dir = std::env::temp_dir().join(format!("bspec-openapi-idem-200-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let json_path = dir.join("charges.json");
    let out_bspec = dir.join("charges.bspec");

    let json = r#"{
        "openapi": "3.1.0",
        "info": { "title": "Charges API" },
        "paths": {
            "/v1/charges": {
                "post": {
                    "operationId": "createCharge",
                    "parameters": [
                        {
                            "name": "Idempotency-Key",
                            "in": "header",
                            "required": true,
                            "schema": { "type": "string" }
                        }
                    ],
                    "requestBody": {
                        "content": {
                            "application/json": {
                                "schema": {
                                    "type": "object",
                                    "properties": {
                                        "amount": { "type": "integer" }
                                    }
                                }
                            }
                        }
                    },
                    "responses": {
                        "200": {
                            "content": {
                                "application/json": {
                                    "schema": { "type": "integer" }
                                }
                            }
                        }
                    }
                }
            }
        }
    }"#;
    std::fs::write(&json_path, json).unwrap();

    let import = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .args([
            "import-openapi",
            "--system",
            "Billing",
            json_path.to_str().unwrap(),
            "--out",
            out_bspec.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(import.status.code(), Some(0), "{}", String::from_utf8_lossy(&import.stderr));

    let generated = std::fs::read_to_string(&out_bspec).unwrap();
    assert!(generated.contains("idempotent by(idempotency_key)"), "{generated}");
    assert!(generated.contains("on DuplicateRequest"), "{generated}");

    let check = Command::new(env!("CARGO_BIN_EXE_bspec-rs"))
        .arg("check")
        .arg(&out_bspec)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        check.status.code(),
        Some(0),
        "generated bspec failed check:\n{generated}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
}
