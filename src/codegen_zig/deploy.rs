use std::collections::{BTreeMap, HashSet};

use crate::ast::*;

use super::naming::*;

fn openapi_type_schema(spec: &Spec, ty: &ValueType) -> String {
    match ty {
        ValueType::Int => "{\"type\": \"integer\", \"format\": \"int64\"}".to_string(),
        ValueType::Bool => "{\"type\": \"boolean\"}".to_string(),
        ValueType::List { name, .. } => {
            let elem = openapi_type_schema(
                spec,
                &ValueType::Resource {
                    name: name.clone(),
                    res_idx: None,
                },
            );
            format!("{{\"type\": \"array\", \"items\": {}}}", elem)
        }
        ValueType::Resource { name, .. } => {
            if let Some(r) = spec.resources.iter().find(|r| r.name == *name) {
                let rfields = resolve_resource_fields(r);
                let has_user_id = rfields.iter().any(|rf| rf.decl.name == "id");
                let has_user_ver = rfields.iter().any(|rf| rf.decl.name == "version");
                let mut props = Vec::new();
                if !has_user_id {
                    props.push("\"id\": {\"type\": \"string\"}".to_string());
                } else {
                    props.push("\"$pk\": {\"type\": \"string\"}".to_string());
                }
                if !r.states.is_empty() {
                    let states: Vec<String> = r.states.iter().map(|s| json_quote(s)).collect();
                    props.push(format!(
                        "\"state\": {{\"type\": \"string\", \"enum\": [{}]}}",
                        states.join(", ")
                    ));
                }
                for rf in rfields {
                    let f = rf.decl;
                    if f.is_pii {
                        continue;
                    }
                    let fty = match f.ty {
                        ValueType::Int => "{\"type\": \"integer\", \"format\": \"int64\"}",
                        ValueType::Bool => "{\"type\": \"boolean\"}",
                        _ => "{\"type\": \"string\"}",
                    };
                    props.push(format!("{}: {}", json_quote(&f.name), fty));
                }
                if !has_user_ver {
                    props.push("\"version\": {\"type\": \"integer\", \"format\": \"int64\"}".to_string());
                } else {
                    props.push("\"$version\": {\"type\": \"integer\", \"format\": \"int64\"}".to_string());
                }
                format!("{{\"type\": \"object\", \"properties\": {{{}}}}}", props.join(", "))
            } else {
                "{\"type\": \"string\"}".to_string()
            }
        }
        ValueType::State { res_idx } => {
            let r = &spec.resources[*res_idx];
            let states: Vec<String> = r.states.iter().map(|s| json_quote(s)).collect();
            format!("{{\"type\": \"string\", \"enum\": [{}]}}", states.join(", "))
        }
        _ => "{\"type\": \"string\"}".to_string(),
    }
}

fn extract_template_params(path: &str) -> HashSet<String> {
    let mut out = HashSet::new();
    let mut rest = path;
    while let Some(open) = rest.find('{') {
        if let Some(close) = rest[open..].find('}') {
            let name = &rest[open + 1..open + close];
            if !name.is_empty() {
                out.insert(name.to_string());
            }
            rest = &rest[open + close + 1..];
        } else {
            break;
        }
    }
    out
}

fn build_operation_json(
    spec: &Spec,
    act: &ActionDecl,
    op_id: &str,
    method_lower: &str,
    path_params: &HashSet<String>,
) -> String {
    let mut params_json = Vec::new();
    let mut body_props = Vec::new();
    let has_body = matches!(method_lower, "post" | "put" | "patch");

    for p in &act.params {
        let jty = match p.ty {
            ValueType::Int => "integer",
            ValueType::Bool => "boolean",
            _ => "string",
        };
        if path_params.contains(&p.name) {
            params_json.push(format!(
                "{{\"name\": {}, \"in\": \"path\", \"required\": true, \"schema\": {{\"type\": {}}}}}",
                json_quote(&p.name),
                json_quote(jty)
            ));
        } else if has_body {
            body_props.push(format!(
                "{}: {{\"type\": {}}}",
                json_quote(&p.name),
                json_quote(jty)
            ));
        } else {
            params_json.push(format!(
                "{{\"name\": {}, \"in\": \"query\", \"required\": false, \"schema\": {{\"type\": {}}}}}",
                json_quote(&p.name),
                json_quote(jty)
            ));
        }
    }

    let ok_schema = if let Some(ref rt) = act.return_type {
        format!(
            "{{\"type\": \"object\", \"properties\": {{\"outcome\": {{\"type\": \"string\"}}, \"value\": {}}}}}",
            openapi_type_schema(spec, rt)
        )
    } else {
        "{\"type\": \"object\", \"properties\": {\"outcome\": {\"type\": \"string\"}}}".to_string()
    };

    let mut responses: BTreeMap<&'static str, String> = BTreeMap::new();
    responses.insert(
        "200",
        format!(
            "{{\"description\": \"Ok\", \"content\": {{\"application/json\": {{\"schema\": {}}}}}}}",
            ok_schema
        ),
    );
    for br in &act.branches {
        let (code, desc) = match &br.category {
            ErrorCategory::Ok => continue,
            ErrorCategory::Unauthorized => ("403", "Unauthorized"),
            ErrorCategory::NotFound => ("404", "NotFound"),
            ErrorCategory::ConcurrencyConflict => ("409", "ConcurrencyConflict"),
            ErrorCategory::DuplicateRequest => ("409", "DuplicateRequest"),
            ErrorCategory::InvalidState => ("422", "InvalidState"),
            ErrorCategory::RuleViolation => ("422", "RuleViolation"),
            ErrorCategory::Fault(f) => ("422", f.as_str()),
            ErrorCategory::Timeout => ("504", "Timeout"),
            ErrorCategory::ResourceUnavailable => ("503", "ResourceUnavailable"),
        };
        responses
            .entry(code)
            .or_insert_with(|| format!("{{\"description\": {}}}", json_quote(desc)));
    }

    let resp_entries: Vec<String> = responses
        .into_iter()
        .map(|(k, v)| format!("          {}: {}", json_quote(k), v))
        .collect();

    let mut fields = Vec::new();
    fields.push(format!("        \"operationId\": {}", json_quote(op_id)));
    if !params_json.is_empty() {
        fields.push(format!("        \"parameters\": [{}]", params_json.join(", ")));
    }
    if !body_props.is_empty() {
        fields.push(format!(
            "        \"requestBody\": {{\"required\": true, \"content\": {{\"application/json\": {{\"schema\": {{\"type\": \"object\", \"properties\": {{{}}}}}}}}}}}",
            body_props.join(", ")
        ));
    }
    fields.push(format!("        \"responses\": {{\n{}\n        }}", resp_entries.join(",\n")));

    format!("{{\n{}\n      }}", fields.join(",\n"))
}

/// Pure-`std` OpenAPI 3.1.0 generator (zero external crate dependencies).
pub fn gen_openapi_json(spec: &Spec, pkg: &str) -> String {
    // Path -> Vec<(method_lower, operation_json)>
    let mut path_ops: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();

    for act in &spec.actions {
        let rpc_path = format!("/actions/{}", act.name);
        let rpc_op_id = if act.http_path.is_some() {
            format!("{}_rpc", act.name)
        } else {
            act.name.clone()
        };
        let rpc_op = build_operation_json(spec, act, &rpc_op_id, "post", &HashSet::new());
        path_ops
            .entry(rpc_path)
            .or_default()
            .push(("post".to_string(), rpc_op));

        if let Some(ref hp) = act.http_path {
            let method_lower = act
                .http_method
                .as_deref()
                .unwrap_or("POST")
                .to_ascii_lowercase();
            let pparams = extract_template_params(hp);
            let custom_op = build_operation_json(spec, act, &act.name, &method_lower, &pparams);
            let ops = path_ops.entry(hp.clone()).or_default();
            if let Some(existing) = ops.iter_mut().find(|(m, _)| *m == method_lower) {
                existing.1 = custom_op;
            } else {
                ops.push((method_lower, custom_op));
            }
        }
    }

    let mut path_blocks = Vec::new();
    for (p, methods) in path_ops {
        let method_strs: Vec<String> = methods
            .into_iter()
            .map(|(m, op)| format!("      {}: {}", json_quote(&m), op))
            .collect();
        path_blocks.push(format!("    {}: {{\n{}\n    }}", json_quote(&p), method_strs.join(",\n")));
    }

    format!(
        "{{\n  \"openapi\": \"3.1.0\",\n  \"info\": {{\n    \"title\": {},\n    \"version\": \"0.1.0\"\n  }},\n  \"paths\": {{\n{}\n  }}\n}}\n",
        json_quote(pkg),
        path_blocks.join(",\n")
    )
}

pub fn gen_docker_compose_yml(_spec: &Spec, pkg: &str) -> String {
    format!(
        "services:\n\
         \x20 postgres:\n\
         \x20   image: postgres:16-alpine\n\
         \x20   environment:\n\
         \x20     POSTGRES_USER: postgres\n\
         \x20     POSTGRES_PASSWORD: postgres\n\
         \x20     POSTGRES_DB: {pkg}\n\
         \x20   ports: [\"5432:5432\"]\n\
         \x20   volumes: [\"./schema.sql:/docker-entrypoint-initdb.d/01-schema.sql:ro\"]\n\
         \x20 rabbitmq:\n\
         \x20   image: rabbitmq:4-management-alpine\n\
         \x20   ports: [\"5672:5672\", \"15672:15672\"]\n\
         \x20 app:\n\
         \x20   build: .\n\
         \x20   ports: [\"8080:8080\"]\n\
         \x20   environment:\n\
         \x20     DATABASE_URL: postgres://postgres:postgres@postgres:5432/{pkg}\n\
         \x20     AMQP_URL: amqp://guest:guest@rabbitmq:5672/%2f\n\
         \x20   depends_on: [postgres, rabbitmq]\n",
        pkg = pkg
    )
}

pub fn gen_dockerfile(pkg: &str) -> String {
    format!(
        "FROM debian:bookworm-slim AS builder\n\
         ARG ZIG_VERSION=0.17.0\n\
         RUN apt-get update && apt-get install -y --no-install-recommends \\\n\
         \x20   ca-certificates curl xz-utils gcc libc6-dev libpq-dev librabbitmq-dev \\\n\
         \x20   && case \"$(uname -m)\" in x86_64|amd64) ZIG_ARCH=x86_64 ;; aarch64|arm64) ZIG_ARCH=aarch64 ;; *) ZIG_ARCH=\"$(uname -m)\" ;; esac \\\n\
         \x20   && (curl -fsSL \"https://ziglang.org/download/${{ZIG_VERSION}}/zig-${{ZIG_ARCH}}-linux-${{ZIG_VERSION}}.tar.xz\" -o /tmp/zig.tar.xz \\\n\
         \x20       || curl -fsSL \"https://ziglang.org/builds/zig-${{ZIG_ARCH}}-linux-${{ZIG_VERSION}}.tar.xz\" -o /tmp/zig.tar.xz) \\\n\
         \x20   && mkdir -p /opt/zig \\\n\
         \x20   && tar -xJf /tmp/zig.tar.xz -C /opt/zig --strip-components=1 \\\n\
         \x20   && rm -f /tmp/zig.tar.xz \\\n\
         \x20   && rm -rf /var/lib/apt/lists/*\n\
         ENV PATH=\"/opt/zig:${{PATH}}\"\n\
         WORKDIR /app\n\
         COPY . .\n\
         RUN zig build -Doptimize=ReleaseSafe\n\n\
         FROM debian:bookworm-slim\n\
         RUN apt-get update && apt-get install -y --no-install-recommends \\\n\
         \x20   ca-certificates libpq5 librabbitmq4 \\\n\
         \x20   && rm -rf /var/lib/apt/lists/*\n\
         COPY --from=builder /app/zig-out/bin/{pkg} /{pkg}\n\
         EXPOSE 8080\n\
         ENTRYPOINT [\"/{pkg}\"]\n",
        pkg = pkg
    )
}

pub fn gen_k8s_yaml(_spec: &Spec, pkg: &str) -> String {
    format!(
        "apiVersion: apps/v1\n\
         kind: Deployment\n\
         metadata:\n\
         \x20 name: {pkg}\n\
         spec:\n\
         \x20 replicas: 2\n\
         \x20 selector:\n\
         \x20   matchLabels: {{ app: {pkg} }}\n\
         \x20 template:\n\
         \x20   metadata:\n\
         \x20     labels: {{ app: {pkg} }}\n\
         \x20     annotations:\n\
         \x20       prometheus.io/scrape: \"true\"\n\
         \x20       prometheus.io/port: \"8080\"\n\
         \x20       prometheus.io/path: \"/metrics\"\n\
         \x20   spec:\n\
         \x20     containers:\n\
         \x20       - name: {pkg}\n\
         \x20         image: {pkg}:latest\n\
         \x20         ports: [{{ containerPort: 8080 }}]\n\
         \x20         livenessProbe:\n\
         \x20           httpGet: {{ path: /healthz, port: 8080 }}\n\
         \x20         readinessProbe:\n\
         \x20           httpGet: {{ path: /readyz, port: 8080 }}\n",
        pkg = pkg
    )
}
