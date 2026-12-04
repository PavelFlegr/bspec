mod db_ops;
mod deploy;
mod expr;
pub(crate) mod naming;
mod router;
mod runtime;
mod schema;
mod stmts;

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::ast::Spec;

const ZIG_RT_PG: &str = include_str!("zig_rt/pg.zig");
const ZIG_RT_AMQP: &str = include_str!("zig_rt/amqp.zig");
const ZIG_RT_OIDC: &str = include_str!("zig_rt/oidc.zig");

pub struct ZigCodegenResult {
    pub files: Vec<String>,
}

pub fn compile_to_zig(
    spec: &Spec,
    out_dir: &Path,
    pkg_name: &str,
) -> Result<ZigCodegenResult, String> {
    let expanded;
    let spec = if spec.functions.is_empty() {
        spec
    } else {
        expanded = {
            let mut s = spec.clone();
            crate::layers::expand_fn_calls(&mut s);
            s
        };
        &expanded
    };
    let src_dir = out_dir.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create output dir '{}': {}", src_dir.display(), e))?;

    let pkg = naming::sanitize_pkg(pkg_name);
    let mut written = Vec::new();

    let files: Vec<(String, String)> = vec![
        ("build.zig".to_string(), schema::gen_build_zig(&pkg)),
        ("schema.sql".to_string(), schema::gen_schema_sql(spec)),
        ("src/pg.zig".to_string(), ZIG_RT_PG.to_string()),
        ("src/amqp.zig".to_string(), ZIG_RT_AMQP.to_string()),
        (
            "src/rabbitmq_c.h".to_string(),
            "#include <sys/time.h>\n#include <rabbitmq-c/amqp.h>\n#include <rabbitmq-c/tcp_socket.h>\n"
                .to_string(),
        ),
        ("src/oidc.zig".to_string(), ZIG_RT_OIDC.to_string()),
        ("src/app.zig".to_string(), runtime::gen_app_zig(spec, &pkg)),
        ("src/main.zig".to_string(), router::gen_main_zig(spec, &pkg)),
        ("openapi.json".to_string(), deploy::gen_openapi_json(spec, &pkg)),
        (
            "docker-compose.yml".to_string(),
            deploy::gen_docker_compose_yml(spec, &pkg),
        ),
        ("Dockerfile".to_string(), deploy::gen_dockerfile(&pkg)),
        (
            ".dockerignore".to_string(),
            "zig-out\n.zig-cache\n.git\n".to_string(),
        ),
        ("k8s.yaml".to_string(), deploy::gen_k8s_yaml(spec, &pkg)),
    ];

    for (rel, content) in files {
        let p = out_dir.join(&rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir '{}': {}", parent.display(), e))?;
        }
        fs::write(&p, content)
            .map_err(|e| format!("failed to write '{}': {}", p.display(), e))?;
        written.push(p.to_string_lossy().into_owned());
    }

    // Best-effort `zig fmt` on generated .zig files
    let zig_files: Vec<&String> = written.iter().filter(|p| p.ends_with(".zig")).collect();
    if !zig_files.is_empty() {
        let zig_bin = std::env::var("ZIG").unwrap_or_else(|_| {
            let local_zig = "/home/pavel/.local/bin/zig";
            if Path::new(local_zig).exists() {
                local_zig.to_string()
            } else {
                "zig".to_string()
            }
        });
        let _ = Command::new(zig_bin)
            .arg("fmt")
            .args(&zig_files)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }

    Ok(ZigCodegenResult { files: written })
}
