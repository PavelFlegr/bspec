use crate::ast::*;

use super::naming::*;
use super::stmts::collect_callee_effects;

pub fn emit_zig_http_router(spec: &Spec, out: &mut String) {
    out.push_str(
        "    pub fn handleHttp(self: *Runtime, req: *std.http.Server.Request) bool {\n\
         \x20       var stack_buf: [16 * 1024]u8 = undefined;\n\
         \x20       var bfa = std.heap.BufferFirstAllocator.init(&stack_buf, self.gpa);\n\
         \x20       var arena_impl = std.heap.ArenaAllocator.init(bfa.allocator());\n\
         \x20       defer arena_impl.deinit();\n\
         \x20       const arena = arena_impl.allocator();\n\n\
         \x20       // Validate request framing up front before probes, OIDC, or body reads so\n\
         \x20       // bodiless POST/PUT/PATCH requests cannot trigger `Server.zig` discard assertions\n\
         \x20       // and oversized bodies never drain gigabytes on keep-alive sockets.\n\
         \x20       if (req.head.content_length) |cl| {\n\
         \x20           if (cl > 1024 * 1024) {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"payload_too_large\\\"}\", .{ .status = .payload_too_large, .keep_alive = false, .extra_headers = &.{.{ .name = \"content-type\", .value = \"application/json\" }} }) catch {};\n\
         \x20               return false;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       if (req.head.method.requestHasBody() and req.head.transfer_encoding == .none and req.head.content_length == null) {\n\
         \x20           req.respond(\"{\\\"error\\\":\\\"length_required\\\"}\", .{ .status = .length_required, .keep_alive = false, .extra_headers = &.{.{ .name = \"content-type\", .value = \"application/json\" }} }) catch {};\n\
         \x20           return false;\n\
         \x20       }\n\n\
         \x20       const req_method = req.head.method;\n\
         \x20       const req_keep_alive = req.head.keep_alive;\n\
         \x20       // Methods like GET/DELETE/HEAD/OPTIONS return false from `requestHasBody()` in Zig 0.17,\n\
         \x20       // so neither `readerExpectContinue` nor `req.respond` drains `Content-Length > 0` or\n\
         \x20       // `Transfer-Encoding` bytes on those methods. Close keep-alive whenever an unconsumed\n\
         \x20       // wire body is present so leftover body bytes can never smuggle a pipelined HTTP request.\n\
         \x20       const has_wire_body = req_method.requestHasBody() or (req.head.content_length != null and req.head.content_length.? > 0) or req.head.transfer_encoding != .none;\n\
         \x20       const safe_early_keep_alive = req_keep_alive and !has_wire_body;\n\
         \x20       const safe_body_keep_alive = req_keep_alive and (req_method.requestHasBody() or !has_wire_body);\n\
         \x20       const full_target = arena.dupe(u8, req.head.target) catch return false;\n\
         \x20       const q_pos = std.mem.indexOfScalar(u8, full_target, '?');\n\
         \x20       const path = if (q_pos) |qp| full_target[0..qp] else full_target;\n\
         \x20       const query = if (q_pos) |qp| full_target[qp + 1 ..] else \"\";\n\n\
         \x20       // Probes & Prometheus metrics (never drain unread request bodies on early return)\n\
         \x20       if (std.mem.eql(u8, path, \"/healthz\")) {\n\
         \x20           req.respond(\"ok\", .{ .status = .ok, .keep_alive = safe_early_keep_alive, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain\" }} }) catch return false;\n\
         \x20           return safe_early_keep_alive;\n\
         \x20       }\n\
         \x20       if (std.mem.eql(u8, path, \"/readyz\")) {\n\
         \x20           const ready = self.isReady();\n\
         \x20           req.respond(if (ready) \"ready\" else \"not ready\", .{ .status = if (ready) .ok else .service_unavailable, .keep_alive = safe_early_keep_alive, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain\" }} }) catch return false;\n\
         \x20           return safe_early_keep_alive;\n\
         \x20       }\n\
         \x20       if (std.mem.eql(u8, path, \"/metrics\")) {\n\
         \x20           const body = self.metrics.renderPrometheus(arena) catch \"\";\n\
         \x20           req.respond(body, .{ .status = .ok, .keep_alive = safe_early_keep_alive, .extra_headers = &.{.{ .name = \"content-type\", .value = \"text/plain; version=0.0.4\" }} }) catch return false;\n\
         \x20           return safe_early_keep_alive;\n\
         \x20       }\n\n\
         \x20       _ = self.metrics.http_inflight.fetchAdd(1, .release);\n\
         \x20       defer _ = self.metrics.http_inflight.fetchSub(1, .release);\n\n\
         \x20       // Copy header slices onto `arena` BEFORE initializing the body reader (which invalidates `head_buffer`!).\n\
         \x20       var incoming_tp: ?[]const u8 = null;\n\
         \x20       var auth_hdr: ?[]const u8 = null;\n\
         \x20       var x_actor: ?[]const u8 = null;\n\
         \x20       var x_groups: ?[]const u8 = null;\n\
         \x20       var x_internal_token: ?[]const u8 = null;\n\
         \x20       var idemp_key: ?[]const u8 = null;\n\
         \x20       var hit = req.iterateHeaders();\n\
         \x20       while (hit.next()) |h| {\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"traceparent\")) incoming_tp = arena.dupe(u8, h.value) catch null;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"authorization\")) auth_hdr = arena.dupe(u8, h.value) catch null;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"x-actor\")) x_actor = arena.dupe(u8, h.value) catch null;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"x-groups\")) x_groups = arena.dupe(u8, h.value) catch null;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"x-internal-token\")) x_internal_token = arena.dupe(u8, h.value) catch null;\n\
         \x20           if (std.ascii.eqlIgnoreCase(h.name, \"idempotency-key\")) idemp_key = arena.dupe(u8, h.value) catch null;\n\
         \x20       }\n\
         \x20       const tc = nextTraceCtx(self.io, incoming_tp);\n\n\
         \x20       // Internal service authentication (`BSPEC_INTERNAL_TOKEN` + `x-actor` for declared systems)\n\
         \x20       var verified_actor: ?[]const u8 = null;\n\
         \x20       var verified_is_system: bool = false;\n\
         \x20       var jwt_groups_list: std.ArrayList(Group) = .empty;\n\
         \x20       const valid_internal_tok = if (self.internal_token) |expected_tok|\n\
         \x20           (if (x_internal_token) |got_tok| constantTimeTokenEql(expected_tok, got_tok) else false)\n\
         \x20       else\n\
         \x20           false;\n\
         \x20       if (valid_internal_tok) {\n\
         \x20           if (x_actor) |xa| {\n\
         \x20               if (isDeclaredSystem(xa)) {\n\
         \x20                   verified_actor = xa;\n\
         \x20                   verified_is_system = true;\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\n\
         \x20       // OIDC Bearer verification when not already authenticated as a declared internal system\n\
         \x20       if (verified_actor == null) {\n\
         \x20           if (auth_hdr) |ah_raw| {\n\
         \x20               const ah = std.mem.trim(u8, ah_raw, \" \\t\");\n\
         \x20               if (ah.len > 7 and std.ascii.eqlIgnoreCase(ah[0..7], \"Bearer \")) {\n\
         \x20                   const tok = std.mem.trim(u8, ah[7..], \" \\t\");\n\
         \x20                   if (tok.len == 0) {\n\
         \x20                       if (self.oidc_verifier.cfg.enabled) {\n\
         \x20                           req.respond(\"{\\\"error\\\":\\\"invalid_token\\\"}\", .{ .status = .unauthorized, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20                           return safe_early_keep_alive;\n\
         \x20                       }\n\
         \x20                   } else if (self.oidc_verifier.verifyBearer(arena, &self.http_client, tok)) |vt| {\n\
         \x20                       verified_actor = vt.actor;\n\
         \x20                       verified_is_system = false;\n\
         \x20                       for (vt.group_names) |gn| {\n\
         \x20                           if (Group.fromName(gn)) |g| jwt_groups_list.append(arena, g) catch {};\n\
         \x20                       }\n\
         \x20                   } else |_| {\n\
         \x20                       if (self.oidc_verifier.cfg.enabled) {\n\
         \x20                           req.respond(\"{\\\"error\\\":\\\"invalid_token\\\"}\", .{ .status = .unauthorized, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20                           return safe_early_keep_alive;\n\
         \x20                       }\n\
         \x20                   }\n\
         \x20               } else if (self.oidc_verifier.cfg.enabled) {\n\
         \x20                   req.respond(\"{\\\"error\\\":\\\"invalid_authorization_header\\\"}\", .{ .status = .unauthorized, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20                   return safe_early_keep_alive;\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       if (verified_actor == null) {\n\
         \x20           if (self.oidc_verifier.cfg.enabled and !self.oidc_verifier.cfg.dev_allow_x_actor) {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"unauthorized\\\"}\", .{ .status = .unauthorized, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20               return safe_early_keep_alive;\n\
         \x20           }\n\
         \x20           const allow_dev_sys = !self.oidc_verifier.cfg.enabled and self.oidc_verifier.cfg.dev_allow_x_actor and self.internal_token == null;\n\
         \x20           if (x_actor) |xa| {\n\
         \x20               if (isDeclaredSystem(xa) and !allow_dev_sys) {\n\
         \x20                   req.respond(\"{\\\"error\\\":\\\"unauthorized\\\"}\", .{ .status = .unauthorized, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20                   return safe_early_keep_alive;\n\
         \x20               }\n\
         \x20               verified_actor = xa;\n\
         \x20               verified_is_system = allow_dev_sys and isDeclaredSystem(xa);\n\
         \x20           }\n\
         \x20           if (x_groups) |xg| {\n\
         \x20               var git = std.mem.splitScalar(u8, xg, ',');\n\
         \x20               while (git.next()) |gn| {\n\
         \x20                   const t = std.mem.trim(u8, gn, \" \\t\");\n\
         \x20                   if (Group.fromName(t)) |g| jwt_groups_list.append(arena, g) catch {};\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const jwt_groups = jwt_groups_list.items;\n\n\
         \x20       var body_buf: [4096]u8 = undefined;\n\
         \x20       const reader = req.readerExpectContinue(&body_buf) catch return false;\n\
         \x20       const body_bytes = reader.allocRemaining(arena, .limited(1024 * 1024)) catch |err| switch (err) {\n\
         \x20           error.StreamTooLong => {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"payload_too_large\\\"}\", .{ .status = .payload_too_large, .keep_alive = false, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch {};\n\
         \x20               return false;\n\
         \x20           },\n\
         \x20           else => return false,\n\
         \x20       };\n\
         \x20       const trimmed_body = std.mem.trim(u8, body_bytes, \" \\t\\r\\n\");\n\
         \x20       var json_obj: ?std.json.ObjectMap = null;\n\
         \x20       if (trimmed_body.len > 0) {\n\
         \x20           const parsed = std.json.parseFromSlice(std.json.Value, arena, trimmed_body, .{}) catch {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"invalid_json\\\"}\", .{ .status = .bad_request, .keep_alive = safe_body_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20               return safe_body_keep_alive;\n\
         \x20           };\n\
         \x20           if (parsed.value != .object) {\n\
         \x20               req.respond(\"{\\\"error\\\":\\\"invalid_json_object\\\"}\", .{ .status = .bad_request, .keep_alive = safe_body_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20               return safe_body_keep_alive;\n\
         \x20           }\n\
         \x20           json_obj = parsed.value.object;\n\
         \x20       }\n\n",
    );

    out.push_str(
        "        _ = .{ req_method, query, json_obj, verified_actor, verified_is_system, jwt_groups, idemp_key, safe_body_keep_alive };\n",
    );
    for (aidx, act) in spec.actions.iter().enumerate() {
        let asn = act_fn_slug(spec, &act.name);
        let ok_m = outcome_enum_member(act, "Ok");
        let rpc_path = zig_str_lit(&format!("/actions/{}", act.name));
        let (route_cond, tmpl_opt) = if let Some(ref hp) = act.http_path {
            let method_enum = match act.http_method.as_deref().unwrap_or("POST") {
                "GET" => ".GET",
                "PUT" => ".PUT",
                "PATCH" => ".PATCH",
                "DELETE" => ".DELETE",
                _ => ".POST",
            };
            let hp_lit = zig_str_lit(hp);
            if !hp.contains('{') {
                (
                    format!(
                        "(req_method == .POST and std.mem.eql(u8, path, {})) or (req_method == {} and std.mem.eql(u8, path, {}))",
                        rpc_path, method_enum, hp_lit
                    ),
                    None,
                )
            } else {
                (
                    format!(
                        "(req_method == .POST and std.mem.eql(u8, path, {})) or (req_method == {} and matchPathTemplate(path, {}))",
                        rpc_path, method_enum, hp_lit
                    ),
                    Some(hp.as_str()),
                )
            }
        } else {
            (
                format!("req_method == .POST and std.mem.eql(u8, path, {})", rpc_path),
                None,
            )
        };

        let cache_res_idx: Option<usize> = if act.http_method.as_deref() == Some("GET")
            && !spec.permissions.iter().any(|p| p.action_idx == Some(aidx))
        {
            match act.return_type {
                Some(ValueType::List { res_idx: Some(ridx), .. }) => Some(ridx),
                _ => None,
            }
        } else {
            None
        };
        let mut invalidated_res_idxs: Vec<usize> = Vec::new();
        let eff = collect_callee_effects(spec, &act.name);
        for wname in &eff.writes {
            if let Some(ri) = spec.resources.iter().position(|r| &r.name == wname) {
                if !invalidated_res_idxs.contains(&ri) {
                    invalidated_res_idxs.push(ri);
                }
            }
        }
        invalidated_res_idxs.sort_unstable();

        out.push_str(&format!(
            "        if ({}) {{\n\
             \x20           const t0 = Io.Clock.Timestamp.now(self.io, .awake).raw.nanoseconds;\n\
             \x20           const wall_t0: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds)));\n",
            route_cond
        ));
        if let Some(cridx) = cache_res_idx {
            out.push_str(&format!(
                "            const __cache_gen = self.read_cache.gen({});\n\
                 \x20           if (req_method == .GET) {{\n\
                 \x20               if (self.read_cache.get({}, full_target, arena)) |__cached_body| {{\n\
                 \x20                   const dt_us: u64 = @intCast(@max(0, @divFloor(Io.Clock.Timestamp.now(self.io, .awake).raw.nanoseconds - t0, 1000)));\n\
                 \x20                   _ = self.metrics.act_{}_us_sum.fetchAdd(dt_us, .monotonic);\n\
                 \x20                   _ = self.metrics.act_{}_ok.fetchAdd(1, .monotonic);\n\
                 \x20                   req.respond(__cached_body, .{{ .status = .ok, .keep_alive = safe_body_keep_alive, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"x-cache\", .value = \"HIT\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch return false;\n\
                 \x20                   return safe_body_keep_alive;\n\
                 \x20               }}\n\
                 \x20           }}\n",
                cridx, cridx, asn, asn
            ));
        }

        let has_res_params = act
            .params
            .iter()
            .any(|p| matches!(p.ty, ValueType::Resource { .. }));
        if has_res_params {
            out.push_str(
                "            const __load_conn = self.pg_pool.acquire() catch {\n\
                 \x20               req.respond(\"{\\\"outcome\\\":\\\"ResourceUnavailable\\\"}\", .{ .status = .service_unavailable, .keep_alive = safe_body_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
                 \x20               return safe_body_keep_alive;\n\
                 \x20           };\n",
            );
        }

        let mut call_args = Vec::new();
        for (pi, p) in act.params.iter().enumerate() {
            let pvar = format!("__p_{}", pi);
            let pname_lit = zig_str_lit(&p.name);
            let path_extract = tmpl_opt.and_then(|tmpl| {
                if tmpl.contains(&format!("{{{}}}", p.name)) {
                    Some(format!(
                        "extractPathParam(arena, path, {}, {})",
                        zig_str_lit(tmpl),
                        pname_lit
                    ))
                } else {
                    None
                }
            });

            match &p.ty {
                ValueType::Int => {
                    let expr = if let Some(ref pe) = path_extract {
                        format!(
                            "if ({}) |ps| (std.fmt.parseInt(i64, ps, 10) catch 0) else getParamInt(arena, json_obj, query, {})",
                            pe, pname_lit
                        )
                    } else {
                        format!("getParamInt(arena, json_obj, query, {})", pname_lit)
                    };
                    out.push_str(&format!("            const {}: i64 = {};\n", pvar, expr));
                    call_args.push(pvar);
                }
                ValueType::Bool => {
                    let expr = if let Some(ref pe) = path_extract {
                        format!(
                            "if ({}) |ps| (std.mem.eql(u8, ps, \"true\") or std.mem.eql(u8, ps, \"1\")) else getParamBool(arena, json_obj, query, {})",
                            pe, pname_lit
                        )
                    } else {
                        format!("getParamBool(arena, json_obj, query, {})", pname_lit)
                    };
                    out.push_str(&format!("            const {}: bool = {};\n", pvar, expr));
                    call_args.push(pvar);
                }
                ValueType::State { res_idx } => {
                    let srp = res_type_ident(spec, &spec.resources[*res_idx].name);
                    let str_expr = if let Some(ref pe) = path_extract {
                        format!("{} orelse getParamStr(arena, json_obj, query, {})", pe, pname_lit)
                    } else {
                        format!("getParamStr(arena, json_obj, query, {})", pname_lit)
                    };
                    out.push_str(&format!(
                        "            const {}: {}State = {}State.fromDb({});\n",
                        pvar, srp, srp, str_expr
                    ));
                    call_args.push(pvar);
                }
                ValueType::Resource { name: rname, .. } => {
                    let rp = res_type_ident(spec, rname);
                    let tbl = res_sql_zig_quote(spec, rname);
                    let id_expr = if let Some(ref pe) = path_extract {
                        format!("{} orelse getParamStr(arena, json_obj, query, {})", pe, pname_lit)
                    } else {
                        format!("getParamStr(arena, json_obj, query, {})", pname_lit)
                    };
                    out.push_str(&format!(
                        "            const {}_id: []const u8 = {};\n\
                         \x20           var {}: {} = blk_p_{}: {{\n\
                         \x20               const lq = __load_conn.query(arena, \"SELECT * FROM {} WHERE \\\"id\\\" = $1\", &.{{ {}_id }}) catch {{\n\
                         \x20                   self.pg_pool.release(__load_conn);\n\
                         \x20                   req.respond(\"{{\\\"outcome\\\":\\\"ResourceUnavailable\\\"}}\", .{{ .status = .service_unavailable, .keep_alive = safe_body_keep_alive, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch return false;\n\
                         \x20                   return safe_body_keep_alive;\n\
                         \x20               }};\n\
                         \x20               if (lq.rows.len == 0) {{\n\
                         \x20                   self.pg_pool.release(__load_conn);\n\
                         \x20                   req.respond(\"{{\\\"outcome\\\":\\\"NotFound\\\"}}\", .{{ .status = .not_found, .keep_alive = safe_body_keep_alive, .extra_headers = &.{{ .{{ .name = \"content-type\", .value = \"application/json\" }}, .{{ .name = \"traceparent\", .value = tc.headerStr() }} }} }}) catch return false;\n\
                         \x20                   return safe_body_keep_alive;\n\
                         \x20               }}\n\
                         \x20               break :blk_p_{} {}.fromRow(lq.rows[0]);\n\
                         \x20           }};\n",
                        pvar, id_expr, pvar, rp, pi, tbl, pvar, pi, rp
                    ));
                    call_args.push(format!("&{}", pvar));
                }
                _ => {
                    let s_expr = if let Some(ref pe) = path_extract {
                        format!("{} orelse getParamStr(arena, json_obj, query, {})", pe, pname_lit)
                    } else {
                        format!("getParamStr(arena, json_obj, query, {})", pname_lit)
                    };
                    out.push_str(&format!("            const {}: []const u8 = {};\n", pvar, s_expr));
                    call_args.push(pvar);
                }
            }
        }
        if has_res_params {
            out.push_str("            self.pg_pool.release(__load_conn);\n");
        }

        let extra = if call_args.is_empty() {
            String::new()
        } else {
            format!(", {}", call_args.join(", "))
        };

        out.push_str(&format!(
            "            const r = self.action_{}(arena, &tc, verified_actor orelse \"\", verified_is_system, jwt_groups, idemp_key{});\n\
             \x20           const dt_us: u64 = @intCast(@max(0, @divFloor(Io.Clock.Timestamp.now(self.io, .awake).raw.nanoseconds - t0, 1000)));\n\
             \x20           const wall_t1: u64 = @truncate(@as(u96, @bitCast(Io.Clock.Timestamp.now(self.io, .real).raw.nanoseconds)));\n\
             \x20           _ = self.metrics.act_{}_us_sum.fetchAdd(dt_us, .monotonic);\n\
             \x20           if (r.outcome == .{}) _ = self.metrics.act_{}_ok.fetchAdd(1, .monotonic) else _ = self.metrics.act_{}_err.fetchAdd(1, .monotonic);\n\
             \x20           const st = r.outcome.httpStatus();\n\
             \x20           self.emitOtelSpan(tc, {}, wall_t0, wall_t1, @intFromEnum(st));\n\
             \x20           var rw: Io.Writer.Allocating = .init(arena);\n\
             \x20           rw.writer.writeAll(\"{{\\\"outcome\\\":\") catch {{}};\n\
             \x20           writeJsonStr(&rw.writer, @tagName(r.outcome)) catch {{}};\n",
            asn,
            extra,
            asn,
            ok_m,
            asn,
            asn,
            zig_str_lit(&act.name)
        ));

        if let Some(ref rt) = act.return_type {
            out.push_str(&format!(
                "            if (r.outcome == .{}) {{\n                if (r.value) |rv| {{\n                    rw.writer.writeAll(\",\\\"value\\\":\") catch {{}};\n",
                ok_m
            ));
            match rt {
                ValueType::Int => {
                    out.push_str("                    rw.writer.print(\"{d}\", .{rv}) catch {};\n")
                }
                ValueType::Bool => out.push_str(
                    "                    rw.writer.writeAll(if (rv) \"true\" else \"false\") catch {};\n",
                ),
                ValueType::State { .. } => {
                    out.push_str("                    writeJsonStr(&rw.writer, rv.asStr()) catch {};\n")
                }
                ValueType::Resource { .. } => {
                    out.push_str("                    rv.writeJson(&rw.writer) catch {};\n")
                }
                ValueType::List { .. } => {
                    out.push_str(
                        "                    rw.writer.writeByte('[') catch {};\n\
                         \x20                   for (rv, 0..) |__item, __i| {\n\
                         \x20                       if (__i > 0) rw.writer.writeByte(',') catch {};\n\
                         \x20                       __item.writeJson(&rw.writer) catch {};\n\
                         \x20                   }\n\
                         \x20                   rw.writer.writeByte(']') catch {};\n",
                    );
                }
                _ => out.push_str("                    writeJsonStr(&rw.writer, rv) catch {};\n"),
            }
            out.push_str("                }\n            }\n");
        }

        out.push_str("            rw.writer.writeByte('}') catch {};\n");
        if let Some(cridx) = cache_res_idx {
            out.push_str(&format!(
                "            if (r.outcome == .{}) self.read_cache.put({}, full_target, rw.written(), __cache_gen);\n",
                ok_m, cridx
            ));
        }
        if !invalidated_res_idxs.is_empty() {
            out.push_str(&format!("            if (r.outcome == .{}) {{\n", ok_m));
            for ri in &invalidated_res_idxs {
                out.push_str(&format!(
                    "                self.read_cache.invalidate({});\n",
                    ri
                ));
            }
            out.push_str("            }\n");
        }
        out.push_str(
            "            req.respond(rw.written(), .{ .status = st, .keep_alive = safe_body_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
             \x20           return safe_body_keep_alive;\n\
             \x20       }\n",
        );
    }

    out.push_str(
        "        req.respond(\"{\\\"error\\\":\\\"not_found\\\"}\", .{ .status = .not_found, .keep_alive = safe_early_keep_alive, .extra_headers = &.{ .{ .name = \"content-type\", .value = \"application/json\" }, .{ .name = \"traceparent\", .value = tc.headerStr() } } }) catch return false;\n\
         \x20       return safe_early_keep_alive;\n\
         \x20   }\n\n\
         \x20   fn matchPathTemplate(path: []const u8, tmpl: []const u8) bool {\n\
         \x20       var pi = std.mem.splitScalar(u8, std.mem.trim(u8, path, \"/\"), '/');\n\
         \x20       var ti = std.mem.splitScalar(u8, std.mem.trim(u8, tmpl, \"/\"), '/');\n\
         \x20       while (true) {\n\
         \x20           const ps = pi.next();\n\
         \x20           const ts = ti.next();\n\
         \x20           if (ps == null and ts == null) return true;\n\
         \x20           if (ps == null or ts == null) return false;\n\
         \x20           const t = ts.?;\n\
         \x20           if (t.len >= 2 and t[0] == '{' and t[t.len - 1] == '}') {\n\
         \x20               if (ps.?.len == 0) return false;\n\
         \x20           } else if (!std.mem.eql(u8, ps.?, t)) {\n\
         \x20               return false;\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\n\
         \x20   fn extractPathParam(arena: Allocator, path: []const u8, tmpl: []const u8, name: []const u8) ?[]const u8 {\n\
         \x20       var pi = std.mem.splitScalar(u8, std.mem.trim(u8, path, \"/\"), '/');\n\
         \x20       var ti = std.mem.splitScalar(u8, std.mem.trim(u8, tmpl, \"/\"), '/');\n\
         \x20       while (ti.next()) |t| {\n\
         \x20           const p = pi.next() orelse return null;\n\
         \x20           if (t.len >= 2 and t[0] == '{' and t[t.len - 1] == '}') {\n\
         \x20               if (std.mem.eql(u8, t[1 .. t.len - 1], name)) return percentDecode(arena, p, false);\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return null;\n\
         \x20   }\n\n\
         \x20   fn getParamStr(arena: Allocator, json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) []const u8 {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .string) return v.string;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       var it = std.mem.splitScalar(u8, query, '&');\n\
         \x20       while (it.next()) |kv| {\n\
         \x20           if (std.mem.indexOfScalar(u8, kv, '=')) |eq| {\n\
         \x20               const k = percentDecode(arena, kv[0..eq], true);\n\
         \x20               if (std.mem.eql(u8, k, name)) return percentDecode(arena, kv[eq + 1 ..], true);\n\
         \x20           }\n\
         \x20       }\n\
         \x20       return \"\";\n\
         \x20   }\n\n\
         \x20   fn getParamInt(arena: Allocator, json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) i64 {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .integer) return v.integer;\n\
         \x20               if (v == .string) return std.fmt.parseInt(i64, v.string, 10) catch 0;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const s = getParamStr(arena, null, query, name);\n\
         \x20       if (s.len == 0) return 0;\n\
         \x20       return std.fmt.parseInt(i64, s, 10) catch 0;\n\
         \x20   }\n\n\
         \x20   fn getParamBool(arena: Allocator, json_obj: ?std.json.ObjectMap, query: []const u8, name: []const u8) bool {\n\
         \x20       if (json_obj) |obj| {\n\
         \x20           if (obj.get(name)) |v| {\n\
         \x20               if (v == .bool) return v.bool;\n\
         \x20           }\n\
         \x20       }\n\
         \x20       const s = getParamStr(arena, null, query, name);\n\
         \x20       return std.mem.eql(u8, s, \"true\") or std.mem.eql(u8, s, \"1\");\n\
         \x20   }\n",
    );
}

pub fn gen_main_zig(spec: &Spec, pkg: &str) -> String {
    let has_events = !spec.events.is_empty();
    let mut out = String::new();
    out.push_str(&format!(
        "//! Compiled Zig 0.17 cloud-native server ({pkg}).\n\
         const std = @import(\"std\");\n\
         const builtin = @import(\"builtin\");\n\
         const Io = std.Io;\n\
         const net = std.Io.net;\n\
         const app = @import(\"app.zig\");\n\n\
         const DEFAULT_MAX_OPEN_CONNECTIONS: usize = 8192;\n\
         const DEFAULT_HTTP_WORKERS: usize = 64;\n\
         const READY_QUEUE_CAP: usize = 8192;\n\
         var g_open_conns: std.atomic.Value(usize) = .init(0);\n\
         var g_shutdown: std.atomic.Value(bool) = .init(false);\n\n\
         fn onSignal(_: std.posix.SIG) callconv(.c) void {{\n\
         \x20   g_shutdown.store(true, .release);\n\
         }}\n\n\
         fn watchShutdown(rt: *app.Runtime) void {{\n\
         \x20   while (!g_shutdown.load(.acquire)) {{\n\
         \x20       rt.io.sleep(Io.Duration.fromMilliseconds(100), .awake) catch break;\n\
         \x20   }}\n\
         \x20   std.log.info(\"SIGTERM/SIGINT received, draining in-flight HTTP & AMQP work...\", .{{}});\n\
         \x20   rt.beginDrain();\n\
         \x20   var waited_ms: usize = 0;\n\
         \x20   while ((rt.metrics.http_inflight.load(.acquire) > 0 or rt.metrics.events_inflight.load(.acquire) > 0) and waited_ms < 10_000) {{\n\
         \x20       rt.io.sleep(Io.Duration.fromMilliseconds(50), .awake) catch break;\n\
         \x20       waited_ms += 50;\n\
         \x20   }}\n",
        pkg = pkg
    ));
    if has_events {
        out.push_str(
            "    // Allow consumer sessions a final tick to flush pending basicAck frames.\n\
             \x20   rt.io.sleep(Io.Duration.fromMilliseconds(30), .awake) catch {};\n",
        );
    }
    out.push_str(&format!(
        "    std.process.exit(0);\n\
         }}\n\n\
         pub fn main(init: std.process.Init) !void {{\n\
         \x20   const sa = std.posix.Sigaction{{\n\
         \x20       .handler = .{{ .handler = onSignal }},\n\
         \x20       .mask = std.posix.sigemptyset(),\n\
         \x20       .flags = 0,\n\
         \x20   }};\n\
         \x20   std.posix.sigaction(std.posix.SIG.TERM, &sa, null);\n\
         \x20   std.posix.sigaction(std.posix.SIG.INT, &sa, null);\n\n\
         \x20   const gpa = init.gpa;\n\
         \x20   const io = init.io;\n\
         \x20   const env = init.environ_map;\n\n\
         \x20   const db_url = env.get(\"DATABASE_URL\") orelse \"postgres://postgres:postgres@127.0.0.1:5432/{pkg}\";\n\
         \x20   const amqp_url = env.get(\"AMQP_URL\") orelse env.get(\"RABBITMQ_URL\") orelse \"amqp://guest:guest@127.0.0.1:5672/%2f\";\n\
         \x20   const amqp_exchange = env.get(\"AMQP_EXCHANGE\") orelse \"{pkg}.events\";\n\
         \x20   const port_str = env.get(\"PORT\") orelse \"8080\";\n\
         \x20   var port = std.fmt.parseInt(u16, port_str, 10) catch 8080;\n\
         \x20   if (env.get(\"LISTEN_ADDR\")) |la| {{\n\
         \x20       if (std.mem.lastIndexOfScalar(u8, la, ':')) |c| {{\n\
         \x20           port = std.fmt.parseInt(u16, la[c + 1 ..], 10) catch port;\n\
         \x20       }}\n\
         \x20   }}\n\
         \x20   const otlp_ep = env.get(\"OTEL_EXPORTER_OTLP_ENDPOINT\");\n\
         \x20   const internal_token = env.get(\"BSPEC_INTERNAL_TOKEN\");\n\n\
         \x20   const urls = app.SystemUrls.fromEnv(env);\n\
         \x20   const oidc_cfg = app.oidc.OidcConfig.fromEnv(env);\n\n\
         \x20   var rt = app.Runtime.init(gpa, io, db_url, amqp_url, amqp_exchange, urls, oidc_cfg, otlp_ep, internal_token);\n\
         \x20   defer rt.deinit();\n",
        pkg = pkg
    ));
    if has_events {
        out.push_str(
            "    rt.setupAmqp() catch |err| {\n\
             \x20       std.log.warn(\"AMQP setup failed (will retry in background): {}\", .{err});\n\
             \x20   };\n",
        );
    }
    out.push_str(
        "\n    var bg_group: Io.Group = .init;\n\
         \x20   defer bg_group.cancel(io);\n\
         \x20   try bg_group.concurrent(io, watchShutdown, .{&rt});\n",
    );
    if has_events {
        out.push_str(
            "    const event_workers = std.fmt.parseInt(usize, env.get(\"EVENT_WORKERS\") orelse \"8\", 10) catch 8;\n\
             \x20   try bg_group.concurrent(io, app.Runtime.runOutboxRelay, .{&rt});\n\
             \x20   for (0..event_workers) |_| {\n\
             \x20       try bg_group.concurrent(io, app.Runtime.runEventWorker, .{&rt});\n\
             \x20   }\n\
             \x20   for (app.SPEC_EVENT_QUEUES, 0..) |q, qidx| {\n\
             \x20       try bg_group.concurrent(io, app.Runtime.runEventConsumer, .{ &rt, qidx, q });\n\
             \x20   }\n",
        );
    }
    out.push_str(
        "\n    const max_open_conns = std.fmt.parseInt(usize, env.get(\"MAX_OPEN_CONNECTIONS\") orelse \"8192\", 10) catch DEFAULT_MAX_OPEN_CONNECTIONS;\n\
         \x20   const http_workers = std.fmt.parseInt(usize, env.get(\"HTTP_WORKERS\") orelse \"64\", 10) catch DEFAULT_HTTP_WORKERS;\n\
         \x20   const listen_addr = net.IpAddress{ .ip4 = net.Ip4Address.unspecified(port) };\n\
         \x20   var server = try listen_addr.listen(io, .{ .reuse_address = true, .kernel_backlog = 4096 });\n\
         \x20   defer server.deinit(io);\n\
         \x20   std.log.info(\"{s} listening on 0.0.0.0:{d} (reactor=epoll, max_conns={d}, workers={d})\", .{ app.SERVICE_NAME, port, max_open_conns, http_workers });\n\n\
         \x20   if (comptime builtin.os.tag == .linux) {\n\
         \x20       const linux = std.os.linux;\n\
         \x20       const ep_raw = linux.epoll_create1(linux.EPOLL.CLOEXEC);\n\
         \x20       const ep_fd: i32 = @intCast(ep_raw);\n\
         \x20       if (ep_fd < 0) return error.SystemResources;\n\
         \x20       defer _ = linux.close(ep_fd);\n\n\
         \x20       var ready_buf: [READY_QUEUE_CAP]i32 = undefined;\n\
         \x20       var ready_q: Io.Queue(i32) = .init(&ready_buf);\n\n\
         \x20       // Start bounded blocking worker pool (1:1 with PgPool) + epoll reactor loop.\n\
         \x20       for (0..http_workers) |_| {\n\
         \x20           try bg_group.concurrent(io, runHttpWorker, .{ &rt, ep_fd, &ready_q });\n\
         \x20       }\n\
         \x20       try bg_group.concurrent(io, runEpollReactor, .{ &rt, ep_fd, &ready_q });\n\n\
         \x20       while (!rt.draining.load(.acquire)) {\n\
         \x20           const stream = server.accept(io) catch continue;\n\
         \x20           const prev = g_open_conns.fetchAdd(1, .monotonic);\n\
         \x20           if (prev >= max_open_conns) {\n\
         \x20               _ = g_open_conns.fetchSub(1, .monotonic);\n\
         \x20               stream.close(io);\n\
         \x20               continue;\n\
         \x20           }\n\
         \x20           const fd: i32 = stream.socket.handle;\n\
         \x20           app.setSocketTimeoutMs(fd, 30_000);\n\
         \x20           var ev = linux.epoll_event{\n\
         \x20               .events = linux.EPOLL.IN | linux.EPOLL.RDHUP | linux.EPOLL.ONESHOT,\n\
         \x20               .data = .{ .fd = fd },\n\
         \x20           };\n\
         \x20           const add_rc: isize = @bitCast(linux.epoll_ctl(ep_fd, linux.EPOLL.CTL_ADD, fd, &ev));\n\
         \x20           if (add_rc < 0) {\n\
         \x20               _ = g_open_conns.fetchSub(1, .monotonic);\n\
         \x20               _ = linux.close(fd);\n\
         \x20           }\n\
         \x20       }\n\
         \x20   } else {\n\
         \x20       while (!rt.draining.load(.acquire)) {\n\
         \x20           const stream = server.accept(io) catch continue;\n\
         \x20           const prev = g_open_conns.fetchAdd(1, .monotonic);\n\
         \x20           if (prev >= max_open_conns) {\n\
         \x20               _ = g_open_conns.fetchSub(1, .monotonic);\n\
         \x20               stream.close(io);\n\
         \x20               continue;\n\
         \x20           }\n\
         \x20           bg_group.concurrent(io, handleConn, .{ &rt, stream }) catch {\n\
         \x20               _ = g_open_conns.fetchSub(1, .monotonic);\n\
         \x20               stream.close(io);\n\
         \x20           };\n\
         \x20       }\n\
         \x20   }\n\
         }\n\n\
         fn closeClientFd(ep_fd: i32, fd: i32) void {\n\
         \x20   const linux = std.os.linux;\n\
         \x20   _ = linux.epoll_ctl(ep_fd, linux.EPOLL.CTL_DEL, fd, null);\n\
         \x20   _ = linux.close(fd);\n\
         \x20   _ = g_open_conns.fetchSub(1, .monotonic);\n\
         }\n\n\
         fn runEpollReactor(rt: *app.Runtime, ep_fd: i32, ready_q: *Io.Queue(i32)) void {\n\
         \x20   const linux = std.os.linux;\n\
         \x20   var events: [256]linux.epoll_event = undefined;\n\
         \x20   while (!rt.draining.load(.acquire)) {\n\
         \x20       const n_raw: isize = @bitCast(linux.epoll_wait(ep_fd, &events, events.len, 100));\n\
         \x20       if (n_raw <= 0) continue;\n\
         \x20       const n: usize = @intCast(n_raw);\n\
         \x20       for (events[0..n]) |ev| {\n\
         \x20           const fd = ev.data.fd;\n\
         \x20           if ((ev.events & (linux.EPOLL.ERR | linux.EPOLL.HUP)) != 0 and (ev.events & linux.EPOLL.IN) == 0) {\n\
         \x20               closeClientFd(ep_fd, fd);\n\
         \x20               continue;\n\
         \x20           }\n\
         \x20           const put_n = ready_q.putUncancelable(rt.io, &.{fd}, 0) catch 0;\n\
         \x20           if (put_n == 0) {\n\
         \x20               // Queue full under extreme overload: fail fast so client retries.\n\
         \x20               closeClientFd(ep_fd, fd);\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\
         }\n\n\
         fn runHttpWorker(rt: *app.Runtime, ep_fd: i32, ready_q: *Io.Queue(i32)) void {\n\
         \x20   const linux = std.os.linux;\n\
         \x20   var read_buf: [8192]u8 = undefined;\n\
         \x20   var write_buf: [8192]u8 = undefined;\n\
         \x20   while (!rt.draining.load(.acquire)) {\n\
         \x20       const fd = ready_q.getOne(rt.io) catch break;\n\
         \x20       const stream = net.Stream{ .socket = .{ .handle = fd, .address = .{ .ip4 = net.Ip4Address.unspecified(0) } } };\n\
         \x20       var sr = stream.reader(rt.io, &read_buf);\n\
         \x20       var sw = stream.writer(rt.io, &write_buf);\n\
         \x20       var http_srv = std.http.Server.init(&sr.interface, &sw.interface);\n\
         \x20       var keep_alive = false;\n\
         \x20       while (!rt.draining.load(.acquire)) {\n\
         \x20           var req = http_srv.receiveHead() catch {\n\
         \x20               keep_alive = false;\n\
         \x20               break;\n\
         \x20           };\n\
         \x20           keep_alive = rt.handleHttp(&req);\n\
         \x20           if (!keep_alive) break;\n\
         \x20           // Only stay on this worker if another pipelined request is already buffered.\n\
         \x20           if (sr.interface.bufferedLen() == 0) break;\n\
         \x20       }\n\
         \x20       if (keep_alive and !rt.draining.load(.acquire)) {\n\
         \x20           var ev = linux.epoll_event{\n\
         \x20               .events = linux.EPOLL.IN | linux.EPOLL.RDHUP | linux.EPOLL.ONESHOT,\n\
         \x20               .data = .{ .fd = fd },\n\
         \x20           };\n\
         \x20           const mod_rc: isize = @bitCast(linux.epoll_ctl(ep_fd, linux.EPOLL.CTL_MOD, fd, &ev));\n\
         \x20           if (mod_rc < 0) closeClientFd(ep_fd, fd);\n\
         \x20       } else {\n\
         \x20           closeClientFd(ep_fd, fd);\n\
         \x20       }\n\
         \x20   }\n\
         }\n\n\
         fn handleConn(rt: *app.Runtime, stream: net.Stream) void {\n\
         \x20   defer _ = g_open_conns.fetchSub(1, .monotonic);\n\
         \x20   defer stream.close(rt.io);\n\
         \x20   app.setSocketTimeoutMs(stream.socket.handle, 30_000);\n\
         \x20   var read_buf: [8192]u8 = undefined;\n\
         \x20   var write_buf: [8192]u8 = undefined;\n\
         \x20   var sr = stream.reader(rt.io, &read_buf);\n\
         \x20   var sw = stream.writer(rt.io, &write_buf);\n\
         \x20   var http_srv = std.http.Server.init(&sr.interface, &sw.interface);\n\
         \x20   while (!rt.draining.load(.acquire)) {\n\
         \x20       var req = http_srv.receiveHead() catch break;\n\
         \x20       if (!rt.handleHttp(&req)) break;\n\
         \x20   }\n\
         }\n",
    );
    out
}
