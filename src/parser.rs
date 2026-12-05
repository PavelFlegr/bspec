use crate::ast::*;
use crate::lexer::{Lexer, Token, TokenKind};

/// Deepest allowed nesting of expressions/blocks. Deeper input would overflow the stack
/// in this recursive-descent parser and in the recursive checkers that run after it.
const MAX_NESTING_DEPTH: usize = 200;

pub fn parse_into_spec(filename: &str, src: &str, spec: &mut Spec) -> Result<(), String> {
    let file_idx = spec.source_files.len();
    spec.source_files.push(filename.to_string());
    let mut p = Parser::new(filename, src, file_idx, spec);
    p.parse()
}

/// Checks that `src` is exactly one expression (used to validate UI-edited rule bodies).
/// Braces mirror how the fragment is rendered, so e.g. an unterminated comment is caught.
pub fn check_expr_fragment(src: &str) -> Result<(), String> {
    let wrapped = format!("{{\n{}\n}}", src);
    let mut scratch = Spec::default();
    let mut p = Parser::new("expression", &wrapped, 0, &mut scratch);
    p.expect(&TokenKind::LBrace)?;
    p.parse_expr()?;
    p.expect(&TokenKind::RBrace)?;
    p.expect(&TokenKind::Eof)
}

/// Checks that `src` is exactly the statements of one `{ ... }` block (UI-edited flow bodies).
pub fn check_stmts_fragment(src: &str) -> Result<(), String> {
    let wrapped = format!("{{\n{}\n}}", src);
    let mut scratch = Spec::default();
    let mut p = Parser::new("flow", &wrapped, 0, &mut scratch);
    p.parse_stmt_block()?;
    p.expect(&TokenKind::Eof)
}

struct Parser<'a, 's> {
    filename: &'a str,
    lex: Lexer<'a>,
    cur: Token,
    spec: &'s mut Spec,
    current_layer: usize,
    /// Whether this file has had a `layer` line yet.
    seen_layer_line: bool,
    current_system: Option<usize>,
    nesting_depth: usize,
}

impl<'a, 's> Parser<'a, 's> {
    fn new(filename: &'a str, src: &'a str, file_idx: usize, spec: &'s mut Spec) -> Self {
        let mut lex = Lexer::new(src, file_idx);
        let cur = lex.next_token();
        Self {
            filename,
            lex,
            cur,
            spec,
            current_layer: 0,
            seen_layer_line: false,
            current_system: None,
            nesting_depth: 0,
        }
    }

    /// Declarations made before this file's first `layer` line belong to the implicit
    /// `default` layer. `resolve_layers` rejects that layer when explicit layers also exist,
    /// so such declarations can never be silently dropped from verification.
    fn ensure_default_layer(&mut self) {
        if self.seen_layer_line {
            return;
        }
        self.current_layer = match self.spec.layers.iter().position(|l| l.is_implicit) {
            Some(idx) => idx,
            None => {
                self.spec.layers.push(LayerDecl {
                    name: "default".to_string(),
                    parent_name: None,
                    parent_idx: None,
                    loc: self.cur.loc,
                    is_implicit: true,
                });
                self.spec.layers.len() - 1
            }
        };
    }

    fn err(&self, loc: SrcLoc, msg: impl Into<String>) -> String {
        // A malformed token makes whatever the parser expected fail; report the lexer's reason.
        if let TokenKind::Error(lex_msg) = &self.cur.kind {
            return format!(
                "{}:{}:{}: lex error: {}",
                self.filename, self.cur.loc.line, self.cur.loc.col, lex_msg
            );
        }
        format!(
            "{}:{}:{}: parse error: {}",
            self.filename,
            loc.line,
            loc.col,
            msg.into()
        )
    }

    /// Runs `parse` one nesting level deeper, failing cleanly instead of overflowing the stack.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        self.deepen()?;
        let result = parse(self);
        self.nesting_depth -= 1;
        result
    }

    /// Counts one more nesting level. Errors abort the whole parse, so callers only
    /// need to restore the depth on success.
    fn deepen(&mut self) -> Result<(), String> {
        if self.nesting_depth >= MAX_NESTING_DEPTH {
            return Err(self.err(
                self.cur.loc,
                format!("nesting too deep (limit {})", MAX_NESTING_DEPTH),
            ));
        }
        self.nesting_depth += 1;
        Ok(())
    }

    fn advance(&mut self) -> Token {
        let prev = std::mem::replace(&mut self.cur, self.lex.next_token());
        prev
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if &self.cur.kind == kind {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind) -> Result<(), String> {
        if &self.cur.kind == kind {
            self.advance();
            Ok(())
        } else {
            Err(self.err(
                self.cur.loc,
                format!("expected {:?}, got {:?}", kind, self.cur.kind),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        let loc = self.cur.loc;
        match self.cur.kind.clone() {
            TokenKind::Ident(s) => {
                self.advance();
                Ok(s)
            }
            other => Err(self.err(loc, format!("expected identifier, got {:?}", other))),
        }
    }

    fn expect_field_name(&mut self) -> Result<String, String> {
        if self.eat(&TokenKind::State) {
            return Ok("state".to_string());
        }
        self.expect_ident()
    }

    fn expect_string(&mut self) -> Result<String, String> {
        let loc = self.cur.loc;
        match self.cur.kind.clone() {
            TokenKind::Str(s) => {
                self.advance();
                Ok(s)
            }
            other => Err(self.err(loc, format!("expected string literal, got {:?}", other))),
        }
    }

    fn expect_type(&mut self) -> Result<ValueType, String> {
        let is_ref = self.eat(&TokenKind::Ref);
        let name = self.expect_ident()?;
        if !is_ref && name == "int" {
            Ok(ValueType::Int)
        } else if !is_ref && name == "bool" {
            Ok(ValueType::Bool)
        } else if !is_ref && (name == "key" || name == "string") {
            Ok(ValueType::Key)
        } else if name == "Actor" {
            Ok(ValueType::Actor)
        } else if !is_ref && name == "list" && self.eat(&TokenKind::Lt) {
            let elem = self.expect_ident()?;
            self.expect(&TokenKind::Gt)?;
            Ok(ValueType::List {
                name: elem,
                res_idx: None,
            })
        } else {
            Ok(ValueType::Resource {
                name,
                res_idx: None,
            })
        }
    }

    fn parse(&mut self) -> Result<(), String> {
        while self.cur.kind != TokenKind::Eof {
            match self.cur.kind {
                TokenKind::Subsystem => self.parse_subsystem()?,
                TokenKind::System => {
                    self.ensure_default_layer();
                    self.parse_system()?;
                }
                TokenKind::Import => {
                    self.advance();
                    let path = self.expect_string()?;
                    self.spec.imports.push(path);
                }
                TokenKind::Layer => self.parse_layer()?,
                TokenKind::Refine => {
                    self.ensure_default_layer();
                    self.parse_refine()?;
                }
                TokenKind::Delegate => {
                    self.ensure_default_layer();
                    let d = self.parse_delegate()?;
                    self.spec.delegates.push(d);
                }
                TokenKind::Group => {
                    self.ensure_default_layer();
                    let g = self.parse_group()?;
                    self.spec.groups.push(g);
                }
                TokenKind::Ident(ref s) if s == "policy" => {
                    self.ensure_default_layer();
                    let p = self.parse_policy()?;
                    self.spec.policies.push(p);
                }
                TokenKind::Resource => {
                    self.ensure_default_layer();
                    let r = self.parse_resource()?;
                    self.spec.resources.push(r);
                }
                TokenKind::Relation => {
                    self.ensure_default_layer();
                    let r = self.parse_relation()?;
                    self.spec.relations.push(r);
                }
                TokenKind::Rule => {
                    self.ensure_default_layer();
                    let r = self.parse_rule()?;
                    self.spec.rules.push(r);
                }
                TokenKind::Liveness => {
                    self.ensure_default_layer();
                    let lv = self.parse_liveness()?;
                    self.spec.liveness.push(lv);
                }
                TokenKind::Permission => {
                    self.ensure_default_layer();
                    let p = self.parse_permission()?;
                    self.spec.permissions.push(p);
                }
                TokenKind::Idempotent => {
                    self.ensure_default_layer();
                    self.advance();
                    let ikey = self.parse_optional_idem_key()?;
                    if self.cur.kind == TokenKind::Action {
                        let mut a = self.parse_action()?;
                        if a.idempotent {
                            return Err(self.err(a.loc, "duplicate 'idempotent' clause"));
                        }
                        a.idempotent = true;
                        a.idempotency_key = ikey;
                        self.spec.actions.push(a);
                    } else if self.cur.kind == TokenKind::Event {
                        let mut e = self.parse_event()?;
                        if e.idempotent {
                            return Err(self.err(e.loc, "duplicate 'idempotent' clause"));
                        }
                        e.idempotent = true;
                        e.idempotency_key = ikey;
                        self.spec.events.push(e);
                    } else {
                        return Err(self.err(self.cur.loc, "expected 'action' or 'event' after 'idempotent'"));
                    }
                }
                TokenKind::Action => {
                    self.ensure_default_layer();
                    let a = self.parse_action()?;
                    self.spec.actions.push(a);
                }
                TokenKind::Event => {
                    self.ensure_default_layer();
                    let e = self.parse_event()?;
                    self.spec.events.push(e);
                }
                TokenKind::Fn => {
                    self.ensure_default_layer();
                    let f = self.parse_fn()?;
                    self.spec.functions.push(f);
                }
                _ => {
                    return Err(self.err(
                        self.cur.loc,
                        format!("unexpected top-level token {:?}", self.cur.kind),
                    ));
                }
            }
        }
        Ok(())
    }

    fn parse_system(&mut self) -> Result<(), String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::System)?;
        let name = self.expect_ident()?;
        let mut groups = Vec::new();
        if self.eat(&TokenKind::In) {
            loop {
                groups.push(self.expect_ident()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        // Each layer gets its own entry for a system so that group memberships added in one
        // layer (`system Pay in Ops`) never leak into the views of its ancestors or siblings;
        // `resolve_layers` merges the entries visible in the verified chain.
        let current_layer = self.current_layer;
        if let Some(idx) = self
            .spec
            .systems
            .iter()
            .position(|s| s.name == name && s.layer_idx == current_layer)
        {
            self.current_system = Some(idx);
            for g in groups {
                if !self.spec.systems[idx].groups.contains(&g) {
                    self.spec.systems[idx].groups.push(g);
                }
            }
        } else {
            let idx = self.spec.systems.len();
            self.spec.systems.push(SystemDecl {
                name,
                loc,
                layer_idx: self.current_layer,
                groups,
                group_idxs: Vec::new(),
                redeclared_at: Vec::new(),
            });
            self.current_system = Some(idx);
        }
        Ok(())
    }

    fn parse_qualified_name(&mut self) -> Result<String, String> {
        let first = self.expect_ident()?;
        if self.eat(&TokenKind::Dot) {
            let second = self.expect_ident()?;
            Ok(format!("{}.{}", first, second))
        } else {
            Ok(first)
        }
    }

    fn parse_optional_timeout_ms(&mut self) -> Result<Option<u64>, String> {
        if !self.eat(&TokenKind::TimeoutKw) {
            return Ok(None);
        }
        let loc = self.cur.loc;
        let n = match self.cur.kind {
            TokenKind::Int(v) => {
                self.advance();
                v
            }
            ref other => {
                return Err(self.err(loc, format!("expected non-negative integer after 'timeout', got {:?}", other)));
            }
        };
        // Optional unit suffix: `ms` (default) or `s`
        let mult = match &self.cur.kind {
            TokenKind::Ident(u) if u == "ms" => {
                self.advance();
                1
            }
            TokenKind::Ident(u) if u == "s" => {
                self.advance();
                1000
            }
            _ => 1,
        };
        // Keep timeouts within i64 so latency budgets can be summed and compared safely.
        match n.checked_mul(mult).filter(|&ms| ms <= i64::MAX as u64) {
            Some(ms) => Ok(Some(ms)),
            None => Err(self.err(loc, "timeout is out of range")),
        }
    }

    fn parse_call_modifiers(&mut self, initial_best_effort: bool) -> Result<(u32, bool), String> {
        let mut retries: Option<u32> = None;
        let mut best_effort = initial_best_effort;
        loop {
            if self.cur.kind == TokenKind::Retries {
                let rloc = self.cur.loc;
                if retries.is_some() {
                    return Err(self.err(rloc, "duplicate 'retries' clause"));
                }
                retries = Some(self.parse_optional_retries()?);
            } else if self.eat(&TokenKind::BestEffort) {
                best_effort = true;
            } else {
                break;
            }
        }
        Ok((retries.unwrap_or(0), best_effort))
    }

    fn parse_call_handlers(&mut self) -> Result<Vec<CallHandler>, String> {
        if !self.eat(&TokenKind::LBrace) {
            return Ok(Vec::new());
        }
        let mut handlers = Vec::new();
        while !self.eat(&TokenKind::RBrace) {
            if self.cur.kind == TokenKind::Eof {
                return Err(self.err(self.cur.loc, "unterminated call handler block"));
            }
            let hloc = self.cur.loc;
            self.expect(&TokenKind::On)?;
            let cat_name = self.expect_ident()?;
            let category = ErrorCategory::from_name(&cat_name);
            let body = if self.cur.kind == TokenKind::LBrace {
                self.parse_stmt_block()?
            } else {
                Vec::new()
            };
            handlers.push(CallHandler { loc: hloc, category, body });
        }
        Ok(handlers)
    }

    fn parse_optional_retries(&mut self) -> Result<u32, String> {
        if !self.eat(&TokenKind::Retries) {
            return Ok(0);
        }
        let loc = self.cur.loc;
        match self.cur.kind {
            TokenKind::Int(v) => match u32::try_from(v) {
                Ok(retries) => {
                    self.advance();
                    Ok(retries)
                }
                Err(_) => Err(self.err(loc, format!("retries count {} is out of range (max {})", v, u32::MAX))),
            },
            ref other => Err(self.err(loc, format!("expected non-negative integer after 'retries', got {:?}", other))),
        }
    }

    fn parse_optional_distributed_lock(&mut self, default_name: &str) -> Result<Option<String>, String> {
        if !self.eat(&TokenKind::Serialized) {
            return Ok(None);
        }
        // Optional `by("lock_name")` or `("lock_name")` or `(lock_name)`
        if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "by") {
            self.advance();
        }
        if self.eat(&TokenKind::LParen) {
            let lname = match self.cur.kind.clone() {
                TokenKind::Str(s) => {
                    self.advance();
                    s
                }
                TokenKind::Ident(s) => {
                    self.advance();
                    s
                }
                other => {
                    return Err(self.err(self.cur.loc, format!("expected lock name string or identifier, got {:?}", other)));
                }
            };
            self.expect(&TokenKind::RParen)?;
            Ok(Some(lname))
        } else {
            Ok(Some(format!("self:{}", default_name)))
        }
    }

    fn parse_optional_idem_key(&mut self) -> Result<Option<String>, String> {
        if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "by" || s == "key") {
            self.advance();
            self.expect(&TokenKind::LParen)?;
            let k = self.expect_ident()?;
            self.expect(&TokenKind::RParen)?;
            Ok(Some(k))
        } else if self.eat(&TokenKind::LParen) {
            let k = self.expect_ident()?;
            self.expect(&TokenKind::RParen)?;
            Ok(Some(k))
        } else {
            Ok(None)
        }
    }

    fn parse_optional_calls(&mut self) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::Calls) {
            loop {
                out.push(self.parse_qualified_name()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        Ok(out)
    }

    fn parse_http_clause(
        &mut self,
        http_method: &mut Option<String>,
        http_path: &mut Option<String>,
    ) -> Result<(), String> {
        let hloc = self.cur.loc;
        self.advance(); // consume `http`
        if http_method.is_some() {
            return Err(self.err(hloc, "duplicate 'http' clause"));
        }
        let mloc = self.cur.loc;
        let method = match self.cur.kind.clone() {
            TokenKind::Delete => {
                self.advance();
                "DELETE".to_string()
            }
            TokenKind::Ident(s) => {
                self.advance();
                s.to_ascii_uppercase()
            }
            other => {
                return Err(self.err(mloc, format!("expected HTTP method, got {:?}", other)));
            }
        };
        let ploc = self.cur.loc;
        let path = match self.cur.kind.clone() {
            TokenKind::Str(v) => {
                self.advance();
                v
            }
            other => {
                return Err(self.err(ploc, format!("expected string HTTP path, got {:?}", other)));
            }
        };
        *http_method = Some(method);
        *http_path = Some(path);
        Ok(())
    }

    /// `subsystem X`, and the `layer` line right after it, if any: the layer it names the
    /// subsystem of. Recorded here because only the token order says which layer that is.
    fn parse_subsystem(&mut self) -> Result<(), String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Subsystem)?;
        let name = self.expect_ident()?;
        let layer_idx = if self.cur.kind == TokenKind::Layer {
            self.parse_layer()?;
            Some(self.current_layer)
        } else {
            None
        };
        self.spec.subsystems.push(SubsystemDecl { name, loc, layer_idx });
        Ok(())
    }

    fn parse_layer(&mut self) -> Result<(), String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Layer)?;
        let name = self.expect_ident()?;
        let parent_name = if self.eat(&TokenKind::Refines) {
            Some(self.expect_ident()?)
        } else {
            None
        };
        self.seen_layer_line = true;
        // A `system` line owns the unqualified actions and events after it only up to the
        // next `layer` line; otherwise a system of one layer would claim declarations of a
        // sibling (or reopened ancestor) layer and drag itself into that layer's view.
        self.current_system = None;
        if let Some(idx) = self.spec.layers.iter().position(|l| l.name == name) {
            // Reopening a layer: `refines` may be added or repeated, but never changed.
            let existing = &self.spec.layers[idx];
            if let (Some(old), Some(new)) = (&existing.parent_name, &parent_name) {
                if old != new {
                    return Err(self.err(
                        loc,
                        format!(
                            "layer '{}' is reopened with `refines {}` but was declared with `refines {}`",
                            name, new, old
                        ),
                    ));
                }
            }
            self.current_layer = idx;
            if parent_name.is_some() {
                self.spec.layers[idx].parent_name = parent_name;
            }
            // An explicit `layer default` after declarations outside any layer names the layer
            // those declarations went to; it is a declared layer from now on, so it must not be
            // rejected as "declaration outside any `layer`" (it is part of every view below it).
            let layer = &mut self.spec.layers[idx];
            if layer.is_implicit {
                layer.is_implicit = false;
                layer.loc = loc;
            }
        } else {
            self.current_layer = self.spec.layers.len();
            self.spec.layers.push(LayerDecl {
                name,
                parent_name,
                parent_idx: None,
                loc,
                is_implicit: false,
            });
        }
        Ok(())
    }

    fn parse_refine(&mut self) -> Result<(), String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Refine)?;
        if self.eat(&TokenKind::Resource) {
            let name = self.expect_ident()?;
            self.expect(&TokenKind::LBrace)?;
            let mut added_states = Vec::new();
            let mut state_maps = Vec::new();
            let mut added_fields = Vec::new();
            let mut added_indexes = Vec::new();
            while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
                if self.eat(&TokenKind::States) {
                    self.expect(&TokenKind::LBrace)?;
                    loop {
                        added_states.push(self.expect_ident()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace)?;
                } else if self.eat(&TokenKind::Map) {
                    let mloc = self.cur.loc;
                    self.eat(&TokenKind::State);
                    let child_state = self.expect_ident()?;
                    self.expect(&TokenKind::Arrow)?;
                    let parent_state = self.expect_ident()?;
                    state_maps.push(StateMapEntry {
                        child_state,
                        parent_state,
                        loc: mloc,
                    });
                } else if self.cur.kind == TokenKind::Index || self.cur.kind == TokenKind::Unique {
                    added_indexes.push(self.parse_index_decl()?);
                } else {
                    let floc = self.cur.loc;
                    let fname = self.expect_ident()?;
                    self.expect(&TokenKind::Colon)?;
                    let is_pii = self.eat(&TokenKind::Pii);
                    let ty = self.expect_type()?;
                    added_fields.push(FieldDecl {
                        name: fname,
                        loc: floc,
                        ty,
                        is_pii,
                    });
                }
            }
            self.expect(&TokenKind::RBrace)?;
            self.spec.refine_resources.push(RefineResourceDecl {
                name,
                loc,
                added_states,
                state_maps,
                added_fields,
                added_indexes,
                layer_idx: self.current_layer,
            });
            Ok(())
        } else if self.eat(&TokenKind::Action) {
            let name = self.parse_qualified_name()?;
            let mut idempotent = false;
            let mut idempotency_key = None;
            let mut distributed_lock = None;
            let mut best_effort = false;
            let mut timeout_ms = None;
            let mut http_method = None;
            let mut http_path = None;
            let mut declared_faults = Vec::new();
            let mut calls = Vec::new();
            loop {
                if self.cur.kind == TokenKind::Idempotent {
                    let iloc = self.cur.loc;
                    self.advance();
                    if idempotent {
                        return Err(self.err(iloc, "duplicate 'idempotent' clause"));
                    }
                    idempotent = true;
                    idempotency_key = self.parse_optional_idem_key()?;
                } else if self.cur.kind == TokenKind::Serialized {
                    let sloc = self.cur.loc;
                    if distributed_lock.is_some() {
                        return Err(self.err(sloc, "duplicate 'serialized' clause"));
                    }
                    distributed_lock = self.parse_optional_distributed_lock(&name)?;
                } else if self.eat(&TokenKind::BestEffort) {
                    best_effort = true;
                } else if self.cur.kind == TokenKind::TimeoutKw {
                    let tloc = self.cur.loc;
                    if timeout_ms.is_some() {
                        return Err(self.err(tloc, "duplicate 'timeout' clause"));
                    }
                    timeout_ms = self.parse_optional_timeout_ms()?;
                } else if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "http") {
                    self.parse_http_clause(&mut http_method, &mut http_path)?;
                } else if self.cur.kind == TokenKind::Faults {
                    declared_faults.extend(self.parse_optional_faults()?);
                } else if self.cur.kind == TokenKind::Calls {
                    calls.extend(self.parse_optional_calls()?);
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::LBrace)?;
            let branches = self.parse_action_branches()?;
            self.expect(&TokenKind::RBrace)?;
            self.spec.refine_actions.push(RefineActionDecl {
                name,
                loc,
                idempotent,
                idempotency_key,
                distributed_lock,
                best_effort,
                timeout_ms,
                http_method,
                http_path,
                declared_faults,
                calls,
                branches,
                layer_idx: self.current_layer,
            });
            Ok(())
        } else {
            Err(self.err(
                self.cur.loc,
                "expected 'resource' or 'action' after 'refine'",
            ))
        }
    }

    fn parse_delegate(&mut self) -> Result<DelegateDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Delegate)?;
        self.expect(&TokenKind::To)?;
        let target_layer_name = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let mut items = Vec::new();
        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            let iloc = self.cur.loc;
            if self.eat(&TokenKind::Action) {
                let action_name = self.parse_qualified_name()?;
                self.expect(&TokenKind::LBrace)?;
                let mut categories = Vec::new();
                loop {
                    let cname = self.expect_ident()?;
                    categories.push(ErrorCategory::from_name(&cname));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                items.push(DelegateItem::ActionCategories {
                    action_name,
                    categories,
                    loc: iloc,
                });
            } else if self.eat(&TokenKind::Event) {
                let event_name = self.parse_qualified_name()?;
                items.push(DelegateItem::Event {
                    event_name,
                    loc: iloc,
                });
            } else if self.eat(&TokenKind::State) {
                let res_name = self.expect_ident()?;
                self.expect(&TokenKind::Dot)?;
                let state_name = self.expect_ident()?;
                items.push(DelegateItem::State {
                    res_name,
                    state_name,
                    loc: iloc,
                });
            } else {
                return Err(self.err(
                    iloc,
                    "expected 'action', 'event', or 'state' inside delegate block",
                ));
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(DelegateDecl {
            from_layer: self.current_layer,
            target_layer_name,
            target_layer_idx: None,
            loc,
            items,
        })
    }

    fn parse_group(&mut self) -> Result<GroupDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Group)?;
        let name = self.expect_ident()?;
        let mut parents = Vec::new();
        if self.eat(&TokenKind::In) {
            loop {
                parents.push(self.expect_ident()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        Ok(GroupDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            parents,
        })
    }

    fn parse_policy(&mut self) -> Result<PolicyDecl, String> {
        let loc = self.cur.loc;
        self.advance(); // consume contextual "policy"
        let res_name = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let mut rules = Vec::new();
        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            let rloc = self.cur.loc;
            let verb = self.expect_ident()?;
            if verb != "mutate" {
                return Err(self.err(rloc, format!("expected 'mutate' in policy block, got '{}'", verb)));
            }
            let field = if self.eat(&TokenKind::Star) {
                "*".to_string()
            } else {
                self.expect_field_name()?
            };
            self.expect(&TokenKind::If)?;
            let cond = self.parse_expr()?;
            rules.push(PolicyRule {
                loc: rloc,
                field,
                cond,
            });
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(PolicyDecl {
            loc,
            layer_idx: self.current_layer,
            res_name,
            res_idx: None,
            rules,
        })
    }

    fn parse_index_decl(&mut self) -> Result<IndexDecl, String> {
        let loc = self.cur.loc;
        let is_unique = self.eat(&TokenKind::Unique);
        self.expect(&TokenKind::Index)?;
        self.expect(&TokenKind::LParen)?;
        let mut columns = Vec::new();
        if self.cur.kind != TokenKind::RParen {
            loop {
                columns.push(self.expect_field_name()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok(IndexDecl {
            is_unique,
            columns,
            loc,
        })
    }

    fn parse_resource(&mut self) -> Result<ResourceDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Resource)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let mut states = Vec::new();
        let mut initial_state = None;
        let mut fields = Vec::new();
        let mut indexes = Vec::new();

        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            if self.eat(&TokenKind::States) {
                self.expect(&TokenKind::LBrace)?;
                loop {
                    states.push(self.expect_ident()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace)?;
            } else if self.cur.kind == TokenKind::Initial {
                let iloc = self.cur.loc;
                self.advance();
                if initial_state.is_some() {
                    return Err(self.err(iloc, "duplicate 'initial' clause"));
                }
                initial_state = Some(self.expect_ident()?);
            } else if self.cur.kind == TokenKind::Index || self.cur.kind == TokenKind::Unique {
                indexes.push(self.parse_index_decl()?);
            } else {
                let floc = self.cur.loc;
                let fname = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let is_pii = self.eat(&TokenKind::Pii);
                let ty = self.expect_type()?;
                fields.push(FieldDecl {
                    name: fname,
                    loc: floc,
                    ty,
                    is_pii,
                });
            }
        }
        self.expect(&TokenKind::RBrace)?;
        let n_states = states.len();
        Ok(ResourceDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            states,
            state_layer: vec![self.current_layer; n_states],
            state_parent_map: vec![None; n_states],
            initial_state,
            initial_state_idx: None,
            fields,
            indexes,
            refined_at: Vec::new(),
        })
    }

    fn parse_relation(&mut self) -> Result<RelationDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Relation)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::LParen)?;
        let left_type = self.expect_type()?;
        self.expect(&TokenKind::Comma)?;
        let right_type = self.expect_type()?;
        self.expect(&TokenKind::RParen)?;
        Ok(RelationDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            left_type,
            right_type,
        })
    }

    fn parse_rule(&mut self) -> Result<RuleDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Rule)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let body = self.parse_expr()?;
        self.expect(&TokenKind::RBrace)?;
        Ok(RuleDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            body,
        })
    }

    fn parse_liveness(&mut self) -> Result<LivenessDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Liveness)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::LBrace)?;
        let res_name = self.expect_ident()?;
        self.expect(&TokenKind::Colon)?;
        let from_state = self.expect_ident()?;
        self.expect(&TokenKind::LeadsTo)?;
        let mut target_states = Vec::new();
        loop {
            target_states.push(self.expect_ident()?);
            if !self.eat(&TokenKind::Pipe) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(LivenessDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            res_name,
            res_idx: None,
            from_state,
            from_state_idx: None,
            target_states,
            target_state_idxs: Vec::new(),
        })
    }

    fn parse_permission(&mut self) -> Result<PermissionDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Permission)?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::On)?;
        let action_name = self.parse_qualified_name()?;
        self.expect(&TokenKind::LParen)?;
        let mut param_names = Vec::new();
        if self.cur.kind != TokenKind::RParen {
            loop {
                param_names.push(self.expect_ident()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        self.expect(&TokenKind::LBrace)?;
        let body = self.parse_expr()?;
        self.expect(&TokenKind::RBrace)?;
        Ok(PermissionDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            action_name,
            action_idx: None,
            param_names,
            body,
        })
    }

    fn parse_params(&mut self) -> Result<Vec<ParamDecl>, String> {
        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        if self.cur.kind != TokenKind::RParen {
            loop {
                let loc = self.cur.loc;
                let name = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let ty = self.expect_type()?;
                params.push(ParamDecl { name, loc, ty });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok(params)
    }

    fn parse_optional_faults(&mut self) -> Result<Vec<String>, String> {
        let mut faults = Vec::new();
        if self.eat(&TokenKind::Faults) {
            self.expect(&TokenKind::LBrace)?;
            if self.cur.kind != TokenKind::RBrace {
                loop {
                    faults.push(self.expect_ident()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
            }
            self.expect(&TokenKind::RBrace)?;
        }
        Ok(faults)
    }

    fn parse_optional_spawns(&mut self) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::Spawns) {
            loop {
                // `spawns Pay.E` names the event of one system, like `spawn Pay.E(...)`.
                out.push(self.parse_qualified_name()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        Ok(out)
    }

    /// Parses `Res [by|where (col [== expr], ...)]` into the resource name, filter columns,
    /// and the compared value of each column (kept so sema can type-check it).
    fn parse_query_body(&mut self) -> Result<(String, Vec<String>, Vec<Option<Expr>>), String> {
        let res_name = self.expect_ident()?;
        let mut filter_cols = Vec::new();
        let mut filter_values = Vec::new();
        if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "by" || s == "where") {
            self.advance();
            self.expect(&TokenKind::LParen)?;
            if self.cur.kind != TokenKind::RParen {
                loop {
                    filter_cols.push(self.expect_field_name()?);
                    let value = if self.eat(&TokenKind::Eq) || self.eat(&TokenKind::Assign) {
                        Some(self.parse_expr()?)
                    } else {
                        None
                    };
                    filter_values.push(value);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
            }
            self.expect(&TokenKind::RParen)?;
        }
        Ok((res_name, filter_cols, filter_values))
    }

    fn parse_create_body(&mut self) -> Result<(String, Vec<(String, Expr)>), String> {
        let res_name = self.expect_ident()?;
        let mut fields = Vec::new();
        if self.eat(&TokenKind::LBrace) {
            if self.cur.kind != TokenKind::RBrace {
                loop {
                    let fname = self.expect_field_name()?;
                    self.expect(&TokenKind::Colon)?;
                    let val = self.parse_expr()?;
                    fields.push((fname, val));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                    if self.cur.kind == TokenKind::RBrace {
                        break;
                    }
                }
            }
            self.expect(&TokenKind::RBrace)?;
        }
        Ok((res_name, fields))
    }

    /// Parses an optional `(arg, ...)` list. Returns the args and whether the list was present,
    /// because bare `call X` is a shorthand that skips the arity check while `call X()` does not.
    fn parse_call_args(&mut self) -> Result<(Vec<Expr>, bool), String> {
        let mut args = Vec::new();
        if !self.eat(&TokenKind::LParen) {
            return Ok((args, false));
        }
        if self.cur.kind != TokenKind::RParen {
            loop {
                args.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok((args, true))
    }

    fn parse_stmt_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.nested(Self::parse_stmt_block_unguarded)
    }

    fn parse_stmt_block_unguarded(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            let loc = self.cur.loc;
            if self.eat(&TokenKind::Let) {
                let var_name = self.expect_ident()?;
                self.expect(&TokenKind::Assign)?;
                if self.eat(&TokenKind::Create) {
                    let (res_name, fields) = self.parse_create_body()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::Create {
                            var_name: Some(var_name),
                            res_name,
                            fields,
                        },
                    });
                } else if self.eat(&TokenKind::Upsert) {
                    let (res_name, fields) = self.parse_create_body()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::Upsert {
                            var_name: Some(var_name),
                            res_name,
                            fields,
                        },
                    });
                } else if self.eat(&TokenKind::Query) {
                    let (res_name, filter_cols, filter_values) = self.parse_query_body()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::Query {
                            var_name: Some(var_name),
                            res_name,
                            filter_cols,
                            filter_values,
                        },
                    });
                } else {
                    let is_try = self.eat(&TokenKind::Try);
                    self.expect(&TokenKind::Call)?;
                    let callee = self.parse_qualified_name()?;
                    let (args, has_arg_list) = self.parse_call_args()?;
                    let (retries, best_effort) = self.parse_call_modifiers(is_try)?;
                    let handlers = self.parse_call_handlers()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::LetCall { var_name, callee, args, retries, best_effort, has_arg_list, handlers },
                    });
                }
            } else if self.eat(&TokenKind::For) {
                let var_name = self.expect_ident()?;
                self.expect(&TokenKind::In)?;
                self.expect(&TokenKind::Query)?;
                let (res_name, filter_cols, filter_values) = self.parse_query_body()?;
                let body = self.parse_stmt_block()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::ForQuery {
                        var_name,
                        res_name,
                        filter_cols,
                        filter_values,
                        body,
                    },
                });
            } else if self.eat(&TokenKind::Query) {
                let (res_name, filter_cols, filter_values) = self.parse_query_body()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Query {
                        var_name: None,
                        res_name,
                        filter_cols,
                        filter_values,
                    },
                });
            } else if self.eat(&TokenKind::Create) {
                let (res_name, fields) = self.parse_create_body()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Create {
                        var_name: None,
                        res_name,
                        fields,
                    },
                });
            } else if self.eat(&TokenKind::Upsert) {
                let (res_name, fields) = self.parse_create_body()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Upsert {
                        var_name: None,
                        res_name,
                        fields,
                    },
                });
            } else if self.eat(&TokenKind::Delete) {
                let target_name = self.expect_ident()?;
                let by_key = if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "by") {
                    self.advance();
                    self.expect(&TokenKind::LParen)?;
                    let k = self.parse_expr()?;
                    self.expect(&TokenKind::RParen)?;
                    Some(k)
                } else {
                    None
                };
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Delete { target_name, by_key },
                });
            } else if self.eat(&TokenKind::Try) {
                self.expect(&TokenKind::Call)?;
                let callee = self.parse_qualified_name()?;
                let (args, has_arg_list) = self.parse_call_args()?;
                let (retries, best_effort) = self.parse_call_modifiers(true)?;
                let handlers = self.parse_call_handlers()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Call { callee, args, retries, best_effort, has_arg_list, handlers },
                });
            } else if self.eat(&TokenKind::Call) {
                let callee = self.parse_qualified_name()?;
                let (args, has_arg_list) = self.parse_call_args()?;
                let (retries, best_effort) = self.parse_call_modifiers(false)?;
                let handlers = self.parse_call_handlers()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Call { callee, args, retries, best_effort, has_arg_list, handlers },
                });
            } else if self.eat(&TokenKind::Spawn) {
                let event_name = self.parse_qualified_name()?;
                let (args, has_arg_list) = self.parse_call_args()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Spawn { event_name, args, has_arg_list },
                });
            } else if self.eat(&TokenKind::Return) {
                if self.eat(&TokenKind::Query) {
                    let (res_name, filter_cols, filter_values) = self.parse_query_body()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::ReturnQuery {
                            res_name,
                            filter_cols,
                            filter_values,
                        },
                    });
                } else {
                    let value = self.parse_expr()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::Return { value },
                    });
                }
            } else if self.eat(&TokenKind::Assume) {
                let cond = self.parse_expr()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Assume { cond },
                });
            } else if self.eat(&TokenKind::Tx) {
                let label = match &self.cur.kind {
                    TokenKind::Str(s) => {
                        let s = s.clone();
                        self.advance();
                        Some(s)
                    }
                    TokenKind::Ident(s) => {
                        let s = s.clone();
                        self.advance();
                        Some(s)
                    }
                    _ => None,
                };
                let mut locks = Vec::new();
                if self.eat(&TokenKind::Locks) {
                    self.expect(&TokenKind::LParen)?;
                    if self.cur.kind != TokenKind::RParen {
                        loop {
                            locks.push(self.expect_ident()?);
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                }
                let body = self.parse_stmt_block()?;
                stmts.push(Stmt {
                    loc,
                    kind: StmtKind::Tx { label, locks, body },
                });
            } else if self.cur.kind == TokenKind::If {
                stmts.push(self.parse_if()?);
            } else {
                let first = self.expect_ident()?;
                if self.cur.kind == TokenKind::LParen {
                    let (args, _) = self.parse_call_args()?;
                    stmts.push(Stmt {
                        loc,
                        kind: StmtKind::FnCall { name: first, args },
                    });
                } else {
                    self.expect(&TokenKind::Dot)?;
                    let second = self.expect_field_name()?;
                    if self.cur.kind == TokenKind::LParen {
                        let (args, _) = self.parse_call_args()?;
                        stmts.push(Stmt {
                            loc,
                            kind: StmtKind::FnCall {
                                name: format!("{}.{}", first, second),
                                args,
                            },
                        });
                    } else {
                        self.expect(&TokenKind::Assign)?;
                        let value = self.parse_expr()?;
                        stmts.push(Stmt {
                            loc,
                            kind: StmtKind::Assign {
                                target_name: first,
                                field_name: second,
                                value,
                            },
                        });
                    }
                }
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(stmts)
    }

    /// Parses `if cond { } [else if cond { }]* [else { }]`; each `else if` becomes a nested
    /// `If` in the else-branch of the previous one.
    fn parse_if(&mut self) -> Result<Stmt, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::If)?;
        let cond = self.parse_expr()?;
        let then_body = self.parse_stmt_block()?;
        let else_body = if !self.eat(&TokenKind::Else) {
            Vec::new()
        } else if self.cur.kind == TokenKind::If {
            vec![self.nested(Self::parse_if)?]
        } else {
            self.parse_stmt_block()?
        };
        Ok(Stmt {
            loc,
            kind: StmtKind::If {
                cond,
                then_body,
                else_body,
            },
        })
    }

    fn parse_fn(&mut self) -> Result<FnDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Fn)?;
        let name = self.parse_qualified_name()?;
        let params = self.parse_params()?;
        let body = self.parse_stmt_block()?;
        Ok(FnDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            system_idx: self.current_system,
            params,
            body,
        })
    }

    fn parse_action_branches(&mut self) -> Result<Vec<Branch>, String> {
        let mut branches = Vec::new();
        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            let bloc = self.cur.loc;
            self.expect(&TokenKind::On)?;
            let cat_name = self.expect_ident()?;
            let category = ErrorCategory::from_name(&cat_name);
            let subcode = if self.eat(&TokenKind::LParen) {
                let sloc = self.cur.loc;
                let s = match self.cur.kind.clone() {
                    TokenKind::Str(v) => {
                        self.advance();
                        v
                    }
                    other => {
                        return Err(self.err(sloc, format!("expected string subcode, got {:?}", other)));
                    }
                };
                self.expect(&TokenKind::RParen)?;
                Some(s)
            } else {
                None
            };
            let spawns = self.parse_optional_spawns()?;
            let body = if self.cur.kind == TokenKind::LBrace {
                if category != ErrorCategory::Ok {
                    return Err(self.err(
                        bloc,
                        format!(
                            "top-level 'on {}' is a contract declaration only and cannot have a body; handle failures explicitly on each 'call ... {{ on {} {{ ... }} }}' instead",
                            cat_name, cat_name
                        ),
                    ));
                }
                self.parse_stmt_block()?
            } else {
                Vec::new()
            };
            branches.push(Branch {
                loc: bloc,
                layer_idx: self.current_layer,
                category,
                subcode,
                spawns,
                body,
            });
        }
        Ok(branches)
    }

    fn parse_action(&mut self) -> Result<ActionDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Action)?;
        let name = self.parse_qualified_name()?;
        let params = self.parse_params()?;
        let return_type = if self.eat(&TokenKind::Arrow) {
            Some(self.expect_type()?)
        } else {
            None
        };
        let mut idempotent = false;
        let mut idempotency_key = None;
        let mut distributed_lock = None;
        let mut best_effort = false;
        let mut timeout_ms = None;
        let mut http_method = None;
        let mut http_path = None;
        let mut declared_faults = Vec::new();
        let mut calls = Vec::new();
        loop {
            if self.cur.kind == TokenKind::Idempotent {
                let iloc = self.cur.loc;
                self.advance();
                if idempotent {
                    return Err(self.err(iloc, "duplicate 'idempotent' clause"));
                }
                idempotent = true;
                idempotency_key = self.parse_optional_idem_key()?;
            } else if self.cur.kind == TokenKind::Serialized {
                let sloc = self.cur.loc;
                if distributed_lock.is_some() {
                    return Err(self.err(sloc, "duplicate 'serialized' clause"));
                }
                distributed_lock = self.parse_optional_distributed_lock(&name)?;
            } else if self.eat(&TokenKind::BestEffort) {
                best_effort = true;
            } else if self.cur.kind == TokenKind::TimeoutKw {
                let tloc = self.cur.loc;
                if timeout_ms.is_some() {
                    return Err(self.err(tloc, "duplicate 'timeout' clause"));
                }
                timeout_ms = self.parse_optional_timeout_ms()?;
            } else if matches!(&self.cur.kind, TokenKind::Ident(s) if s == "http") {
                self.parse_http_clause(&mut http_method, &mut http_path)?;
            } else if self.cur.kind == TokenKind::Faults {
                declared_faults.extend(self.parse_optional_faults()?);
            } else if self.cur.kind == TokenKind::Calls {
                calls.extend(self.parse_optional_calls()?);
            } else {
                break;
            }
        }
        self.expect(&TokenKind::LBrace)?;
        let branches = self.parse_action_branches()?;
        self.expect(&TokenKind::RBrace)?;
        Ok(ActionDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            system_idx: self.current_system,
            idempotent,
            idempotency_key,
            distributed_lock,
            best_effort,
            timeout_ms,
            http_method,
            http_path,
            params,
            return_type,
            declared_faults: declared_faults.clone(),
            required_faults: declared_faults,
            delegated_faults: Vec::new(),
            calls,
            branches,
            refined_at: Vec::new(),
        })
    }

    fn parse_event(&mut self) -> Result<EventDecl, String> {
        let loc = self.cur.loc;
        self.expect(&TokenKind::Event)?;
        let name = self.parse_qualified_name()?;
        let params = self.parse_params()?;
        let mut idempotent = false;
        let mut idempotency_key = None;
        let mut distributed_lock = None;
        let mut calls = Vec::new();
        loop {
            if self.cur.kind == TokenKind::Idempotent {
                let iloc = self.cur.loc;
                self.advance();
                if idempotent {
                    return Err(self.err(iloc, "duplicate 'idempotent' clause"));
                }
                idempotent = true;
                idempotency_key = self.parse_optional_idem_key()?;
            } else if self.cur.kind == TokenKind::Serialized {
                let sloc = self.cur.loc;
                if distributed_lock.is_some() {
                    return Err(self.err(sloc, "duplicate 'serialized' clause"));
                }
                distributed_lock = self.parse_optional_distributed_lock(&name)?;
            } else if self.cur.kind == TokenKind::Calls {
                calls.extend(self.parse_optional_calls()?);
            } else {
                break;
            }
        }
        self.expect(&TokenKind::LBrace)?;
        let mut handlers = Vec::new();
        while self.cur.kind != TokenKind::RBrace && self.cur.kind != TokenKind::Eof {
            let hloc = self.cur.loc;
            self.expect(&TokenKind::On)?;
            let state_name = self.expect_ident()?;
            let mut h_calls = Vec::new();
            let mut spawns = Vec::new();
            loop {
                if self.cur.kind == TokenKind::Calls {
                    h_calls.extend(self.parse_optional_calls()?);
                } else if self.cur.kind == TokenKind::Spawns {
                    spawns.extend(self.parse_optional_spawns()?);
                } else {
                    break;
                }
            }
            let body = if self.cur.kind == TokenKind::LBrace {
                self.parse_stmt_block()?
            } else {
                Vec::new()
            };
            handlers.push(EventHandler {
                loc: hloc,
                state_name,
                state_idx: None,
                calls: h_calls,
                spawns,
                body,
            });
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(EventDecl {
            name,
            loc,
            layer_idx: self.current_layer,
            system_idx: self.current_system,
            idempotent,
            idempotency_key,
            distributed_lock,
            params,
            calls,
            handlers,
        })
    }

    /* ---- Expressions ---- */

    fn mk_expr(&self, loc: SrcLoc, kind: ExprKind) -> Expr {
        Expr {
            loc,
            kind,
            ty: ValueType::Unknown,
            origin_layer: self.current_layer,
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.nested(Self::parse_implies)
    }

    // The left-associative chains below (`or`, `and`, `+`, `*`, `.field`) build trees as deep
    // as the chain is long, so every extra operand counts as one nesting level.

    fn parse_implies(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_or()?;
        if self.eat(&TokenKind::Arrow) {
            let loc = lhs.loc;
            let rhs = self.nested(Self::parse_implies)?;
            Ok(self.mk_expr(
                loc,
                ExprKind::Binary {
                    op: BinaryOp::Implies,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let saved_depth = self.nesting_depth;
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::Or) {
            self.deepen()?;
            let loc = lhs.loc;
            let rhs = self.parse_and()?;
            lhs = self.mk_expr(
                loc,
                ExprKind::Binary {
                    op: BinaryOp::Or,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            );
        }
        self.nesting_depth = saved_depth;
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let saved_depth = self.nesting_depth;
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::And) {
            self.deepen()?;
            let loc = lhs.loc;
            let rhs = self.parse_cmp()?;
            lhs = self.mk_expr(
                loc,
                ExprKind::Binary {
                    op: BinaryOp::And,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            );
        }
        self.nesting_depth = saved_depth;
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_add()?;
        if self.eat(&TokenKind::In) {
            let loc = lhs.loc;
            let group_name = self.expect_ident()?;
            return Ok(self.mk_expr(
                loc,
                ExprKind::InGroup {
                    actor: Box::new(lhs),
                    group_name,
                    group_idx: None,
                },
            ));
        }
        let op = match self.cur.kind {
            TokenKind::Eq => Some(BinaryOp::Eq),
            TokenKind::Neq => Some(BinaryOp::Neq),
            TokenKind::Lt => Some(BinaryOp::Lt),
            TokenKind::Le => Some(BinaryOp::Le),
            TokenKind::Gt => Some(BinaryOp::Gt),
            TokenKind::Ge => Some(BinaryOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            let loc = self.cur.loc;
            self.advance();
            let rhs = self.parse_add()?;
            Ok(self.mk_expr(
                loc,
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let saved_depth = self.nesting_depth;
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.cur.kind {
                TokenKind::Plus => BinaryOp::Add,
                TokenKind::Minus => BinaryOp::Sub,
                _ => break,
            };
            let loc = self.cur.loc;
            self.advance();
            self.deepen()?;
            let rhs = self.parse_mul()?;
            lhs = self.mk_expr(
                loc,
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            );
        }
        self.nesting_depth = saved_depth;
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let saved_depth = self.nesting_depth;
        let mut lhs = self.parse_unary()?;
        while self.eat(&TokenKind::Star) {
            self.deepen()?;
            let loc = lhs.loc;
            let rhs = self.parse_unary()?;
            lhs = self.mk_expr(
                loc,
                ExprKind::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            );
        }
        self.nesting_depth = saved_depth;
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        let loc = self.cur.loc;
        if self.eat(&TokenKind::Bang) {
            let operand = self.nested(Self::parse_unary)?;
            return Ok(self.mk_expr(
                loc,
                ExprKind::Unary {
                    op: UnaryOp::Not,
                    operand: Box::new(operand),
                },
            ));
        }
        if self.eat(&TokenKind::Minus) {
            // Fold `-<literal>` directly so i64::MIN (whose magnitude exceeds i64::MAX) is writable.
            if let TokenKind::Int(magnitude) = self.cur.kind {
                self.advance();
                let value = (magnitude as i128).wrapping_neg() as i64;
                return Ok(self.mk_expr(loc, ExprKind::IntLit(value)));
            }
            let operand = self.nested(Self::parse_unary)?;
            return Ok(self.mk_expr(
                loc,
                ExprKind::Unary {
                    op: UnaryOp::Neg,
                    operand: Box::new(operand),
                },
            ));
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let saved_depth = self.nesting_depth;
        let mut expr = self.parse_primary()?;
        while self.eat(&TokenKind::Dot) {
            self.deepen()?;
            let loc = self.cur.loc;
            let field = self.expect_field_name()?;
            expr = self.mk_expr(
                loc,
                ExprKind::Field {
                    target: Box::new(expr),
                    field,
                    res_idx: None,
                    field_idx: None,
                },
            );
        }
        self.nesting_depth = saved_depth;
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        let loc = self.cur.loc;
        match self.cur.kind.clone() {
            TokenKind::Int(magnitude) => {
                // Only a negated literal may reach |i64::MIN| (see `parse_unary`).
                let Ok(value) = i64::try_from(magnitude) else {
                    return Err(self.err(loc, format!("integer literal out of range (max {})", i64::MAX)));
                };
                self.advance();
                Ok(self.mk_expr(loc, ExprKind::IntLit(value)))
            }
            TokenKind::True => {
                self.advance();
                Ok(self.mk_expr(loc, ExprKind::BoolLit(true)))
            }
            TokenKind::False => {
                self.advance();
                Ok(self.mk_expr(loc, ExprKind::BoolLit(false)))
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::Forall | TokenKind::Exists => {
                let is_forall = self.cur.kind == TokenKind::Forall;
                self.advance();
                let var_name = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let res_name = self.expect_ident()?;
                self.expect(&TokenKind::FatArrow)?;
                let body = self.parse_expr()?;
                Ok(self.mk_expr(
                    loc,
                    ExprKind::Quant {
                        is_forall,
                        var_name,
                        res_name,
                        res_idx: None,
                        body: Box::new(body),
                    },
                ))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.eat(&TokenKind::LParen) {
                    let arg0 = self.parse_expr()?;
                    self.expect(&TokenKind::Comma)?;
                    let arg1 = self.parse_expr()?;
                    self.expect(&TokenKind::RParen)?;
                    Ok(self.mk_expr(
                        loc,
                        ExprKind::RelCall {
                            name,
                            arg0: Box::new(arg0),
                            arg1: Box::new(arg1),
                            rel_idx: None,
                        },
                    ))
                } else {
                    Ok(self.mk_expr(
                        loc,
                        ExprKind::Ident {
                            name,
                            state_res_idx: None,
                            state_val_idx: None,
                            system_idx: None,
                        },
                    ))
                }
            }
            other => Err(self.err(loc, format!("unexpected token {:?} in expression", other))),
        }
    }
}
