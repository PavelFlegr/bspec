//! Pure-Rust, zero-dependency JSON and OpenAPI YAML (1.2 subset) parser.
//!
//! Supports RFC 8259 JSON and the OpenAPI 3.0 / 3.1 YAML subset:
//! - block mappings and sequences (including compact `- key: val` and indentless sequences),
//! - flow mappings `{...}` and sequences `[...]` (single- and multi-line),
//! - double-quoted strings with escapes (`\"`, `\\`, `\n`, `\r`, `\t`, `\uXXXX` + surrogates),
//! - single-quoted strings (`''` escape),
//! - literal (`|`, `|-`, `|+`) and folded (`>`, `>-`, `>+`) block scalars,
//! - `#` comments, booleans, numbers, `null`/`~`,
//! - `&anchor`, `*alias`, and `<<` merge keys.

use std::collections::HashMap;

const MAX_PARSE_DEPTH: usize = 128;
pub const MAX_OPENAPI_BYTES: usize = 16 * 1024 * 1024;
const MAX_DOC_NODES: usize = 200_000;

#[derive(Debug, Clone, PartialEq)]
pub enum DocValue {
    Null,
    Bool(bool),
    Number(f64),
    Str(String),
    Array(Vec<DocValue>),
    /// Order-preserving map so OpenAPI paths and schema properties stay in document order.
    Object(Vec<(String, DocValue)>),
}

impl DocValue {
    pub fn get(&self, key: &str) -> Option<&DocValue> {
        match self {
            DocValue::Object(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            DocValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[DocValue]> {
        match self {
            DocValue::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, DocValue)]> {
        match self {
            DocValue::Object(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    /// Resolves a JSON Pointer (RFC 6901), including URI-fragment percent-encoding (`%20`,
    /// `%7B`, `%7D`, ...) and `~1` -> `/`, `~0` -> `~`.
    pub fn pointer(&self, ptr: &str) -> Option<&DocValue> {
        if ptr.is_empty() {
            return Some(self);
        }
        let rest = ptr.strip_prefix('/')?;
        let mut cur = self;
        for raw_token in rest.split('/') {
            let pct_decoded = percent_decode(raw_token)?;
            let token = pct_decoded.replace("~1", "/").replace("~0", "~");
            match cur {
                DocValue::Object(entries) => {
                    cur = entries.iter().find(|(k, _)| k == &token).map(|(_, v)| v)?;
                }
                DocValue::Array(items) => {
                    let idx: usize = token.parse().ok()?;
                    cur = items.get(idx)?;
                }
                _ => return None,
            }
        }
        Some(cur)
    }
}

fn upsert_entry(entries: &mut Vec<(String, DocValue)>, key: String, val: DocValue) {
    if let Some((_, existing)) = entries.iter_mut().find(|(k, _)| *k == key) {
        *existing = val;
    } else {
        entries.push((key, val));
    }
}

/// Total `DocValue` nodes in `root` (iterative so deep trees never blow the call stack).
/// Charged against `node_budget` whenever an anchor is stored or an `*alias` is cloned so
/// exponential alias-expansion bombs fail immediately before allocating millions of nodes.
fn count_doc_nodes(root: &DocValue) -> usize {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        count += 1;
        match v {
            DocValue::Array(items) => stack.extend(items.iter()),
            DocValue::Object(entries) => stack.extend(entries.iter().map(|(_, ev)| ev)),
            DocValue::Null | DocValue::Bool(_) | DocValue::Number(_) | DocValue::Str(_) => {}
        }
    }
    count
}

fn percent_decode(input: &str) -> Option<String> {
    if !input.contains('%') {
        return Some(input.to_string());
    }
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hi = hex_val(*bytes.get(i + 1)?)?;
            let lo = hex_val(*bytes.get(i + 2)?)?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Parses `raw` as strict RFC 8259 JSON if `force_json` is true (or if it starts with `{`/`[`
/// and succeeds as JSON), otherwise as YAML 1.2.
pub fn parse_openapi_doc(raw: &str, force_json: bool) -> Result<DocValue, String> {
    if raw.len() > MAX_OPENAPI_BYTES {
        return Err(format!(
            "OpenAPI input exceeds maximum size of {} bytes",
            MAX_OPENAPI_BYTES
        ));
    }
    let raw = raw.strip_prefix('\u{FEFF}').unwrap_or(raw);
    if force_json {
        return parse_json(raw);
    }
    let trimmed = raw.trim_start();
    if trimmed.starts_with('{') || trimmed.starts_with('[') {
        if let Ok(doc) = parse_json(raw) {
            return Ok(doc);
        }
    }
    parse_yaml(raw)
}

/* ==================== Strict RFC 8259 JSON Parser ==================== */

pub fn parse_json(src: &str) -> Result<DocValue, String> {
    if src.len() > MAX_OPENAPI_BYTES {
        return Err(format!(
            "JSON input exceeds maximum size of {} bytes",
            MAX_OPENAPI_BYTES
        ));
    }
    let mut p = JsonParser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        depth: 0,
        node_budget: MAX_DOC_NODES,
    };
    p.skip_ws();
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos < p.bytes.len() {
        return Err(p.err("unexpected trailing content after JSON value"));
    }
    Ok(val)
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    node_budget: usize,
}

impl<'a> JsonParser<'a> {
    fn err(&self, msg: &str) -> String {
        let (mut line, mut col) = (1usize, 1usize);
        for &b in &self.bytes[..self.pos.min(self.bytes.len())] {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else if b & 0xC0 != 0x80 {
                col += 1;
            }
        }
        format!("JSON error at {}:{}: {}", line, col, msg)
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<DocValue, String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err("JSON nesting too deep"));
        }
        self.node_budget = self
            .node_budget
            .checked_sub(1)
            .ok_or_else(|| self.err("JSON document exceeds maximum node limit"))?;
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(DocValue::Str),
            Some(b't') => self.expect_kw(b"true", DocValue::Bool(true)),
            Some(b'f') => self.expect_kw(b"false", DocValue::Bool(false)),
            Some(b'n') => self.expect_kw(b"null", DocValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(_) => {
                let ch = self.src[self.pos..].chars().next().unwrap_or('?');
                Err(self.err(&format!("unexpected character '{}'", ch)))
            }
            None => Err(self.err("unexpected end of JSON input")),
        }
    }

    fn expect_kw(&mut self, kw: &[u8], val: DocValue) -> Result<DocValue, String> {
        if self.bytes.get(self.pos..self.pos + kw.len()) == Some(kw) {
            self.pos += kw.len();
            Ok(val)
        } else {
            Err(self.err("invalid literal"))
        }
    }

    fn parse_object(&mut self) -> Result<DocValue, String> {
        self.depth += 1;
        self.pos += 1; // '{'
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(DocValue::Object(entries));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.err("expected string key in JSON object"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            upsert_entry(&mut entries, key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(DocValue::Object(entries));
                }
                _ => return Err(self.err("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_array(&mut self) -> Result<DocValue, String> {
        self.depth += 1;
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(DocValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(DocValue::Array(items));
                }
                _ => return Err(self.err("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or_else(|| self.err("unterminated escape"))?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let cp = self.read_hex4()?;
                        let ch = if (0xD800..=0xDBFF).contains(&cp) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err(self.err("unpaired UTF-16 high surrogate"));
                            }
                            self.pos += 2;
                            let lo = self.read_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&lo) {
                                return Err(self.err("invalid UTF-16 low surrogate"));
                            }
                            let combined = 0x10000 + (((cp as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00));
                            char::from_u32(combined).ok_or_else(|| self.err("invalid Unicode scalar"))?
                        } else {
                            char::from_u32(cp as u32).ok_or_else(|| self.err("invalid Unicode escape"))?
                        };
                        out.push(ch);
                    }
                    _ => return Err(self.err("invalid escape sequence in string")),
                }
            } else if b < 0x20 {
                return Err(self.err("unescaped control character in JSON string"));
            } else {
                let ch = self.src[self.pos..].chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn read_hex4(&mut self) -> Result<u16, String> {
        let mut val = 0u16;
        for _ in 0..4 {
            let b = *self.bytes.get(self.pos).ok_or_else(|| self.err("incomplete \\uXXXX escape"))?;
            let d = hex_val(b).ok_or_else(|| self.err("invalid hex digit in \\uXXXX escape"))?;
            val = (val << 4) | (d as u16);
            self.pos += 1;
        }
        Ok(val)
    }

    fn parse_number(&mut self) -> Result<DocValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.err("invalid JSON number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.err("expected digit after decimal point"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.err("expected digit in exponent"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = &self.src[start..self.pos];
        let n: f64 = s.parse().map_err(|_| self.err("number out of range"))?;
        if !n.is_finite() {
            return Err(self.err("non-finite JSON number"));
        }
        Ok(DocValue::Number(n))
    }
}

/* ==================== OpenAPI YAML 1.2 Parser ==================== */

pub fn parse_yaml(src: &str) -> Result<DocValue, String> {
    if src.len() > MAX_OPENAPI_BYTES {
        return Err(format!(
            "YAML input exceeds maximum size of {} bytes",
            MAX_OPENAPI_BYTES
        ));
    }
    let src = src.strip_prefix('\u{FEFF}').unwrap_or(src);
    let mut p = YamlParser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        line: 1,
        col: 1,
        depth: 0,
        node_budget: MAX_DOC_NODES,
        anchors: HashMap::new(),
    };
    p.skip_preamble()?;
    if p.at_doc_end_or_eof() {
        return Ok(DocValue::Null);
    }
    let indent = p.current_line_indent()?;
    let doc = p.parse_block_node(indent)?;
    p.skip_blank_and_comments()?;
    if p.starts_with_doc_marker(b"...") {
        p.skip_to_eol();
        p.skip_blank_and_comments()?;
    }
    if p.pos < p.bytes.len() && !p.starts_with_doc_marker(b"---") {
        return Err(p.err("unexpected content after YAML document"));
    }
    Ok(doc)
}

#[derive(Clone, Copy)]
struct CursorState {
    pos: usize,
    line: usize,
    col: usize,
    node_budget: usize,
}

struct YamlParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    depth: usize,
    node_budget: usize,
    anchors: HashMap<String, DocValue>,
}

impl<'a> YamlParser<'a> {
    fn save(&self) -> CursorState {
        CursorState {
            pos: self.pos,
            line: self.line,
            col: self.col,
            node_budget: self.node_budget,
        }
    }

    fn restore(&mut self, st: CursorState) {
        self.pos = st.pos;
        self.line = st.line;
        self.col = st.col;
        self.node_budget = st.node_budget;
    }

    fn take_nodes(&mut self, count: usize) -> Result<(), String> {
        self.node_budget = self
            .node_budget
            .checked_sub(count)
            .ok_or_else(|| self.err("YAML document exceeds maximum node limit"))?;
        Ok(())
    }

    fn err(&self, msg: &str) -> String {
        format!("YAML error at {}:{}: {}", self.line, self.col, msg)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn advance_char(&mut self) -> Option<char> {
        let ch = self.src.get(self.pos..)?.chars().next()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_hspace(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.advance_char();
        }
    }

    fn skip_to_eol(&mut self) {
        while let Some(b) = self.peek() {
            if b == b'\n' {
                self.advance_char();
                break;
            }
            self.advance_char();
        }
    }

    fn consume_eol_and_comment(&mut self) -> Result<(), String> {
        self.skip_hspace();
        if self.peek() == Some(b'#') {
            while let Some(b) = self.peek() {
                if b == b'\n' {
                    break;
                }
                self.advance_char();
            }
        }
        match self.peek() {
            None => Ok(()),
            Some(b'\r') => {
                self.advance_char();
                if self.peek() == Some(b'\n') {
                    self.advance_char();
                }
                Ok(())
            }
            Some(b'\n') => {
                self.advance_char();
                Ok(())
            }
            Some(other) => {
                let ch = self.src[self.pos..].chars().next().unwrap_or(other as char);
                Err(self.err(&format!("unexpected trailing character '{}'", ch)))
            }
        }
    }

    fn starts_with_doc_marker(&self, marker: &[u8; 3]) -> bool {
        self.col == 1
            && self.bytes.get(self.pos..self.pos + 3) == Some(marker)
            && matches!(self.peek_at(3), None | Some(b' ' | b'\t' | b'\r' | b'\n'))
    }

    fn at_doc_end_or_eof(&self) -> bool {
        self.pos >= self.bytes.len() || self.starts_with_doc_marker(b"...") || self.starts_with_doc_marker(b"---")
    }

    fn skip_preamble(&mut self) -> Result<(), String> {
        loop {
            self.skip_blank_and_comments()?;
            if self.col == 1 && self.peek() == Some(b'%') {
                self.skip_to_eol();
                continue;
            }
            if self.starts_with_doc_marker(b"---") {
                self.advance_char();
                self.advance_char();
                self.advance_char();
                self.skip_hspace();
                if matches!(self.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                    self.skip_to_eol();
                    self.skip_blank_and_comments()?;
                }
                break;
            }
            break;
        }
        Ok(())
    }

    /// Skips blank lines and `#` comment lines, leaving the cursor at column 1 of the next
    /// content line (or mid-line if called mid-line when non-blank, or at EOF).
    fn skip_blank_and_comments(&mut self) -> Result<(), String> {
        while self.pos < self.bytes.len() {
            if self.col == 1 {
                let saved = self.save();
                while self.peek() == Some(b' ') {
                    self.advance_char();
                }
                if self.peek() == Some(b'\t') {
                    // Tabs are allowed on completely blank/comment lines, rejected as indentation of content.
                    let tab_saved = self.save();
                    while matches!(self.peek(), Some(b' ' | b'\t')) {
                        self.advance_char();
                    }
                    if matches!(self.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                        self.skip_to_eol();
                        continue;
                    }
                    self.restore(tab_saved);
                    return Err(self.err("tabs cannot be used for YAML indentation"));
                }
                if matches!(self.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                    self.skip_to_eol();
                    continue;
                }
                self.restore(saved);
            }
            break;
        }
        Ok(())
    }

    /// Peeks the indentation of the current line (must be at `col == 1` or mid-line after `- `)
    /// and advances onto the first non-space character of that line.
    fn advance_to_line_content(&mut self) -> Result<usize, String> {
        self.skip_blank_and_comments()?;
        if self.col == 1 {
            while self.peek() == Some(b' ') {
                self.advance_char();
            }
            if self.peek() == Some(b'\t') {
                return Err(self.err("tabs cannot be used for YAML indentation"));
            }
        }
        Ok(self.col - 1)
    }

    fn current_line_indent(&mut self) -> Result<usize, String> {
        let saved = self.save();
        let indent = self.advance_to_line_content()?;
        self.restore(saved);
        Ok(indent)
    }

    fn deepen<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err("YAML nesting too deep"));
        }
        self.depth += 1;
        let res = f(self);
        self.depth -= 1;
        res
    }

    fn parse_optional_anchor_and_tag(&mut self) -> Result<Option<String>, String> {
        let mut anchor = None;
        loop {
            self.skip_hspace();
            if self.peek() == Some(b'&') {
                self.advance_char();
                let name = self.read_anchor_name()?;
                if name.is_empty() {
                    return Err(self.err("empty YAML anchor name"));
                }
                anchor = Some(name);
            } else if self.peek() == Some(b'!') {
                // Tag like `!!str` or `!custom`: skip non-whitespace chars.
                while let Some(b) = self.peek() {
                    if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                        break;
                    }
                    self.advance_char();
                }
            } else {
                break;
            }
        }
        Ok(anchor)
    }

    fn read_anchor_name(&mut self) -> Result<String, String> {
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b'[' | b']' | b'{' | b'}' | b':') {
                break;
            }
            out.push(self.advance_char().unwrap());
        }
        Ok(out)
    }

    fn register_anchor(&mut self, anchor: Option<String>, val: &DocValue) -> Result<(), String> {
        if let Some(name) = anchor {
            self.take_nodes(count_doc_nodes(val))?;
            self.anchors.insert(name, val.clone());
        }
        Ok(())
    }

    fn expand_alias(&mut self, name: &str) -> Result<DocValue, String> {
        let needed = {
            let target = self
                .anchors
                .get(name)
                .ok_or_else(|| self.err(&format!("unknown YAML alias '*{}'", name)))?;
            count_doc_nodes(target)
        };
        self.take_nodes(needed)?;
        Ok(self.anchors.get(name).unwrap().clone())
    }

    fn collect_merge_value(
        &self,
        val: DocValue,
        merged_entries: &mut Vec<(String, DocValue)>,
    ) -> Result<(), String> {
        match val {
            DocValue::Object(m) => {
                for (mk, mv) in m {
                    if !merged_entries.iter().any(|(ek, _)| ek == &mk) {
                        merged_entries.push((mk, mv));
                    }
                }
                Ok(())
            }
            DocValue::Array(arr) => {
                for item in arr {
                    match item {
                        DocValue::Object(m) => {
                            for (mk, mv) in m {
                                if !merged_entries.iter().any(|(ek, _)| ek == &mk) {
                                    merged_entries.push((mk, mv));
                                }
                            }
                        }
                        _ => {
                            return Err(self.err(
                                "YAML merge key '<<' sequence items must be mappings",
                            ));
                        }
                    }
                }
                Ok(())
            }
            _ => Err(self.err(
                "YAML merge key '<<' value must be a mapping or sequence of mappings",
            )),
        }
    }

    /// Parses a block node starting at indentation `expected_indent` (either at column 1 of a
    /// line or inline after `- ` at column `expected_indent + 1`).
    fn parse_block_node(&mut self, expected_indent: usize) -> Result<DocValue, String> {
        self.parse_block_node_with_min_indent(expected_indent, expected_indent)
    }

    fn parse_block_node_with_min_indent(
        &mut self,
        expected_indent: usize,
        min_continuation_indent: usize,
    ) -> Result<DocValue, String> {
        self.deepen(|p| {
            p.take_nodes(1)?;
            let indent = p.advance_to_line_content()?;
            if p.at_doc_end_or_eof() || indent < expected_indent {
                return Ok(DocValue::Null);
            }
            let anchor = p.parse_optional_anchor_and_tag()?;
            p.skip_hspace();
            if matches!(p.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                p.consume_eol_and_comment()?;
                p.skip_blank_and_comments()?;
                if p.at_doc_end_or_eof() {
                    let v = DocValue::Null;
                    p.register_anchor(anchor, &v)?;
                    return Ok(v);
                }
                let next_indent = p.current_line_indent()?;
                if next_indent < min_continuation_indent {
                    let v = DocValue::Null;
                    p.register_anchor(anchor, &v)?;
                    return Ok(v);
                }
                let val = p.parse_block_node(next_indent)?;
                p.register_anchor(anchor, &val)?;
                return Ok(val);
            }

            let val = if p.is_seq_dash() {
                p.parse_block_seq(indent)?
            } else if p.peek_is_map_entry() {
                p.parse_block_map(indent)?
            } else {
                p.parse_inline_value(indent)?
            };
            p.register_anchor(anchor, &val)?;
            Ok(val)
        })
    }

    fn is_seq_dash(&self) -> bool {
        self.peek() == Some(b'-')
            && !(self.col == 1 && self.starts_with_doc_marker(b"---"))
            && matches!(self.peek_at(1), None | Some(b' ' | b'\t' | b'\r' | b'\n'))
    }

    fn peek_is_map_entry(&mut self) -> bool {
        let saved = self.save();
        let is_map = self.try_scan_map_key(false).ok().flatten().is_some();
        self.restore(saved);
        is_map
    }

    fn parse_block_seq(&mut self, seq_indent: usize) -> Result<DocValue, String> {
        let mut items = Vec::new();
        // On entry from `parse_block_node`, the cursor is already positioned at the first `-`,
        // possibly after a same-line `&anchor` or `!!tag` whose logical indent is `seq_indent`.
        let mut first_entry = true;
        loop {
            let saved = self.save();
            let indent = if first_entry {
                first_entry = false;
                seq_indent
            } else {
                self.advance_to_line_content()?
            };
            if self.at_doc_end_or_eof() || indent != seq_indent || !self.is_seq_dash() {
                self.restore(saved);
                break;
            }
            self.take_nodes(1)?;
            self.advance_char(); // '-'
            self.skip_hspace();
            if matches!(self.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                self.consume_eol_and_comment()?;
                self.skip_blank_and_comments()?;
                if self.at_doc_end_or_eof() {
                    items.push(DocValue::Null);
                } else {
                    let next_indent = self.current_line_indent()?;
                    if next_indent <= seq_indent {
                        items.push(DocValue::Null);
                    } else {
                        items.push(self.parse_block_node(next_indent)?);
                    }
                }
            } else {
                let item_indent = self.col - 1;
                items.push(self.parse_block_node_with_min_indent(item_indent, seq_indent + 1)?);
            }
        }
        Ok(DocValue::Array(items))
    }

    fn parse_block_map(&mut self, map_indent: usize) -> Result<DocValue, String> {
        let mut entries: Vec<(String, DocValue)> = Vec::new();
        let mut merged_entries: Vec<(String, DocValue)> = Vec::new();
        // On entry from `parse_block_node`, the cursor is already positioned at the first key,
        // even when a leading `&anchor`, `!tag`, or `- ` shifted `self.col` past `map_indent + 1`.
        let mut first_entry = true;

        loop {
            let saved = self.save();
            let indent = if first_entry {
                first_entry = false;
                map_indent
            } else {
                self.advance_to_line_content()?
            };
            if self.at_doc_end_or_eof() || indent != map_indent {
                self.restore(saved);
                break;
            }
            let Some((key, is_quoted)) = self.try_scan_map_key(false)? else {
                self.restore(saved);
                break;
            };
            self.take_nodes(1)?;
            self.skip_hspace();
            let anchor = self.parse_optional_anchor_and_tag()?;
            self.skip_hspace();

            let val = if matches!(self.peek(), None | Some(b'\r' | b'\n' | b'#')) {
                self.consume_eol_and_comment()?;
                self.skip_blank_and_comments()?;
                if self.at_doc_end_or_eof() {
                    DocValue::Null
                } else {
                    let next_indent = self.current_line_indent()?;
                    if next_indent > map_indent {
                        self.parse_block_node(next_indent)?
                    } else if next_indent == map_indent && self.next_line_is_seq_dash()? {
                        // YAML indentless sequence nested under a mapping key (`parameters:\n- ...`)
                        self.parse_block_node(map_indent)?
                    } else {
                        DocValue::Null
                    }
                }
            } else {
                self.parse_inline_value(map_indent)?
            };
            self.register_anchor(anchor, &val)?;

            if !is_quoted && key == "<<" {
                self.collect_merge_value(val, &mut merged_entries)?;
            } else {
                upsert_entry(&mut entries, key, val);
            }
        }

        if !merged_entries.is_empty() {
            for (mk, mv) in merged_entries {
                if !entries.iter().any(|(ek, _)| ek == &mk) {
                    entries.push((mk, mv));
                }
            }
        }
        Ok(DocValue::Object(entries))
    }

    fn next_line_is_seq_dash(&mut self) -> Result<bool, String> {
        let saved = self.save();
        let _ = self.advance_to_line_content()?;
        let yes = !self.at_doc_end_or_eof() && self.is_seq_dash();
        self.restore(saved);
        Ok(yes)
    }

    /// Scans a single-line implicit mapping key followed by `:`. Restores cursor and returns
    /// `Ok(None)` if a newline occurs inside a quoted scalar or if no valid mapping `:` follows.
    fn try_scan_map_key(&mut self, in_flow: bool) -> Result<Option<(String, bool)>, String> {
        let saved = self.save();
        match self.peek() {
            Some(b'"') => {
                if let Some(s) = self.try_parse_single_line_double_quoted()? {
                    self.skip_hspace();
                    if self.peek() == Some(b':')
                        && (in_flow || matches!(self.peek_at(1), None | Some(b' ' | b'\t' | b'\r' | b'\n')))
                    {
                        self.advance_char();
                        return Ok(Some((s, true)));
                    }
                }
                self.restore(saved);
                Ok(None)
            }
            Some(b'\'') => {
                if let Some(s) = self.try_parse_single_line_single_quoted() {
                    self.skip_hspace();
                    if self.peek() == Some(b':')
                        && (in_flow || matches!(self.peek_at(1), None | Some(b' ' | b'\t' | b'\r' | b'\n')))
                    {
                        self.advance_char();
                        return Ok(Some((s, true)));
                    }
                }
                self.restore(saved);
                Ok(None)
            }
            Some(b'{' | b'[' | b'}' | b']' | b',' | b'|' | b'>' | b'&' | b'*' | b'#') | None => Ok(None),
            Some(_) if !in_flow && self.is_seq_dash() => Ok(None),
            Some(_) => {
                let mut key = String::new();
                let mut prev_space = false;
                while let Some(b) = self.peek() {
                    if matches!(b, b'\r' | b'\n') {
                        break;
                    }
                    if in_flow && matches!(b, b',' | b'[' | b']' | b'{' | b'}') {
                        break;
                    }
                    if b == b'#' && prev_space {
                        break;
                    }
                    if b == b':' {
                        let next = self.peek_at(1);
                        let valid_after_colon = matches!(next, None | Some(b' ' | b'\t' | b'\r' | b'\n'))
                            || (in_flow && matches!(next, Some(b',' | b']' | b'}')));
                        if valid_after_colon {
                            self.advance_char(); // consume ':'
                            return Ok(Some((key.trim().to_string(), false)));
                        }
                    }
                    prev_space = matches!(b, b' ' | b'\t');
                    key.push(self.advance_char().unwrap());
                }
                self.restore(saved);
                Ok(None)
            }
        }
    }

    fn parse_inline_value(&mut self, parent_indent: usize) -> Result<DocValue, String> {
        let val = match self.peek() {
            Some(b'*') => {
                self.advance_char();
                let name = self.read_anchor_name()?;
                let target = self.expand_alias(&name)?;
                self.consume_eol_and_comment()?;
                target
            }
            Some(b'{') => {
                let v = self.parse_flow_map()?;
                self.consume_eol_and_comment()?;
                v
            }
            Some(b'[') => {
                let v = self.parse_flow_seq()?;
                self.consume_eol_and_comment()?;
                v
            }
            Some(b'|' | b'>') => self.parse_block_scalar(parent_indent)?,
            Some(b'"') => {
                let s = self.parse_double_quoted()?;
                self.consume_eol_and_comment()?;
                DocValue::Str(s)
            }
            Some(b'\'') => {
                let s = self.parse_single_quoted()?;
                self.consume_eol_and_comment()?;
                DocValue::Str(s)
            }
            _ => {
                let raw = self.read_plain_line_scalar();
                self.consume_eol_and_comment()?;
                classify_plain_scalar(&raw)
            }
        };
        Ok(val)
    }

    fn read_plain_line_scalar(&mut self) -> String {
        let mut out = String::new();
        let mut prev_space = false;
        while let Some(b) = self.peek() {
            if matches!(b, b'\r' | b'\n') {
                break;
            }
            if b == b'#' && prev_space {
                break;
            }
            prev_space = matches!(b, b' ' | b'\t');
            out.push(self.advance_char().unwrap());
        }
        out.trim().to_string()
    }

    fn skip_flow_ws(&mut self) {
        loop {
            while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                self.advance_char();
            }
            if self.peek() == Some(b'#') {
                self.skip_to_eol();
                continue;
            }
            break;
        }
    }

    fn parse_flow_value(&mut self) -> Result<DocValue, String> {
        self.deepen(|p| {
            p.take_nodes(1)?;
            p.skip_flow_ws();
            let anchor = p.parse_optional_anchor_and_tag()?;
            p.skip_flow_ws();
            let val = match p.peek() {
                Some(b'*') => {
                    p.advance_char();
                    let name = p.read_anchor_name()?;
                    p.expand_alias(&name)?
                }
                Some(b'{') => p.parse_flow_map()?,
                Some(b'[') => p.parse_flow_seq()?,
                Some(b'"') => DocValue::Str(p.parse_double_quoted()?),
                Some(b'\'') => DocValue::Str(p.parse_single_quoted()?),
                Some(_) => {
                    let mut out = String::new();
                    let mut prev_space = false;
                    while let Some(b) = p.peek() {
                        if matches!(b, b',' | b']' | b'}' | b'\r' | b'\n') {
                            break;
                        }
                        if b == b'#' && prev_space {
                            break;
                        }
                        prev_space = matches!(b, b' ' | b'\t');
                        out.push(p.advance_char().unwrap());
                    }
                    classify_plain_scalar(out.trim())
                }
                None => return Err(p.err("unexpected end of input inside flow collection")),
            };
            p.register_anchor(anchor, &val)?;
            Ok(val)
        })
    }

    fn parse_flow_seq(&mut self) -> Result<DocValue, String> {
        self.advance_char(); // '['
        let mut items = Vec::new();
        loop {
            self.skip_flow_ws();
            if self.peek() == Some(b']') {
                self.advance_char();
                return Ok(DocValue::Array(items));
            }
            // Compact single-pair mapping inside flow sequence (`[ a: 1 ]`) or standard flow value.
            if let Some((key, is_quoted)) = self.try_scan_map_key(true)? {
                self.take_nodes(1)?;
                let v = self.parse_flow_value()?;
                if !is_quoted && key == "<<" {
                    let mut merged = Vec::new();
                    self.collect_merge_value(v, &mut merged)?;
                    items.push(DocValue::Object(merged));
                } else {
                    items.push(DocValue::Object(vec![(key, v)]));
                }
            } else {
                items.push(self.parse_flow_value()?);
            }
            self.skip_flow_ws();
            match self.peek() {
                Some(b',') => {
                    self.advance_char();
                }
                Some(b']') => {
                    self.advance_char();
                    return Ok(DocValue::Array(items));
                }
                _ => return Err(self.err("expected ',' or ']' in flow sequence")),
            }
        }
    }

    fn parse_flow_map(&mut self) -> Result<DocValue, String> {
        self.advance_char(); // '{'
        let mut entries = Vec::new();
        let mut merged_entries = Vec::new();
        loop {
            self.skip_flow_ws();
            if self.peek() == Some(b'}') {
                self.advance_char();
                break;
            }
            let Some((key, is_quoted)) = self.try_scan_map_key(true)? else {
                return Err(self.err("expected 'key: value' in flow mapping"));
            };
            self.take_nodes(1)?;
            self.skip_flow_ws();
            let val = if matches!(self.peek(), Some(b',' | b'}')) {
                DocValue::Null
            } else {
                self.parse_flow_value()?
            };
            if !is_quoted && key == "<<" {
                self.collect_merge_value(val, &mut merged_entries)?;
            } else {
                upsert_entry(&mut entries, key, val);
            }
            self.skip_flow_ws();
            match self.peek() {
                Some(b',') => {
                    self.advance_char();
                }
                Some(b'}') => {
                    self.advance_char();
                    break;
                }
                _ => return Err(self.err("expected ',' or '}' in flow mapping")),
            }
        }
        for (mk, mv) in merged_entries {
            if !entries.iter().any(|(ek, _)| ek == &mk) {
                entries.push((mk, mv));
            }
        }
        Ok(DocValue::Object(entries))
    }

    fn try_parse_single_line_single_quoted(&mut self) -> Option<String> {
        self.advance_char(); // '\''
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if matches!(b, b'\r' | b'\n') {
                return None;
            }
            let ch = self.advance_char()?;
            if ch == '\'' {
                if self.peek() == Some(b'\'') {
                    self.advance_char();
                    out.push('\'');
                } else {
                    return Some(out);
                }
            } else {
                out.push(ch);
            }
        }
        None
    }

    fn try_parse_single_line_double_quoted(&mut self) -> Result<Option<String>, String> {
        let start_line = self.line;
        self.advance_char(); // '"'
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if matches!(b, b'\r' | b'\n') {
                return Ok(None);
            }
            let ch = self.advance_char().unwrap();
            if ch == '"' {
                return Ok((self.line == start_line).then_some(out));
            }
            if ch == '\\' {
                if matches!(self.peek(), None | Some(b'\r' | b'\n')) {
                    return Ok(None);
                }
                let esc = self.advance_char().unwrap();
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    '0' => out.push('\0'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000C}'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'x' => {
                        let Ok(code) = self.read_hex_digits(2) else { return Ok(None) };
                        let Some(decoded) = char::from_u32(code) else { return Ok(None) };
                        out.push(decoded);
                    }
                    'u' => {
                        let Ok(cp) = self.read_hex_digits(4) else { return Ok(None) };
                        let decoded = if (0xD800..=0xDBFF).contains(&cp) {
                            if self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u") {
                                self.advance_char();
                                self.advance_char();
                                let Ok(lo) = self.read_hex_digits(4) else { return Ok(None) };
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return Ok(None);
                                }
                                0x10000 + (((cp - 0xD800) << 10) | (lo - 0xDC00))
                            } else {
                                return Ok(None);
                            }
                        } else {
                            cp
                        };
                        let Some(c) = char::from_u32(decoded) else { return Ok(None) };
                        out.push(c);
                    }
                    'U' => {
                        let Ok(code) = self.read_hex_digits(8) else { return Ok(None) };
                        let Some(decoded) = char::from_u32(code) else { return Ok(None) };
                        out.push(decoded);
                    }
                    other => out.push(other),
                }
            } else {
                out.push(ch);
            }
        }
        Ok(None)
    }

    fn parse_single_quoted(&mut self) -> Result<String, String> {
        self.advance_char(); // '\''
        let mut out = String::new();
        while let Some(ch) = self.advance_char() {
            if ch == '\'' {
                if self.peek() == Some(b'\'') {
                    self.advance_char();
                    out.push('\'');
                } else {
                    return Ok(out);
                }
            } else {
                out.push(ch);
            }
        }
        Err(self.err("unterminated single-quoted YAML string"))
    }

    fn parse_double_quoted(&mut self) -> Result<String, String> {
        self.advance_char(); // '"'
        let mut out = String::new();
        while let Some(ch) = self.advance_char() {
            if ch == '"' {
                return Ok(out);
            }
            if ch == '\\' {
                let esc = self.advance_char().ok_or_else(|| self.err("unterminated escape in double-quoted string"))?;
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    '0' => out.push('\0'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000C}'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '\n' => {
                        while matches!(self.peek(), Some(b' ' | b'\t')) {
                            self.advance_char();
                        }
                    }
                    '\r' => {
                        if self.peek() == Some(b'\n') {
                            self.advance_char();
                        }
                        while matches!(self.peek(), Some(b' ' | b'\t')) {
                            self.advance_char();
                        }
                    }
                    'x' => {
                        let code = self.read_hex_digits(2)?;
                        out.push(char::from_u32(code).ok_or_else(|| self.err("invalid \\x escape"))?);
                    }
                    'u' => {
                        let cp = self.read_hex_digits(4)?;
                        let decoded = if (0xD800..=0xDBFF).contains(&cp) {
                            if self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u") {
                                self.advance_char();
                                self.advance_char();
                                let lo = self.read_hex_digits(4)?;
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return Err(self.err("invalid UTF-16 low surrogate"));
                                }
                                0x10000 + (((cp - 0xD800) << 10) | (lo - 0xDC00))
                            } else {
                                return Err(self.err("unpaired UTF-16 high surrogate"));
                            }
                        } else {
                            cp
                        };
                        out.push(char::from_u32(decoded).ok_or_else(|| self.err("invalid \\u escape"))?);
                    }
                    'U' => {
                        let code = self.read_hex_digits(8)?;
                        out.push(char::from_u32(code).ok_or_else(|| self.err("invalid \\U escape"))?);
                    }
                    other => out.push(other),
                }
            } else {
                out.push(ch);
            }
        }
        Err(self.err("unterminated double-quoted YAML string"))
    }

    fn read_hex_digits(&mut self, count: usize) -> Result<u32, String> {
        let mut acc = 0u32;
        for _ in 0..count {
            let b = self.peek().ok_or_else(|| self.err("incomplete hex escape"))?;
            let d = hex_val(b).ok_or_else(|| self.err("invalid hex digit in escape"))?;
            self.advance_char();
            acc = (acc << 4) | (d as u32);
        }
        Ok(acc)
    }

    fn parse_block_scalar(&mut self, parent_indent: usize) -> Result<DocValue, String> {
        let folded = self.advance_char() == Some('>');
        #[derive(Clone, Copy)]
        enum Chomp {
            Clip,
            Strip,
            Keep,
        }
        let mut chomp = Chomp::Clip;
        let mut explicit_indent: Option<usize> = None;
        for _ in 0..2 {
            match self.peek() {
                Some(b'-') => {
                    self.advance_char();
                    chomp = Chomp::Strip;
                }
                Some(b'+') => {
                    self.advance_char();
                    chomp = Chomp::Keep;
                }
                Some(d @ b'1'..=b'9') => {
                    self.advance_char();
                    explicit_indent = Some(parent_indent + (d - b'0') as usize);
                }
                _ => break,
            }
        }
        self.consume_eol_and_comment()?;

        // Collect raw lines belonging to this block scalar.
        let mut raw_lines: Vec<(usize, String)> = Vec::new();
        let mut content_indent: Option<usize> = explicit_indent;
        while self.pos < self.bytes.len() {
            if self.starts_with_doc_marker(b"---") || self.starts_with_doc_marker(b"...") {
                break;
            }
            let line_saved = self.save();
            let mut spaces = 0usize;
            while self.peek() == Some(b' ') {
                if let Some(req) = content_indent {
                    if spaces >= req {
                        break;
                    }
                }
                self.advance_char();
                spaces += 1;
            }
            let rest_start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'\n' {
                    break;
                }
                self.advance_char();
            }
            let mut line_text = self.src[rest_start..self.pos].trim_end_matches('\r').to_string();
            if self.peek() == Some(b'\n') {
                self.advance_char();
            }

            if line_text.is_empty() && content_indent.is_none_or(|req| spaces < req) {
                // Blank line inside or trailing the block scalar.
                raw_lines.push((spaces, String::new()));
                continue;
            }
            let req = match content_indent {
                Some(r) => r,
                None => {
                    if spaces <= parent_indent {
                        self.restore(line_saved);
                        break;
                    }
                    content_indent = Some(spaces);
                    spaces
                }
            };
            if spaces < req {
                self.restore(line_saved);
                break;
            }
            if explicit_indent.is_none() && spaces > req {
                // Re-prepend extra indentation spaces beyond `req` that the initial scan consumed.
                line_text = format!("{}{}", " ".repeat(spaces - req), line_text);
            }
            raw_lines.push((req, line_text));
        }

        // Count trailing empty lines for chomping.
        let mut trailing_empty = 0usize;
        while raw_lines.last().is_some_and(|(_, s)| s.is_empty()) {
            raw_lines.pop();
            trailing_empty += 1;
        }
        if raw_lines.is_empty() {
            let empty = match chomp {
                Chomp::Keep => "\n".repeat(trailing_empty),
                Chomp::Clip | Chomp::Strip => String::new(),
            };
            return Ok(DocValue::Str(empty));
        }

        let mut body = String::new();
        if !folded {
            for (idx, (_, line)) in raw_lines.iter().enumerate() {
                if idx > 0 {
                    body.push('\n');
                }
                body.push_str(line);
            }
        } else {
            // Folded (`>`): single line breaks between non-indented text lines fold into spaces;
            // blank lines and more-indented lines keep line breaks.
            let mut i = 0;
            while i < raw_lines.len() {
                let line = &raw_lines[i].1;
                body.push_str(line);
                if i + 1 < raw_lines.len() {
                    let cur_more = line.starts_with(' ') || line.starts_with('\t');
                    let next_line = &raw_lines[i + 1].1;
                    if line.is_empty() || next_line.is_empty() || cur_more || next_line.starts_with(' ') || next_line.starts_with('\t') {
                        body.push('\n');
                    } else {
                        body.push(' ');
                    }
                }
                i += 1;
            }
        }

        match chomp {
            Chomp::Strip => {}
            Chomp::Clip => body.push('\n'),
            Chomp::Keep => {
                body.push('\n');
                for _ in 0..trailing_empty {
                    body.push('\n');
                }
            }
        }
        Ok(DocValue::Str(body))
    }
}

fn classify_plain_scalar(s: &str) -> DocValue {
    match s {
        "" | "null" | "Null" | "NULL" | "~" => DocValue::Null,
        "true" | "True" | "TRUE" => DocValue::Bool(true),
        "false" | "False" | "FALSE" => DocValue::Bool(false),
        _ => {
            if let Ok(i) = s.parse::<i64>() {
                DocValue::Number(i as f64)
            } else if is_yaml_float_token(s) {
                if let Ok(f) = s.parse::<f64>() {
                    if f.is_finite() {
                        return DocValue::Number(f);
                    }
                }
                DocValue::Str(s.to_string())
            } else {
                DocValue::Str(s.to_string())
            }
        }
    }
}

fn is_yaml_float_token(s: &str) -> bool {
    let body = s.strip_prefix(['+', '-']).unwrap_or(s);
    !body.is_empty()
        && body.bytes().any(|b| matches!(b, b'.' | b'e' | b'E'))
        && body.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'))
}
