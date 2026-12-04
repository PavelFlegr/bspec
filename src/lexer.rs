use crate::ast::SrcLoc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Eof,
    Error(String),

    Ident(String),
    /// Unsigned literal magnitude, at most 2^63 so that `-9223372036854775808` is writable.
    Int(u64),
    Str(String),

    Group,
    In,
    Subsystem,
    System,
    Calls,
    Import,
    Layer,
    Refines,
    Refine,
    Map,
    Delegate,
    To,
    State,
    Resource,
    States,
    Initial,
    Ref,
    Relation,
    Rule,
    Liveness,
    Permission,
    On,
    Action,
    Event,
    Faults,
    Spawns,
    Spawn,
    Call,
    Fn,
    Create,
    Upsert,
    Delete,
    Query,
    Index,
    Unique,
    Let,
    If,
    Else,
    For,
    Return,
    Tx,
    Locks,
    Idempotent,
    Serialized,
    TimeoutKw,
    Retries,
    BestEffort,
    Try,
    Pii,
    When,
    Assume,
    Forall,
    Exists,
    And,
    Or,
    True,
    False,

    LBrace,
    RBrace,
    LParen,
    RParen,
    Comma,
    Colon,
    Dot,
    Arrow,
    FatArrow,
    LeadsTo,
    Pipe,
    Eq,
    Neq,
    Le,
    Ge,
    Lt,
    Gt,
    Assign,
    Bang,
    Plus,
    Minus,
    Star,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub loc: SrcLoc,
}

/// Largest literal magnitude: |i64::MIN|. The parser rejects it unless it is negated.
pub const MAX_INT_LITERAL: u64 = 1 << 63;

pub struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    file: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str, file: usize) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            file,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<u8> {
        self.bytes.get(self.pos + 1).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
            self.col = 1;
        } else if b & 0xC0 != 0x80 {
            // Count characters, not bytes: UTF-8 continuation bytes don't start a new column.
            self.col += 1;
        }
        Some(b)
    }

    /// Skips whitespace and comments. Returns the start of a `/* ...` comment that runs to
    /// the end of the input: silently treating it as closed would drop the rest of the file.
    fn skip_ws_and_comments(&mut self) -> Result<(), SrcLoc> {
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | b'\r' | b'\n') => {
                    self.advance();
                }
                Some(b'/') if self.peek_next() == Some(b'/') => {
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.advance();
                    }
                }
                Some(b'/') if self.peek_next() == Some(b'*') => {
                    let comment_start = self.loc();
                    self.advance();
                    self.advance();
                    loop {
                        match self.peek() {
                            None => return Err(comment_start),
                            Some(b'*') if self.peek_next() == Some(b'/') => {
                                self.advance();
                                self.advance();
                                break;
                            }
                            Some(_) => {
                                self.advance();
                            }
                        }
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    fn loc(&self) -> SrcLoc {
        SrcLoc {
            line: self.line,
            col: self.col,
            file: self.file,
        }
    }

    pub fn next_token(&mut self) -> Token {
        if let Err(comment_start) = self.skip_ws_and_comments() {
            return Token {
                kind: TokenKind::Error("unterminated block comment (missing '*/')".to_string()),
                loc: comment_start,
            };
        }
        let loc = self.loc();

        let Some(c) = self.peek() else {
            return Token {
                kind: TokenKind::Eof,
                loc,
            };
        };

        if c.is_ascii_alphabetic() || c == b'_' {
            let start = self.pos;
            while let Some(ch) = self.peek() {
                if ch.is_ascii_alphanumeric() || ch == b'_' {
                    self.advance();
                } else {
                    break;
                }
            }
            let text = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap_or("");
            let kind = match text {
                "group" => TokenKind::Group,
                "in" => TokenKind::In,
                "subsystem" => TokenKind::Subsystem,
                "system" => TokenKind::System,
                "calls" => TokenKind::Calls,
                "import" => TokenKind::Import,
                "layer" => TokenKind::Layer,
                "refines" => TokenKind::Refines,
                "refine" => TokenKind::Refine,
                "map" => TokenKind::Map,
                "delegate" => TokenKind::Delegate,
                "to" => TokenKind::To,
                "state" => TokenKind::State,
                "resource" => TokenKind::Resource,
                "states" => TokenKind::States,
                "initial" => TokenKind::Initial,
                "ref" => TokenKind::Ref,
                "relation" => TokenKind::Relation,
                "rule" => TokenKind::Rule,
                "liveness" => TokenKind::Liveness,
                "permission" => TokenKind::Permission,
                "on" => TokenKind::On,
                "action" => TokenKind::Action,
                "event" => TokenKind::Event,
                "fn" => TokenKind::Fn,
                "faults" => TokenKind::Faults,
                "spawns" => TokenKind::Spawns,
                "spawn" => TokenKind::Spawn,
                "call" => TokenKind::Call,
                "create" => TokenKind::Create,
                "upsert" => TokenKind::Upsert,
                "delete" => TokenKind::Delete,
                "query" | "find" => TokenKind::Query,
                "index" => TokenKind::Index,
                "unique" => TokenKind::Unique,
                "let" => TokenKind::Let,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "for" => TokenKind::For,
                "return" => TokenKind::Return,
                "tx" => TokenKind::Tx,
                "locks" => TokenKind::Locks,
                "idempotent" => TokenKind::Idempotent,
                "serialized" | "singleton" => TokenKind::Serialized,
                "timeout" => TokenKind::TimeoutKw,
                "retries" => TokenKind::Retries,
                "best_effort" => TokenKind::BestEffort,
                "try" => TokenKind::Try,
                "pii" | "secret" => TokenKind::Pii,
                "when" => TokenKind::When,
                "assume" => TokenKind::Assume,
                "forall" => TokenKind::Forall,
                "exists" => TokenKind::Exists,
                "and" => TokenKind::And,
                "or" => TokenKind::Or,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                _ => TokenKind::Ident(text.to_string()),
            };
            return Token { kind, loc };
        }

        if c.is_ascii_digit() {
            return Token {
                kind: self.lex_int(),
                loc,
            };
        }

        if c == b'"' {
            self.advance();
            let start = self.pos;
            let mut bad_ctrl: Option<u8> = None;
            while let Some(ch) = self.peek() {
                if ch == b'"' || ch == b'\n' {
                    break;
                }
                if ch == b'\r' && matches!(self.peek_next(), None | Some(b'\n')) {
                    break;
                }
                if (ch < 0x20 || ch == 0x7F) && bad_ctrl.is_none() {
                    bad_ctrl = Some(ch);
                }
                self.advance();
            }
            let text = std::str::from_utf8(&self.bytes[start..self.pos])
                .unwrap_or("")
                .to_string();
            let kind = if self.peek() == Some(b'"') {
                self.advance();
                if let Some(ctrl) = bad_ctrl {
                    TokenKind::Error(format!(
                        "control character U+{:04X} is not allowed in string literal",
                        ctrl as u32
                    ))
                } else {
                    TokenKind::Str(text)
                }
            } else {
                TokenKind::Error("unterminated string literal".to_string())
            };
            return Token { kind, loc };
        }

        self.advance();
        let kind = match c {
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b'.' => TokenKind::Dot,
            b'+' => TokenKind::Plus,
            b'*' => TokenKind::Star,
            b'|' => TokenKind::Pipe,
            b'~' => {
                if self.peek() == Some(b'>') {
                    self.advance();
                    TokenKind::LeadsTo
                } else {
                    TokenKind::Error("expected '>' after '~' for '~>'".to_string())
                }
            }
            b'-' => {
                if self.peek() == Some(b'>') {
                    self.advance();
                    TokenKind::Arrow
                } else {
                    TokenKind::Minus
                }
            }
            b'=' => {
                if self.peek() == Some(b'=') {
                    self.advance();
                    TokenKind::Eq
                } else if self.peek() == Some(b'>') {
                    self.advance();
                    TokenKind::FatArrow
                } else {
                    TokenKind::Assign
                }
            }
            b'!' => {
                if self.peek() == Some(b'=') {
                    self.advance();
                    TokenKind::Neq
                } else {
                    TokenKind::Bang
                }
            }
            b'<' => {
                if self.peek() == Some(b'=') {
                    self.advance();
                    TokenKind::Le
                } else {
                    TokenKind::Lt
                }
            }
            b'>' => {
                if self.peek() == Some(b'=') {
                    self.advance();
                    TokenKind::Ge
                } else {
                    TokenKind::Gt
                }
            }
            _ => {
                // Report the whole (possibly multi-byte) character and skip all of its bytes.
                let ch = self.src[self.pos - 1..].chars().next().unwrap_or('?');
                for _ in 1..ch.len_utf8() {
                    self.advance();
                }
                TokenKind::Error(format!("unexpected character '{}'", ch))
            }
        };
        Token { kind, loc }
    }

    fn lex_int(&mut self) -> TokenKind {
        let mut magnitude: Option<u64> = Some(0);
        while let Some(ch) = self.peek() {
            if !ch.is_ascii_digit() {
                break;
            }
            magnitude = magnitude
                .and_then(|v| v.checked_mul(10))
                .and_then(|v| v.checked_add((ch - b'0') as u64))
                .filter(|&v| v <= MAX_INT_LITERAL);
            self.advance();
        }
        match magnitude {
            Some(v) => TokenKind::Int(v),
            None => TokenKind::Error(format!(
                "integer literal out of range (max {})",
                i64::MAX
            )),
        }
    }
}
