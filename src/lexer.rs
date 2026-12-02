use crate::ast::SrcLoc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Eof,
    Error(String),

    Ident(String),
    Int(i64),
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

pub struct Lexer<'a> {
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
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
        } else {
            self.col += 1;
        }
        Some(b)
    }

    fn skip_ws_and_comments(&mut self) {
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
                    self.advance();
                    self.advance();
                    while let Some(c) = self.peek() {
                        if c == b'*' && self.peek_next() == Some(b'/') {
                            self.advance();
                            self.advance();
                            break;
                        }
                        self.advance();
                    }
                }
                _ => break,
            }
        }
    }

    pub fn next_token(&mut self) -> Token {
        self.skip_ws_and_comments();
        let loc = SrcLoc {
            line: self.line,
            col: self.col,
        };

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
            let mut val: i64 = 0;
            while let Some(ch) = self.peek() {
                if ch.is_ascii_digit() {
                    val = val.saturating_mul(10).saturating_add((ch - b'0') as i64);
                    self.advance();
                } else {
                    break;
                }
            }
            return Token {
                kind: TokenKind::Int(val),
                loc,
            };
        }

        if c == b'"' {
            self.advance();
            let start = self.pos;
            while let Some(ch) = self.peek() {
                if ch == b'"' || ch == b'\n' {
                    break;
                }
                self.advance();
            }
            let text = std::str::from_utf8(&self.bytes[start..self.pos])
                .unwrap_or("")
                .to_string();
            let kind = if self.peek() == Some(b'"') {
                self.advance();
                TokenKind::Str(text)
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
            other => TokenKind::Error(format!("unexpected character '{}'", other as char)),
        };
        Token { kind, loc }
    }
}
