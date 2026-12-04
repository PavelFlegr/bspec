//! Minimal flat JSON object parser (zero external crates) for web API request bodies.

use std::collections::HashMap;

pub(super) enum JsonVal {
    Str(String),
    Num(i64),
    Bool(bool),
    Null,
}

/// Parses a flat JSON object `{"key": scalar, ...}`. Values must be strings, integers,
/// booleans or null; anything else (nested values, fractions, trailing garbage) is an error.
pub(super) fn parse_json_object(text: &str) -> Result<HashMap<String, JsonVal>, String> {
    let mut parser = JsonParser { text, pos: 0 };
    let mut map = HashMap::new();
    parser.expect_byte(b'{')?;
    if !parser.eat_byte(b'}') {
        loop {
            let key = parser.parse_string()?;
            parser.expect_byte(b':')?;
            let value = parser.parse_scalar()?;
            map.insert(key, value);
            if parser.eat_byte(b',') {
                continue;
            }
            parser.expect_byte(b'}')?;
            break;
        }
    }
    parser.skip_ws();
    if parser.pos != text.len() {
        return Err("unexpected trailing data after JSON object".to_string());
    }
    Ok(map)
}

struct JsonParser<'a> {
    text: &'a str,
    pos: usize,
}

impl JsonParser<'_> {
    fn bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn eat_byte(&mut self, expected: u8) -> bool {
        self.skip_ws();
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        if self.eat_byte(expected) {
            Ok(())
        } else {
            Err(format!("expected '{}' in JSON at byte {}", expected as char, self.pos))
        }
    }

    fn parse_scalar(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => Ok(JsonVal::Str(self.parse_string()?)),
            Some(b't') => self.parse_literal("true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_literal("false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_literal("null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_integer(),
            Some(_) => Err(format!("unsupported JSON value at byte {}", self.pos)),
            None => Err("unexpected end of JSON".to_string()),
        }
    }

    fn parse_literal(&mut self, word: &str, value: JsonVal) -> Result<JsonVal, String> {
        if self.text[self.pos..].starts_with(word) {
            self.pos += word.len();
            Ok(value)
        } else {
            Err(format!("invalid JSON literal at byte {}", self.pos))
        }
    }

    fn parse_integer(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.pos == digits_start {
            return Err(format!("invalid JSON integer at byte {}", start));
        }
        if self.bytes()[digits_start] == b'0' && self.pos - digits_start > 1 {
            return Err(format!("leading zeros are not allowed in JSON numbers (byte {})", start));
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(format!("only integer JSON numbers are supported (byte {})", start));
        }
        let n: i64 = self.text[start..self.pos]
            .parse()
            .map_err(|_| format!("invalid JSON integer at byte {}", start))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' in JSON at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        loop {
            // Copy the run of plain characters up to the next quote or escape. Both are
            // ASCII, so the slice boundaries always fall on UTF-8 character boundaries.
            let run_start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'"' || b == b'\\' {
                    break;
                }
                if b < 0x20 {
                    return Err("unescaped control character in JSON string".to_string());
                }
                self.pos += 1;
            }
            out.push_str(&self.text[run_start..self.pos]);
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.pos += 1;
                    out.push(self.parse_escape()?);
                }
                _ => return Err("unterminated JSON string".to_string()),
            }
        }
    }

    /// Decodes the escape after a backslash, including `\uXXXX` surrogate pairs.
    fn parse_escape(&mut self) -> Result<char, String> {
        let Some(esc) = self.peek() else {
            return Err("unterminated JSON escape".to_string());
        };
        self.pos += 1;
        let ch = match esc {
            b'"' => '"',
            b'\\' => '\\',
            b'/' => '/',
            b'b' => '\u{08}',
            b'f' => '\u{0C}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let first = self.parse_hex4()?;
                if (0xD800..0xDC00).contains(&first) {
                    if !self.text[self.pos..].starts_with("\\u") {
                        return Err("unpaired UTF-16 surrogate in JSON string".to_string());
                    }
                    self.pos += 2;
                    let second = self.parse_hex4()?;
                    if !(0xDC00..0xE000).contains(&second) {
                        return Err("invalid UTF-16 surrogate pair in JSON string".to_string());
                    }
                    let code = 0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00);
                    char::from_u32(code).ok_or("invalid JSON \\u escape")?
                } else {
                    char::from_u32(first).ok_or("unpaired UTF-16 surrogate in JSON string")?
                }
            }
            _ => return Err(format!("invalid JSON escape '\\{}'", esc as char)),
        };
        Ok(ch)
    }

    fn parse_hex4(&mut self) -> Result<u32, String> {
        let digits = self.text.get(self.pos..self.pos + 4).ok_or("truncated JSON \\u escape")?;
        if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid JSON \\u escape".to_string());
        }
        self.pos += 4;
        Ok(u32::from_str_radix(digits, 16).map_err(|_| "invalid JSON \\u escape")?)
    }
}

pub(super) fn req_str(m: &HashMap<String, JsonVal>, k: &str) -> Result<String, String> {
    match m.get(k) {
        Some(JsonVal::Str(s)) => Ok(s.clone()),
        _ => Err(format!("missing string field '{}'", k)),
    }
}

pub(super) fn opt_str(m: &HashMap<String, JsonVal>, k: &str) -> Option<String> {
    match m.get(k) {
        Some(JsonVal::Str(s)) => Some(s.clone()),
        _ => None,
    }
}

pub(super) fn opt_nullable_str(m: &HashMap<String, JsonVal>, k: &str) -> Result<Option<String>, String> {
    match m.get(k) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(format!("'{}' must be a string or null", k)),
    }
}

pub(super) fn req_i64(m: &HashMap<String, JsonVal>, k: &str) -> Result<i64, String> {
    match m.get(k) {
        Some(JsonVal::Num(n)) => Ok(*n),
        _ => Err(format!("missing integer field '{}'", k)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc8259_integers_reject_leading_zeros_while_allowing_zero_and_minus_zero() {
        assert_eq!(req_i64(&parse_json_object("{\"n\":0}").unwrap(), "n").unwrap(), 0);
        assert_eq!(req_i64(&parse_json_object("{\"n\":-0}").unwrap(), "n").unwrap(), 0);
        assert_eq!(req_i64(&parse_json_object("{\"n\":42}").unwrap(), "n").unwrap(), 42);
        assert_eq!(req_i64(&parse_json_object("{\"n\":-42}").unwrap(), "n").unwrap(), -42);

        for bad in ["{\"n\":00}", "{\"n\":007}", "{\"n\":-00}", "{\"n\":-01}", "{\"n\":-}"] {
            assert!(parse_json_object(bad).is_err(), "accepted invalid JSON integer: {}", bad);
        }
    }
}
