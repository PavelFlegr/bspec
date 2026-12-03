//! Validation of values written through the web API.
//!
//! The DB stores spec fragments as text and `Db::render_layer_bspec` pastes them into
//! generated `.bspec` source, so every fragment must match the grammar of the slot it is
//! rendered into. Otherwise a value like `true }\n}\nlayer zzz` rewrites the whole spec.

use crate::lexer::{Lexer, TokenKind};
use crate::parser;

/// A plain identifier that is not a keyword (e.g. a layer, rule, or state name).
pub fn identifier(field: &str, value: &str) -> Result<(), String> {
    if is_identifier(value) {
        Ok(())
    } else {
        Err(format!("{} must be an identifier (letters, digits, '_'; not a keyword), got {:?}", field, value))
    }
}

/// Comma-separated identifiers; empty is allowed for optional lists.
pub fn identifier_list(field: &str, value: &str) -> Result<(), String> {
    for item in list_items(value) {
        identifier(field, item)?;
    }
    Ok(())
}

/// Comma-separated `Name` or `System.Name` items (e.g. `calls` lists).
pub fn qualified_name_list(field: &str, value: &str) -> Result<(), String> {
    for item in list_items(value) {
        qualified_name(field, item)?;
    }
    Ok(())
}

pub fn qualified_name(field: &str, value: &str) -> Result<(), String> {
    let parts: Vec<&str> = value.split('.').collect();
    if parts.len() <= 2 && parts.iter().all(|p| is_identifier(p)) {
        Ok(())
    } else {
        Err(format!("{} must be `Name` or `System.Name`, got {:?}", field, value))
    }
}

/// Index columns: field names, where `state` is also allowed.
pub fn field_name_list(field: &str, value: &str) -> Result<(), String> {
    if list_items(value).next().is_none() {
        return Err(format!("{} must list at least one column", field));
    }
    for item in list_items(value) {
        if item != "state" {
            identifier(field, item)?;
        }
    }
    Ok(())
}

/// A resource field type: `[pii|secret] [ref] TypeName`.
pub fn field_type(value: &str) -> Result<(), String> {
    no_control_chars("field_type", value)?;
    let mut words: Vec<&str> = value.split_whitespace().collect();
    if matches!(words.first(), Some(&("pii" | "secret"))) {
        words.remove(0);
    }
    type_words("field_type", &words, value)
}

/// An action return type: empty (void) or `[ref] TypeName`.
pub fn return_type(value: &str) -> Result<(), String> {
    no_control_chars("return_type", value)?;
    let words: Vec<&str> = value.split_whitespace().collect();
    if words.is_empty() {
        return Ok(());
    }
    type_words("return_type", &words, value)
}

/// An optional identifier (e.g. an idempotency key parameter).
pub fn optional_identifier(field: &str, value: &str) -> Result<(), String> {
    if value.trim().is_empty() {
        Ok(())
    } else {
        identifier(field, value.trim())
    }
}

/// A branch subcode is rendered inside `"..."`, and bspec strings have no escapes.
pub fn subcode(value: &str) -> Result<(), String> {
    if value.chars().any(|c| c == '"' || c.is_control()) {
        Err("subcode must not contain '\"' or control characters".to_string())
    } else {
        Ok(())
    }
}

/// The item of a delegation, checked against the kind it is rendered as.
pub fn delegation_item(kind: &str, name: &str, categories: &str) -> Result<(), String> {
    match kind {
        "action" => {
            qualified_name("item_name", name)?;
            if list_items(categories).next().is_none() {
                return Err("an action delegation needs at least one category".to_string());
            }
            identifier_list("categories", categories)
        }
        "event" => qualified_name("item_name", name),
        "state" => match name.split_once('.') {
            Some((res, state)) if is_identifier(res) && is_identifier(state) => Ok(()),
            _ => Err(format!("state delegation must be `Resource.State`, got {:?}", name)),
        },
        _ => Err(format!("item_kind must be action, event or state, got {:?}", kind)),
    }
}

/// A rule body: exactly one bspec expression.
pub fn expression(field: &str, value: &str) -> Result<(), String> {
    no_control_chars(field, value)?;
    parser::check_expr_fragment(value).map_err(|e| format!("invalid {}: {}", field, e))
}

/// A flow body: statements of one `{ ... }` block (empty is allowed).
pub fn statements(field: &str, value: &str) -> Result<(), String> {
    no_control_chars(field, value)?;
    parser::check_stmts_fragment(value).map_err(|e| format!("invalid {}: {}", field, e))
}

/// Rejects control characters other than tab and line breaks. They have no place in spec
/// text, and a NUL in particular once let a comment end early when the text was read back
/// through a C string, turning the rest of a fragment into live spec source.
fn no_control_chars(field: &str, value: &str) -> Result<(), String> {
    match value.chars().find(|c| c.is_control() && !matches!(c, '\t' | '\n' | '\r')) {
        Some(c) => Err(format!("{} must not contain control character U+{:04X}", field, c as u32)),
        None => Ok(()),
    }
}

fn type_words(field: &str, words: &[&str], original: &str) -> Result<(), String> {
    let name_ok = match words {
        [name] => is_identifier(name),
        ["ref", name] => is_identifier(name),
        _ => false,
    };
    if name_ok {
        Ok(())
    } else {
        Err(format!("{} must be `[ref] TypeName`, got {:?}", field, original))
    }
}

fn list_items(value: &str) -> impl Iterator<Item = &str> {
    let trimmed = value.trim();
    let items = if trimmed.is_empty() { None } else { Some(trimmed.split(',').map(str::trim)) };
    items.into_iter().flatten()
}

/// Checks characters directly (rather than lexing) so comments or other trailing
/// text can never hide behind a valid-looking token.
fn is_identifier(value: &str) -> bool {
    let mut chars = value.chars();
    let starts_ok = matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_');
    if !starts_ok || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return false;
    }
    // Keywords lex as their own tokens, so they cannot be used as names.
    matches!(Lexer::new(value, 0).next_token().kind, TokenKind::Ident(_))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifiers_reject_injection_and_keywords() {
        assert!(identifier("name", "Account_2").is_ok());
        assert!(identifier("name", "layer").is_err());
        assert!(identifier("name", "a b").is_err());
        assert!(identifier("name", "a /*").is_err());
        assert!(identifier("name", "").is_err());
    }

    #[test]
    fn rule_bodies_must_be_one_expression() {
        assert!(expression("body", "x.balance >= 0 and true").is_ok());
        assert!(expression("body", "true }\n}\nlayer zzz").is_err());
        assert!(expression("body", "true } rule evil { false").is_err());
        assert!(expression("body", "true /*").is_err());
    }

    #[test]
    fn control_characters_are_rejected_but_whitespace_is_not() {
        assert!(expression("body", "true /* \u{0} */").is_err());
        assert!(expression("body", "true // a\u{1}b").is_err());
        assert!(statements("body_txt", "acc.balance = 1 // \u{7f}").is_err());
        assert!(expression("body", "true and\r\n\tfalse").is_ok());
        assert!(field_type("ref\u{b}Account").is_err());
    }

    #[test]
    fn flow_bodies_must_stay_inside_their_block() {
        assert!(statements("body_txt", "").is_ok());
        assert!(statements("body_txt", "acc.balance = 1").is_ok());
        assert!(statements("body_txt", "acc.balance = 1 }\n}\nlayer zzz {").is_err());
    }

    #[test]
    fn lists_and_types() {
        assert!(identifier_list("faults", "").is_ok());
        assert!(identifier_list("faults", "Timeout, Down").is_ok());
        assert!(identifier_list("faults", "Timeout, } x").is_err());
        assert!(qualified_name_list("calls", "Ledger.Post, Notify").is_ok());
        assert!(qualified_name_list("calls", "a.b.c").is_err());
        assert!(field_type("pii ref Account").is_ok());
        assert!(field_type("int }").is_err());
        assert!(return_type("").is_ok());
        assert!(subcode("E42").is_ok());
        assert!(subcode("x\") }").is_err());
        assert!(delegation_item("state", "Account.Frozen", "").is_ok());
        assert!(delegation_item("action", "Pay", "").is_err());
        // Events of a system are delegated by their qualified name.
        assert!(delegation_item("event", "Pay.Settled", "").is_ok());
        assert!(delegation_item("event", "Pay.", "").is_err());
    }
}
