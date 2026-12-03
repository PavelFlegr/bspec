//! SMT-LIB2 text for one query, and the parsing of z3's model values.
//!
//! Every query runs in its own `(push 1)` ... `(pop 1)` scope of the long-lived z3 process,
//! declaring only the variables its assertions use (the verifier allocates thousands per
//! flow, most of them unused by any one query).

use std::fmt::Write as _;

use super::super::{BoolExpr, LinExpr, Model};

/// Closes a query's scope, dropping its declarations and assertions.
pub const END_QUERY: &str = "(pop 1)\n";

/// Commands sent once to a new z3 process.
pub const SESSION_SETUP: &str = "(set-option :print-success false)\n(set-option :produce-models true)\n(set-logic QF_LIA)\n";

/// One `check_sat` call: its assertions and the variables they use.
pub struct Query<'a> {
    num_bools: usize,
    num_ints: usize,
    assertions: &'a [BoolExpr],
    used_bools: Vec<usize>,
    used_ints: Vec<usize>,
}

impl<'a> Query<'a> {
    /// `None` if an assertion contains an overflowed expression (no value to send).
    pub fn new(num_bools: usize, num_ints: usize, assertions: &'a [BoolExpr]) -> Option<Self> {
        let mut used_bools = vec![false; num_bools];
        let mut used_ints = vec![false; num_ints];
        for a in assertions {
            if !mark_used(a, &mut used_bools, &mut used_ints) {
                return None;
            }
        }
        let indices = |used: Vec<bool>| used.iter().enumerate().filter(|(_, &u)| u).map(|(i, _)| i).collect();
        Some(Self {
            num_bools,
            num_ints,
            assertions,
            used_bools: indices(used_bools),
            used_ints: indices(used_ints),
        })
    }

    pub fn has_variables(&self) -> bool {
        !self.used_bools.is_empty() || !self.used_ints.is_empty()
    }

    /// Opens the query's scope, declares and asserts, and asks `(check-sat)`.
    pub fn script(&self) -> String {
        let mut out = String::with_capacity(64 * (self.assertions.len() + 4));
        out.push_str("(push 1)\n");
        for &b in &self.used_bools {
            let _ = writeln!(out, "(declare-const b{} Bool)", b);
        }
        for &i in &self.used_ints {
            let _ = writeln!(out, "(declare-const i{} Int)", i);
        }
        for a in self.assertions {
            out.push_str("(assert ");
            write_bool(&mut out, a);
            out.push_str(")\n");
        }
        out.push_str("(check-sat)\n");
        out
    }

    /// Bounds every used integer to i64 and checks again (within the query's scope).
    pub fn within_i64_script(&self) -> String {
        let mut out = String::new();
        for &i in &self.used_ints {
            let _ = writeln!(out, "(assert (<= (- {}) i{} {}))", 1u64 << 63, i, i64::MAX);
        }
        out.push_str("(check-sat)\n");
        out
    }

    /// Asks for the values of every used variable, bools first.
    pub fn get_value_command(&self) -> String {
        let mut out = String::from("(get-value (");
        for &b in &self.used_bools {
            let _ = write!(out, "b{} ", b);
        }
        for &i in &self.used_ints {
            let _ = write!(out, "i{} ", i);
        }
        out.push_str("))\n");
        out
    }

    /// Reads a `get-value` reply into a model (unused variables false / 0). `None` if a value
    /// does not fit (an integer outside i64) or the reply is not the expected shape.
    pub fn parse_model(&self, reply: &str) -> Option<Model> {
        let mut model = Model {
            bools: vec![false; self.num_bools],
            ints: vec![0; self.num_ints],
        };
        let tokens = tokenize(reply);
        let mut pos = 0;
        expect(&tokens, &mut pos, "(")?;
        while *tokens.get(pos)? != ")" {
            expect(&tokens, &mut pos, "(")?;
            let name = tokens.get(pos)?;
            pos += 1;
            let (kind, index) = name.split_at(1);
            let index: usize = index.parse().ok()?;
            match kind {
                "b" => *model.bools.get_mut(index)? = parse_bool(&tokens, &mut pos)?,
                "i" => *model.ints.get_mut(index)? = parse_int(&tokens, &mut pos)?,
                _ => return None,
            }
            expect(&tokens, &mut pos, ")")?;
        }
        Some(model)
    }
}

/// Marks the variables of `expr`; false if it contains an overflowed expression.
fn mark_used(expr: &BoolExpr, bools: &mut [bool], ints: &mut [bool]) -> bool {
    match expr {
        BoolExpr::True | BoolExpr::False => true,
        BoolExpr::Var(v) => {
            bools[*v] = true;
            true
        }
        BoolExpr::LeZero(e) => {
            for &(v, _) in &e.terms {
                ints[v] = true;
            }
            !e.overflowed
        }
        BoolExpr::Not(inner) => mark_used(inner, bools, ints),
        BoolExpr::And(items) | BoolExpr::Or(items) => items.iter().all(|e| mark_used(e, bools, ints)),
    }
}

fn write_bool(out: &mut String, expr: &BoolExpr) {
    match expr {
        BoolExpr::True => out.push_str("true"),
        BoolExpr::False => out.push_str("false"),
        BoolExpr::Var(v) => {
            let _ = write!(out, "b{}", v);
        }
        BoolExpr::LeZero(e) => write_le_zero(out, e),
        BoolExpr::Not(inner) => {
            out.push_str("(not ");
            write_bool(out, inner);
            out.push(')');
        }
        // `(and)` / `(or)` with no arguments are not valid SMT-LIB.
        BoolExpr::And(items) if items.is_empty() => out.push_str("true"),
        BoolExpr::Or(items) if items.is_empty() => out.push_str("false"),
        BoolExpr::And(items) | BoolExpr::Or(items) => {
            out.push_str(if matches!(expr, BoolExpr::And(_)) { "(and" } else { "(or" });
            for item in items {
                out.push(' ');
                write_bool(out, item);
            }
            out.push(')');
        }
    }
}

/// `sum(k*x) + c <= 0`, written as `sum(k*x) <= -c` with `-c` computed in i128 (so a constant
/// of `i64::MIN` stays exact; z3 itself has unbounded integers).
fn write_le_zero(out: &mut String, e: &LinExpr) {
    let bound = -(e.constant as i128);
    if e.terms.is_empty() {
        out.push_str(if bound >= 0 { "true" } else { "false" });
        return;
    }
    out.push_str("(<= ");
    if e.terms.len() > 1 {
        out.push_str("(+");
    }
    for &(v, k) in &e.terms {
        if e.terms.len() > 1 {
            out.push(' ');
        }
        if k == 1 {
            let _ = write!(out, "i{}", v);
        } else {
            out.push_str("(* ");
            write_int(out, k as i128);
            let _ = write!(out, " i{})", v);
        }
    }
    if e.terms.len() > 1 {
        out.push(')');
    }
    out.push(' ');
    write_int(out, bound);
    out.push(')');
}

/// SMT-LIB has no negative literals: `-5` is `(- 5)`.
fn write_int(out: &mut String, n: i128) {
    if n < 0 {
        let _ = write!(out, "(- {})", n.unsigned_abs());
    } else {
        let _ = write!(out, "{}", n);
    }
}

fn tokenize(text: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    let mut start = None;
    for (i, c) in text.char_indices() {
        if c == '(' || c == ')' || c.is_whitespace() {
            if let Some(s) = start.take() {
                tokens.push(&text[s..i]);
            }
            if !c.is_whitespace() {
                tokens.push(&text[i..i + 1]);
            }
        } else if start.is_none() {
            start = Some(i);
        }
    }
    if let Some(s) = start {
        tokens.push(&text[s..]);
    }
    tokens
}

fn expect(tokens: &[&str], pos: &mut usize, token: &str) -> Option<()> {
    (tokens.get(*pos)? == &token).then(|| *pos += 1)
}

fn parse_bool(tokens: &[&str], pos: &mut usize) -> Option<bool> {
    let value = match *tokens.get(*pos)? {
        "true" => true,
        "false" => false,
        _ => return None,
    };
    *pos += 1;
    Some(value)
}

/// `5` or `(- 5)`; `None` outside i64.
fn parse_int(tokens: &[&str], pos: &mut usize) -> Option<i64> {
    if tokens.get(*pos)? == &"(" {
        *pos += 1;
        expect(tokens, pos, "-")?;
        let magnitude: i128 = tokens.get(*pos)?.parse().ok()?;
        *pos += 1;
        expect(tokens, pos, ")")?;
        return i64::try_from(-magnitude).ok();
    }
    let value = tokens.get(*pos)?.parse().ok()?;
    *pos += 1;
    Some(value)
}
