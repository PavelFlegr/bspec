//! The parser, semantic checker and verifier all recurse over the expression/statement
//! tree. The parser caps nesting (`MAX_NESTING_DEPTH`), but at that cap an unoptimized
//! build needs several MB of stack — more than the 2 MB a `std::thread::spawn` worker gets.
//! Run any parse/sema/verify pipeline through `run_with_deep_stack` so it gets enough.

/// Stack for the pipeline thread. It is only reserved address space; pages are committed as
/// they are touched, so a large value costs nothing for ordinary specs.
pub const PIPELINE_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Runs `job` on a fresh thread with a `PIPELINE_STACK_BYTES` stack and returns its result.
/// The job may borrow from the caller; a panic in it is re-raised in the caller.
pub fn run_with_deep_stack<T: Send, F: FnOnce() -> T + Send>(job: F) -> T {
    std::thread::scope(|scope| {
        let handle = std::thread::Builder::new()
            .name("bspec-pipeline".to_string())
            .stack_size(PIPELINE_STACK_BYTES)
            .spawn_scoped(scope, job)
            .expect("failed to spawn the pipeline thread");
        match handle.join() {
            Ok(result) => result,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::run_with_deep_stack;
    use crate::{ast, layers, parser, sema, verify};

    /// Nesting just under the parser's limit, in both expressions and statements.
    fn near_limit_spec() -> String {
        let depth = 180;
        let parens = format!("{}a.v > 0{}", "(".repeat(depth), ")".repeat(depth));
        let mut flow = "assume true".to_string();
        for _ in 0..depth {
            flow = format!("if a.v > 0 {{ {} }}", flow);
        }
        format!(
            "resource A {{ states {{ X }} v: int }}\n\
             rule R {{ forall a: A => {} or true }}\n\
             action F(a: A) {{ on NotFound on ResourceUnavailable on Timeout on ConcurrencyConflict on Ok {{ tx locks(a) {{ {} }} }} }}\n",
            parens, flow
        )
    }

    fn check(src: &str) -> usize {
        let mut spec = ast::Spec::default();
        parser::parse_into_spec("deep.bspec", src, &mut spec).expect("parses");
        layers::resolve_layers("deep.bspec", &mut spec, None).expect("resolves");
        sema::sema_check("deep.bspec", &mut spec).expect("passes sema");
        verify::verify_spec_collect("deep.bspec", &spec, verify::VerifyOptions { scope: 2, json_mode: false }).len()
    }

    /// Web request handlers run on 2 MB `thread::spawn` workers, where this spec used to
    /// overflow the stack in an unoptimized build.
    #[test]
    fn near_limit_nesting_runs_from_a_small_stack_thread() {
        let src = near_limit_spec();
        let findings = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || run_with_deep_stack(|| check(&src)))
            .unwrap()
            .join()
            .expect("no stack overflow");
        assert_eq!(findings, 0);
    }
}
