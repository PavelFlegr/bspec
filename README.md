# bspec

A layered, declarative formal specification language, zero-dependency Rust SMT verifier (`QF_LIA`), and SQLite-backed web studio for separating business definitions from technical implementation.

## Highlights
- **Zero external Cargo dependencies** — pure Rust `std` (plus system `libsqlite3` for the web studio).
- **Built-in `QF_LIA` SMT solver** (`src/smt/`) — Tseitin CNF + DPLL(T) with minimal UNSAT-core theory lemma learning + Dutertre–de Moura Simplex + Branch-and-Bound over exact `i128` rationals.
- **User-defined refinement layers & delegation** (`layer`, `refines`, `refine resource`, `refine action`, `map <State> -> <ParentState>`, `delegate to <layer>`) so Product, Analysis, and Engineering each work in their own scoped view while the verifier enforces cross-layer consistency.
- **Engineering-defined faults & event spawning** — infrastructure faults are declared explicitly via `faults { ... }` and actions/events can spawn downstream events via `spawns <Event>` with automatic cycle detection.
- **Fast** — ~2 ms cold CLI verification on a 3-layer banking stack; ~0.2 ms in-process verification in the web studio. Cranelift (`rustc_codegen_cranelift`) is configured for fast `dev` builds.

## Quick Start

### CLI Verification
```bash
cargo build --release

# Verify individual layer views or the full 3-layer banking stack
./target/release/bspec-rs check --layer product examples/layered/engineering.bspec
./target/release/bspec-rs check --layer analysis examples/layered/engineering.bspec
./target/release/bspec-rs check examples/layered/engineering.bspec

# Machine-readable JSON output for agents
./target/release/bspec-rs check --json examples/layered/engineering.bspec
```

Exit status of `check`, `diff`, `load` and `optimize`: `0` clean, `1` the spec needs attention
(findings, breaking changes, or a rejected optimization), `2` the command could not run (usage,
I/O, parse, layer-resolution or semantic errors).

`diff [--layer <name>] <old.bspec> <new.bspec>` compares one layer view with `--layer` (an
unlayered side is compared as a whole); without it, each layer of the old spec against the same
layer of the new one, or, when the old spec has no layers, the old spec against every leaf view
of the new one. A change found in several views is listed once.

Without `--layer`, `check` verifies every leaf layer's view. A finding in a shared ancestor layer
is found by each of those views but printed and counted once, in the first view that finds it.
Findings count as the same only when kind, location and message match and the rules they depend
on are the same declarations (a leaf's own rule `R`, or a contradiction of a different rule set, is
reported in its own view).

`check --json` prints one report per view (an array of them when there are several leaf views):
`{"file":<entry file>,"layer":<view layer or null>,"scope":N,"findings":[...],"finding_count":N,"already_reported":N}`.
Each finding is `{"kind","subject","file","line","col","message"[,"counterexample"]}`; its `file`
is the file the line and column refer to (an imported file, if the finding is located there).
`finding_count` counts the findings listed in that report; `already_reported` counts this view's
findings already listed for an earlier view. When the check could not run, the report is
`{"file":...,"layer":...,"scope":...,"errors":[...],"findings":[],"finding_count":0}` (exit 2).

### Web Studio (SQLite + Live Verification)
```bash
./target/release/bspec-rs serve --port 8090 --db bspec.db
# Open http://127.0.0.1:8090
```

`load` and `/api/import` only store specs whose every layer passes layer resolution and semantic
checks (at most 64 layers; imports up to 1 MiB of source). Edits through the API are rolled back if
they would leave the spec unparsable or its layers unresolvable.

A new DB is seeded with the banking example on the studio's first start (unless `load` filled it
first); an emptied DB stays empty. `load` and `/api/import` also refuse a spec the DB cannot store
exactly: the stored copy, rendered back, must parse to the same declarations as the import.

Verification runs off the request path, one layer view at a time with a 10 s budget per view. The
budget is enforced inside the SMT solver too, so a single slow check cannot overrun it; a view
whose checks were cut short is `budget_exceeded` (its `INCONCLUSIVE` findings are dropped, since
those queries were interrupted rather than undecided). A write cancels verification of the
previous version at once.
`GET /api/state?layer=<name>` returns full errors and findings (at most 50 listed;
`finding_count` is the total) only for the requested layer; every layer carries a `verify`
summary whose `status` is `verified`, `errors`, `budget_exceeded`, or `pending` (not verified yet
— poll again).

Every state response carries `server_id` and `state_seq`; `state_seq` grows with every write, so a
client can drop a response overtaken by a later one (same `server_id`, lower `state_seq`).

Status codes for writes: `503` means the request was **not applied** (server busy) and is safe to
retry; `504` means it was accepted but its result is unknown — reload the state before repeating
it, or you may apply it twice. `409` means it conflicts with the current spec and changed nothing:
`DELETE /api/systems/<id>` of a system that still owns actions or events in its layer (delete those
first). A path id that is not a number is `404`, like an unknown one. `HEAD` is answered like `GET`
without the body.

`POST /api/optimize` verifies every layer before and after the rewrite (20 s budget in total) on
its own thread, so other requests are served meanwhile. The rewrite is refused (`400`) if it changes
what a flow does (`optimize::rewrite_problems`), breaks a layer, or adds a finding; `503` if another
optimization is running; `409` if the spec was edited while it was being optimized.

## Verification Checks
- `RULE_CONTRADICTION`: checks that global business rules are mutually satisfiable; reported at the first rule that cannot hold together with the rules declared before it.
- `DEAD_PERMISSION`: checks that action permissions are satisfiable under global rules.
- `INCONCLUSIVE`: the SMT solver could not decide a check (search budget exhausted or integer arithmetic beyond 64-bit coefficients / 128-bit rationals); the spec is not reported as verified.
- `UNHANDLED_EDGE_CASE`: checks that every action covers `Ok`, `Unauthorized` (when permissions exist), and every declared/delegated fault, and that every system event covers all reachable states of its target resource.
- `EVENT_SPAWN_CYCLE`: detects cyclic event-spawning loops across events.
- `INVARIANT_VIOLATION`: unbounded check that every action branch and event handler, started from any state satisfying the rules, keeps every row satisfying them **at every commit point**: whenever a top-level `tx` commits, and at the end of the flow (for writes outside any `tx`). Every `forall v: R => ...` conjunct of a rule is checked, including bodies that read other rows through `ref` fields; rules with `exists` or nested quantifiers are reported as `INCONCLUSIVE` when a flow changes their rows (including `delete R by(...)`). The flow model:
  - Commits are final: a commit point is checked with only the `assume`s made before it, so a later `assume` or a later `tx` that repairs the row cannot hide a violation other flows could observe in between. The same holds for the state transitions liveness rules are checked against.
  - Between transactions other flows run. At the start of each top-level `tx` (once the flow has read or written rows) every row holds some values satisfying the rules, whatever the flow read before and whether or not the `tx` locks the row (by name or by type): values read outside the current transaction are stale. Check conditions inside the `tx` that writes, not before it. Within one `tx`, reads are consistent.
  - Parameters and other rows of the same type may be the same row (`f(a, a)`); exclude it with `assume a != b` where that matters.
  - `call X(...)` changes what the callee may write (transitively): those cells of the argument rows, and of any row of a type the callee finds itself (query, loop, upsert), become unknown; rows valid before the call stay valid (the callee is checked on its own).
  - `return` ends the path: later statements and `assume`s do not apply to it.
  - `for x in query R { ... }` runs any number of times: one iteration from any valid state must preserve the rules on its own.
  - `upsert` may insert a new row in the initial state (also when the matching row was deleted earlier in the flow).
  - Relations, group membership and quantifiers in conditions are unknown but fixed while the rows (and cells) they read are unchanged.
- `NON_IDEMPOTENT_MUTATION` (natural idempotency): the flow runs twice back to back on the same inputs; a field, state or row existence (`delete`) that can differ after the second run is reported. A redelivered event runs the handler for the state the first delivery left its primary row in.

## Naming Rules
Checked as semantic errors (exit `2`), because the verifier tracks rows, locks and writes by
variable name:
- Within one action branch or event handler, every binding (parameter, `actor`, `let`, `create`/`upsert`/`query` variable, `for` variable, quantifier variable) needs its own name, also across sibling blocks (`if`/`else` arms) and after the block that bound it ended. Rules and permissions may reuse quantifier names.
- Parameters and variables cannot be named like a system, a resource type, or `actor`; only a permission's first (actor) parameter may be called `actor`.

## Spec Diff
`bspec-rs diff old.bspec new.bspec` reports changes that break existing data, callers or
guarantees, per layer view (exit `1` if any; see `diff --layer` above):
- **Rules and permissions are constraints.** A change is breaking when it rejects something the
  old spec accepted: a new or tightened rule that existing data may violate
  (`BREAKING_ADDED_RULE` / `BREAKING_TIGHTENED_RULE`), or permissions of an action that reject a
  caller the old ones admitted (`BREAKING_TIGHTENED_PERMISSION`; an action's permissions are
  compared as a whole). Removing a rule or permission is the same as loosening it to `true`, so
  neither loosening nor removal is breaking — but removing one of several alternative permissions
  can be a tightening. Names are not part of the contract: a renamed rule or permission with the
  same body is not reported. Refinement maps are taken into account (`x.state == Parent` also
  matches the child states a lower layer maps to it).
- **Signatures**: removed resources, states, fields, actions, events, relations, groups and
  systems; changed parameter or field types; parameters that kept their names but moved
  (`BREAKING_REORDERED_PARAMS`, since calls are positional); changed initial states and state maps;
  dropped or newly unique indexes.
- **Behavioural guarantees** callers rely on: lost idempotency (or idempotency key) on actions and
  events, lost or renamed `serialized` locks, tighter timeouts, removed outcomes and new error
  outcomes, faults callers must now handle (`BREAKING_ADDED_CALLER_FAULT`: the action dropped
  `best_effort`, or a layer made it raise a new fault), removed or weakened liveness promises, and
  fields no longer marked `pii` (`BREAKING_REMOVED_PII`: PII egress checks no longer cover them).

## Layer-Resolution Errors
These are reported while composing a layer view, before verification, as errors (exit `2`; the
JSON `errors` list), not as findings:
- `UNHANDLED_DELEGATION`: every fault, event, or state delegated upward must be handled by the target layer.
  A delegated state must be declared by the target layer or its ancestors. A state a lower layer
  adds with `refine resource` needs no delegation (its `map Child -> Parent` already names the
  ancestor's state) and delegating it is an error.
- A delegated fault must be declared (`faults { ... }` on the action or a `refine action`) by the delegating layer or one of its ancestors.
- `UNMAPPED_REFINEMENT_STATE`: every new state a lower layer adds to an ancestor's resource must map to a parent state (`map Child -> Parent`).

## Locking Semantics
- `tx locks(a, b, ...)` acquires all listed rows atomically **in primary-key order** (an implementation of the spec must sort the rows by key before locking). Concurrent calls with swapped arguments therefore cannot deadlock against each other.
- Nested `tx locks(...)` blocks acquire their rows in nesting order. Locking a row while holding another row of the same type is reported as `LOCK_ORDER_DEADLOCK`, because callers choose the row order; merge them into one `locks(a, b)`.
- `tx locks(Account)` locks the whole table: a nested `locks(a)` of an `Account` row takes nothing new. The reverse (a row, then the table) is reported like two rows.
- Rows of different types must be locked in one global type order across all flows (also `LOCK_ORDER_DEADLOCK`); `bspec-rs optimize` canonicalizes that order.

## Reliability Checks
- `TOCTOU_INTERLEAVING_BUG`: a row's state is checked (`assume` / `if` over `row.state`, a `state` filter of the query or loop that bound it, or event dispatch), then a remote `call` is made outside a `tx`, then the row is written (assigned, deleted, or passed to a call that writes it) without a re-check that dominates the write, while another flow can change that resource's state. Every remote call makes earlier checks stale; calls inside a `tx` do not.
- `UNCOMPENSATED_PARTIAL_FAILURE`: an `on Ok` path commits a `tx` write and then calls an action of another system (directly or through its own callees). Some `on Timeout` / fault branch must compensate: write a row the success path wrote, pass one of those rows to a call or `spawn`, or spawn an event (a spawned event is trusted to reconcile). Writes or calls that touch only unrelated rows do not count.
- `DUAL_WRITE_HAZARD`: a flow that commits `tx` writes publishes an event outside a `tx`. A branch header `on Ok spawns X` is published when the branch completes, after its transactions commit, so it counts as a spawn outside the `tx`; write `spawn X(...)` inside the `tx` body instead (transactional outbox).
- `CONFUSED_DEPUTY`: a non-staff, non-`InternalSystem` actor that passes an action's permission must have authority over the rows the action debits (or, when it only credits, over some row it writes). Authority means: some `Actor -> R` relation holds between the actor and the row (**every** such relation in the spec counts as ownership, e.g. `watcher(Actor, Account)` too), a `ref Actor` field of the row is the actor, or an `Actor -> Actor` relation links the actor to that field's actor.
  - `x.f = v` is a credit only when `v >= x.f` is provable from the rules, the permission and the conditions that dominate the write; anything else (including a state change, a delete, or an undecided proof) is a debit. So `x.f = x.f + n` needs e.g. `assume n > 0`.
  - A row passed to a call is debited when the callee (transitively) debits that parameter.
  - Rows the caller selects by value (`query`, `for ... in query`, `let x = call`, `delete R by(key)`) cannot be related to the actor by a permission, so debiting such rows of an owned resource is reported whenever a non-staff actor passes the permission. Take the row as a parameter instead. Created and upserted rows do not count.
