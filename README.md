# bspec

A layered, declarative formal specification language, zero-dependency Rust SMT verifier (`QF_LIA`), and SQLite-backed web studio for separating business definitions from technical implementation.

## Highlights
- **Zero external Cargo dependencies** — pure Rust `std` (plus system `libsqlite3` for the web studio).
- **Built-in `QF_LIA` SMT solver** (`src/smt/`) — Tseitin CNF + CDCL(T) (watched literals, first-UIP learning, backjumping, VSIDS, restarts) with incremental Dutertre–de Moura Simplex conflict explanations + Branch-and-Bound over exact `i128` rationals.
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

A flag value cannot start with `-` (`check --layer --json` is a usage error); `--` ends the
options, so later arguments are file paths even if they start with `-`.

Exit status of `check`, `compile`, `diff`, `load` and `optimize`: `0` clean, `1` the spec needs attention
(findings, breaking changes, or a rejected optimization), `2` the command could not run (usage,
I/O, parse, layer-resolution or semantic errors).

### Zig Service Compilation, Zero-Downtime SQL Migrations & OpenAPI Import
```bash
# Compile a verified spec into a standalone Zig 0.17 service (PostgreSQL + RabbitMQ + OIDC + OTLP)
./target/release/bspec-rs compile --out generated examples/layered/engineering.bspec
(cd generated && zig build test && zig build)

# Generate a 3-stage expand / backfill / contract PostgreSQL migration plan
./target/release/bspec-rs migrate old.bspec new.bspec --out migrations

# Import an OpenAPI 3.0 / 3.1 JSON or YAML spec into .bspec
./target/release/bspec-rs import-openapi openapi.yaml --system Payments --out payments.bspec

# Rewrite a spec with verified flow/index optimizations
./target/release/bspec-rs optimize --out optimized.bspec examples/layered/engineering.bspec
```

Actions and `refine action` blocks can bind HTTP routes with `http <GET|POST|PUT|PATCH|DELETE> "/path/{param}"`, where each `{param}` names a non-`bool` parameter of the action. `compile` refuses specs with verification findings (`1`) unless `--force` is given.

`diff [--layer <name>] <old.bspec> <new.bspec>` compares one layer view with `--layer` (an
unlayered side is compared as a whole; a layer neither spec declares is an error, exit `2`). A
layer only the old spec declares is reported as `BREAKING_REMOVED_LAYER` (also when the new spec
is unlayered, as without `--layer`: its view is then also compared against the whole new spec); a layer only the new
spec declares is compared against the old view of its nearest ancestor the old spec has (the
whole old spec if it has none and is a single view). Without it: each layer of the old spec against the same layer of the new one, and each new leaf
layer against the old view of its nearest ancestor the old spec has; when one spec has no
layers, it is compared as a whole against every leaf view of the other (plus
`BREAKING_REMOVED_LAYER` for each layer a now unlayered spec dropped). A spec whose only layer is
an explicit `layer default` (with no parent) counts as unlayered, with and without `--layer`:
adding or dropping that line changes nothing. An unlayered spec has the layer `default`: it is
not removed from a layered old spec by a new unlayered one, and `--layer default` from an
unlayered old spec to a layered one compares it against every new leaf view (as without
`--layer`), also when the new root layer is itself named `default`; likewise `--layer default`
from a layered old spec to an unlayered one compares every old leaf view against the whole new
spec (without listing the old spec's other layers as removed). A
change found in several
views is listed once if it is about the same declarations (an ancestor's change); equal changes
about different declarations (each leaf removing its own `T`, tightening its own permission on a
shared action, or adding a shared system to a group with its own `system` line) are listed per
view, tagged with the view (`[layer l1]`).

Without `--layer`, `check` verifies every leaf layer's view, and resolves and sema-checks the
view of every other layer too (without verifying it), so it rejects a spec for the same errors as
`load`. An error is reported once per source location, from one view: where a lower view
reports a reference as one "only a lower layer declares", that message replaces the writer
view's plain "unknown" error there. A finding in a shared ancestor layer
is found by each of those views but printed and counted once, in the first view that finds it.
Findings count as the same only when kind, location and message match and they are caused by the
same source declarations, i.e. one edit would fix both:
- the action, event, resource or liveness property the finding is about, with every `refine` and
  `delegate` that changed it in that view, the `system` lines of its owner (a leaf's own
  `system Vendor in ...` line counts), the resources it touches (parameters, queries, loops,
  creates, upserts, deletes, and the resources their `ref` fields reach, with their refinements),
  every permission on the action (with the relations and groups it reads), and the actions and
  events it calls or spawns (transitively). So a `refine action F faults { Boom }`, a
  `permission P on F`, or a `refine resource U { email: pii key }` of a resource `F` queries, in
  each of two leaves gives one finding per leaf;
- the other flows a finding names (the interleaving flow of a `TOCTOU_INTERLEAVING_BUG`, the
  racing flows of a `CONCURRENT_WRITE_RACE`, the flows of a `LOCK_ORDER_DEADLOCK` cycle), and the
  resources its counterexample names: every flow that may change the checked row's state (TOCTOU)
  or write the raced cell, and for a `DANGLING_REFERENCE` the resource whose `ref` field is left
  dangling. So a leaf's own `Mover` interleaving with a base flow, or a leaf's own
  `refine resource Card { acct : Account }`, gives that leaf its own finding;
- for a liveness property, every flow that may change its resource's state in that view (a
  leaf's own action stranding rows breaks the property in that leaf only);
- for `CONFUSED_DEPUTY`, every relation (each one counts as ownership);
- the rules it names (a leaf's own rule `R` is a different rule from another leaf's `R`), with
  the relations and groups they read;
- for every rule and permission in the context, what decides its meaning per view: the `system`
  lines of the systems it names (`actor == Pay`), for a group test (`x in G`) the lines of the
  systems inside `G` in that view (directly or through subgroups) with the groups linking them to
  `G` (a leaf's unrelated `system Core2` does not count), and the declaration and refinements (`map`s) of the resources whose
  state literals it uses. So a base contradiction or dead permission that each leaf causes with
  its own `system Pay in InternalSystem` line is reported once per leaf;
- for `RULE_CONTRADICTION`, a minimal set of rules up to the blamed one that still contradicts
  (a leaf rule merely declared between two conflicting base rules does not count), so the same
  base-layer contradiction is reported once, and contradictions of different rule sets per view.
- for `DEAD_PERMISSION`, a minimal set of rules under which the permission is still dead (none
  if it can never hold on its own), so a leaf's unrelated rule does not split the base finding.

  A minimal set found in one view is reused by every later view that has all its rules and
  gives them the same meaning (so the views agree on it). They are computed within a budget of 4000 satisfiability checks for the
  whole check (a count, not a time limit, so the output does not depend on timing); past it,
  each view's finding is reported in that view.
- for `DEAD_BRANCH`, `LIVENESS_VIOLATION`, `CONFUSED_DEPUTY`, `INVARIANT_VIOLATION`,
  `NON_IDEMPOTENT_MUTATION` and `INCONCLUSIVE` (questions decided under the rules), every rule
  that reads rows of a resource the finding involves (for a liveness property, also of the
  resources the flows changing its state touch): a leaf's own rule that makes a base `if` dead
  gives that leaf its own finding.

`check --json` prints one report per view (an array of them when there are several leaf views):
`{"file":<entry file>,"layer":<view layer or null>,"scope":N,"findings":[...],"finding_count":N,"already_reported":N}`.
Each finding is `{"kind","subject","file","line","col","message"[,"counterexample"]}`; its `file`
is the file the line and column refer to (an imported file, if the finding is located there).
`finding_count` counts the findings listed in that report; `already_reported` counts this view's
findings already listed for an earlier view. When the check could not run, the report is
`{"file":...,"layer":...,"scope":...,"errors":[...],"findings":[],"finding_count":0}` (exit 2).

### Optional z3 Backend
The built-in solver is the default and needs nothing installed. `check`, `optimize` and `diff`
take `--solver z3` to send every SMT query to [z3](https://github.com/Z3Prover/z3) instead
(`--solver builtin` is the default); the web studio uses z3 when started with `BSPEC_SOLVER=z3`.
z3 is not linked: each solving thread runs one `z3 -in` process and talks SMT-LIB2 to it over
pipes, so the build keeps zero Cargo dependencies.

```bash
./target/release/bspec-rs check --solver z3 examples/layered/engineering.bspec
BSPEC_Z3=/opt/z3/bin/z3 BSPEC_SOLVER=z3 ./target/release/bspec-rs serve --port 8090
```

- **Where z3 is looked up:** `BSPEC_Z3` (the `z3` binary, or `libz3.so`, next to which the binary
  is used); otherwise `z3` on `PATH`; otherwise `third_party/z3/bin/z3` or
  `bspec/third_party/z3/bin/z3` in any directory above the current directory or the executable.
  If z3 is asked for but not found (or does not run), the command fails with exit status 2
  before checking anything.
- **Semantics:** the same questions with the same meaning: integers are unbounded (z3's
  bignums, so coefficients near the 64-bit limits are exact), a `LinExpr` that overflowed while
  being built is still `INCONCLUSIVE`, and a model value outside 64 bits makes the query
  undecided (as with the built-in solver). z3's `unknown` and each query's time limit
  (`BSPEC_Z3_TIMEOUT_MS`, default 10000, the counterpart of the built-in search budget) give
  `INCONCLUSIVE`. Model-value preferences (`Solver::prefer_value`) are ignored: they never
  change an answer, only which counterexample is shown, so counterexample values may differ.
  The studio's time budget and cancellation also stop a running z3 query (the process is killed
  and restarted).
- **When to use it:** as a second opinion on a spec with `INCONCLUSIVE` findings (z3 decides
  most integer problems the built-in branch-and-bound gives up on), and as a reference oracle
  when testing the built-in solver (`src/smt/z3/tests.rs`; debug builds also check every z3
  model against the query). It is not the default because it is slower on bspec's queries:
  thousands of small, easy problems per spec, where z3's own solving time (not the pipe)
  exceeds the built-in solver's — about 6-10x on a typical spec.
- `BSPEC_Z3_LOG=<file>` appends every query's SMT-LIB2 text to `<file>`, for replaying a run's
  queries in z3 alone.

### Web Studio (SQLite + Live Verification)
```bash
./target/release/bspec-rs serve --port 8090 --db bspec.db
# Open http://127.0.0.1:8090
```

`load` and `/api/import` only store specs whose every layer passes layer resolution and semantic
checks (at most 64 layers; imports up to 1 MiB of source). Edits through the API are rolled back if
they would leave the spec unparsable or its layers unresolvable.

`/api/import` takes `{"bspec": "<source>"}`: a single document, so a spec with `import "..."`
lines is refused (`400`; use `load` for multi-file specs). It is checked off the DB thread (other
requests are served meanwhile) within a 15 s wall-clock budget; a spec that takes longer is
refused with `422` (too large or complex for the studio) and nothing is changed. `503` means
another import is being checked; nothing was changed, retry later. An import replaces the whole
spec. Other writes are served (and acknowledged) while it is checked, so a client can add
`"base_state_seq"` and `"base_server_id"`: the `state_seq` and `server_id` of the state it based the
import on (either one alone is a `400`: a restarted server counts `state_seq` from 1 again). If
the spec was written since (also by another process, e.g. `load`) or the server restarted, the
import is refused with `409` and nothing is changed;
the studio sends the state it filled the import dialog from. Without a base, the import replaces
edits made while it was being checked, and the response's `"overwritten_writes"` counts them.

The studio stores one subsystem per layer: the `subsystem` line right before its `layer` line. If
the `subsystem` lines name different subsystems, each must come right before a `layer` line, one per
layer (a reopened layer may repeat its own), or the import (`400`) or `load` is refused; lines that
all name the same subsystem apply to every layer, and without one a layer's is `Main`.

A new DB is seeded with the banking example on the studio's first start (unless `load` filled it
first); an emptied DB stays empty. `load` and `/api/import` also refuse a spec the DB cannot store
exactly: the stored copy, rendered back, must parse to the same declarations as the import.

Verification runs off the request path, one layer view at a time with a 10 s budget per view. The
budget is enforced inside the SMT solver too, so a single slow check cannot overrun it; a view
whose checks were cut short is `budget_exceeded`. Its findings are those found so far, minus the
ones that can rest on an interrupted query: `INCONCLUSIVE` (the query was cut short rather than
undecided), `LIVENESS_VIOLATION` (an undecided transition counts as possible) and
`CONFUSED_DEPUTY` (an unproven credit counts as a debit). If parsing, sema and summarizing the
flows (what each action and event does through its calls and spawns) use up the budget, the
checks are not started. A write cancels verification of the previous version at once.
`GET /api/state?layer=<name>` returns full errors and findings (at most 50 listed;
`finding_count` is the total) only for the requested layer; every layer carries a `verify`
summary whose `status` is `verified`, `errors`, `budget_exceeded`, or `pending` (not verified yet
— poll again).

Every state response carries `server_id` and `state_seq`; `state_seq` grows whenever the state
changes (a write that changes nothing, such as a `404` delete, keeps it), so a client can drop a
response overtaken by a later one (same `server_id`, lower `state_seq`). The studio notices writes
other processes commit to its DB (`bspec-rs load` while it runs, via SQLite's `data_version`):
the next request sees the new spec and a new `state_seq`. Each request is one SQLite transaction:
a write takes the DB's write lock (`BEGIN IMMEDIATE`) before it looks for such commits, so its
checks (references, layer structure, an import's `base_state_seq`, the spec an optimization was
prepared from) and the write itself see the same spec, and another process's commit waits until
the request ends; a read sees one DB version for its whole response.

Each action, `refine action` and event in the state carries `"resolved":{"canonical_name","calls"}`,
and each branch and state handler `"resolved":{"calls","spawns"}` (header lists and body
statements); permissions carry `"resolved_action"`. These are the canonical names
(`Pay.F`) the references resolve to in the layer that wrote them (see Naming Rules), so a view
that adds declarations does not change them; references that do not resolve are left out, and
`resolved` is `null` for a layer whose rendering does not parse. For a `refine action`,
`canonical_name` is the refined action's.

Status codes for writes: `503` means the request was **not applied** (server busy, or another
process held the DB's lock for more than 5 s) and is safe to retry; `422` means an import was refused because checking it exceeded its time budget (nothing
was changed); `504` means it was accepted but its result is unknown — reload the state before repeating
it, or you may apply it twice. `409` means it conflicts with the current spec and changed nothing:
`DELETE /api/systems/<id>` of a system that still owns actions or events in its layer (delete those
first); `DELETE /api/actions/<id>` or `DELETE /api/events/<id>` of an action or event that is still
referenced: a call, spawn, header `calls`/`spawns` list, permission, `refine action` or delegation
that resolves to it (in the layer that wrote it), unless another declaration with the same
canonical name that the reference's layer sees still answers it. References are not re-resolved:
deleting `Pay.F` is refused while `Pay.G` calls `F`, even if `Vendor.F` would answer that call once
`Pay.F` is gone, because the delete would silently redirect it. The
error lists them; change or delete those first. Otherwise these delete the action (or `refine action`)
or event with all its outcomes or handlers; like every write, a delete is rolled back (`400`) if it
leaves a layer unresolvable. An action or event
with a qualified name (`S.H`) is owned by the system its qualifier names, whatever `system` line
precedes it. A path id that is not a number is `404`, like an unknown one. `spawns_csv` (branches,
state handlers) and `calls_csv` accept qualified names (`Pay.E`).
`PUT /api/actions/<id>/return_type` of a `refine action` is a `400`: refinements have no return type. `HEAD` is answered like `GET`
without the body.

`POST /api/optimize` verifies every layer before and after the rewrite (20 s budget in total) on
its own thread, so other requests are served meanwhile. Each layer keeps its subsystem. The rewrite is refused (`400`) if it changes
what a flow does (`optimize::rewrite_problems`), breaks a layer, or adds a finding; `503` if another
optimization is running; `409` if the spec was edited while it was being optimized.

## Verification Checks
- `RULE_CONTRADICTION`: checks that global business rules are mutually satisfiable; reported at the first rule that cannot hold together with the rules declared before it.
- `DEAD_PERMISSION`: checks that action permissions are satisfiable under global rules: reported when no actor can pass any permission of an action, and for each permission that can never hold on its own even though another permission admits callers.
- `INCONCLUSIVE`: the SMT solver could not decide a check (search budget exhausted or integer arithmetic beyond 64-bit coefficients / 128-bit rationals); the spec is not reported as verified. An undecided invariant check names its rule; it is not reported where the same flow already has an `INVARIANT_VIOLATION` of the same rule at that location (the definite finding is kept), but an undecided check of another rule there is.
- `UNHANDLED_EDGE_CASE`: checks that every action covers `Ok`, `Unauthorized` (when permissions exist), and every declared/delegated fault, and that every system event covers all reachable states of its target resource.
- `EVENT_SPAWN_CYCLE`: detects cyclic event-spawning loops across events.
- `INVARIANT_VIOLATION`: unbounded check that every action branch and event handler, started from any state satisfying the rules, keeps every row satisfying them **at every commit point**: whenever a top-level `tx` commits, and at the end of the flow (for writes outside any `tx`). Every `forall v: R => ...` conjunct of a rule is checked, including bodies that read other rows through `ref` fields; rules with `exists` or nested quantifiers are reported as `INCONCLUSIVE` when a flow changes their rows (including `delete R by(...)`). The flow model:
  - Commits are final: a commit point is checked with only the `assume`s made before it, so a later `assume` or a later `tx` that repairs the row cannot hide a violation other flows could observe in between. The same holds for the state transitions liveness rules are checked against.
  - Between transactions other flows run. At the start of each top-level `tx` (once the flow has read or written rows) every row holds some values satisfying the rules, whatever the flow read before and whether or not the `tx` locks the row (by name or by type): values read outside the current transaction are stale. Check conditions inside the `tx` that writes, not before it. Within one `tx`, reads are consistent.
  - Parameters and other rows of the same type may be the same row (`f(a, a)`); exclude it with `assume a != b` where that matters.
  - A row selected by `query R by(col == v)` or `for x in query R by(col == v)` satisfies the filter when it is selected (so two queries whose filters contradict on unchanged columns return different rows). A query may find no row: the flow then ends there (`NotFound`), and the transactions it committed before stay, as do its writes outside any `tx` (checked there, as at a `return`); checks of earlier points (commits, dead branches, liveness transitions, the idempotency double run) keep those paths.
  - Every row satisfies the rules at the start of a transaction window, also the rows the flow only reaches through references. Rules that follow references are assumed on the rows they reach two references deep from a row the flow binds or reads, and further as long as the chain of references does not come back to a type it went through, for at most 32 such further rows per run (rules fan out: three references per type reach 729 rows six types away). A run that stops short of a row this way reports its dead branch checks as `INCONCLUSIVE` (once per flow) and its liveness results as not proven. At a later transaction window the rules are assumed again on the rows bound so far; on rows only a rule bound (no handle of the flow denotes them), once that has bound 64 new rows, the reference-following ones are deferred until the flow reads the row (assuming them on every row at every window binds new rows for every reference each time: hundreds of rows after a few transactions). A counterexample of an invariant or idempotency check is confirmed before it is reported: the skipped rules (cut off or deferred) are assumed on the rows whose values the question depends on, binding the rows those reach (up to 256 more rows per question), and the question asked again; one that still needs more rows is reported as `INCONCLUSIVE`, never as a violation no valid state allows. A reachable `if` arm or liveness transition is confirmed the same way under deferred rules. Beyond that (a rule following its own type's references, like `o.boss.limit >= o.limit`, three or more references from anything the flow reads), the rows are only assumed valid when the flow reads them: a dead branch or liveness trap that needs such a row's rule is not found (the checks err towards reachable).
  - `call X(...)` changes what the callee may write (transitively): those cells of the argument rows, and of any row of a type the callee finds itself (query, loop, upsert), become unknown; rows satisfying every rule before the call stay valid (the callee is checked on its own: callees are verified first, and a rule that follows references is kept across the call only if every flow of the callee was proven to preserve it — loops likewise keep only the rules their own per-iteration check proved); a row the caller already broke one rule on before the call may come back breaking any of them. Rows the callee creates satisfy the rules when the call returns and are checked again at the caller's next commit point (the caller may still change rows they read); `let r = call X()` may be such a row.
  - A header's `calls X` and `spawns X` run after the branch body (and before each `return`), like `call X` / `spawn X` with no arguments (on any rows); this holds for the idempotency double run too (a header spawn is delivered before the duplicate).
  - `return` ends the path: later statements and `assume`s do not apply to it. Outside a `tx`, the returned path's writes are committed (and checked) at the `return`.
  - `for x in query R { ... }` runs any number of times: one iteration from any valid state must preserve the rules on its own.
  - `upsert` may insert a new row in the initial state (also when the matching row was deleted earlier in the flow).
  - Relations, group membership and quantifiers in conditions are unknown but fixed while the rows (and cells) they read are unchanged.
- `NON_IDEMPOTENT_MUTATION` (natural idempotency): the flow runs twice back to back on the same inputs; a field, state or row existence (`delete`) that can differ after the second run is reported. The second run selects its `query` rows again (it may find a different matching row), and it may stop at an `assume` that fails on its state: the transactions it committed before that stay. A redelivered event runs the handler for the state the first delivery left its primary row in. An event the first run spawns may be delivered before the duplicate; like the duplicate, it stops at an `assume` that fails or a query that finds no row (what it committed before stays).

## Naming Rules
Checked as semantic errors (exit `2`), because the verifier tracks rows, locks and writes by
variable name:
- Within one action branch or event handler, every binding (parameter, `actor`, `let`, `create`/`upsert`/`query` variable, `for` variable, quantifier variable) needs its own name, also across sibling blocks (`if`/`else` arms) and after the block that bound it ended. Rules and permissions may reuse quantifier names.
- At most 1024 groups per layer view.
- Systems, resources and groups share one namespace (no two with the same name), and none may be named `actor` or like a built-in type (`int`, `bool`, `key`, `Actor`).
- An action or event declared after a `system S` line (in the same layer) is `S.Name`: `action F` there and `action Pay.F` are the same action, and messages and findings use the qualified name. A reference (`call`, `spawn`, `calls`/`spawns`, permission target, `refine action`, `delegate`) may be qualified or not: an unqualified `F` means an unowned `F` if there is one, else `S.F` when written inside a declaration of system `S`, else the only `X.F` visible; when several systems declare `F` it is an error (qualify it).
  "Visible" means declared in the layer that wrote the reference or one of its ancestors: a
  reference keeps the meaning it has in its own layer in every view below it. A lower layer can
  add declarations but never redirect an ancestor's `call F`, `calls`/`spawns`, `spawn` or
  `permission P on F` (an unowned `F` or a `Pay.F` added by a leaf does not capture a base
  reference that meant `Vendor.F`), and a reference that only a lower layer's declaration would
  match is an error. A `refine action`'s header `calls`/`spawns` and body are resolved in the
  refining layer, preferring the refined action's system. The same holds for references to
  resources (parameter, field, return and relation types, `query`, `for`, `create`, `upsert`,
  `delete R by(...)`, table locks, quantifiers, liveness properties), groups (`in G`, `system S in
  G`, `group G in P`), relations and the system of a qualified name (`action Pay.F`): one that
  only a lower layer declares is an error ("only a lower layer declares it"), in every view.
  So are references to a field or state that only a lower layer's `refine resource` adds to a
  resource (`a.tier`, also through a `ref` field, assigned, in a `create`/`upsert` initializer
  or a query filter column; a state literal, an event handler `on S`, a liveness property, an
  index column, a `map` target): a leaf may add fields and states and use them in its own
  declarations, but a base flow or rule cannot read them. A
  header `calls`/`spawns` list names
  each action or event once, however it is spelled (`calls Core.Send, Send` is one call).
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
  matches the child states that layers strictly below the comparison's layer map to it), so
  moving an unchanged rule or permission to another layer, or a refined state to a deeper or
  shallower layer, is compared like an edit of its text.
- **Signatures**: removed resources, states, fields, actions, events, relations, groups and
  systems; changed parameter or field types; parameters that kept their names but moved
  (`BREAKING_REORDERED_PARAMS`, since calls are positional); changed initial states and state maps;
  dropped or newly unique indexes; removed or changed action HTTP routes (`BREAKING_REMOVED_HTTP_ROUTE` / `BREAKING_CHANGED_HTTP_ROUTE`).
- **Behavioural guarantees** callers rely on: lost idempotency (or idempotency key) on actions and
  events, lost or renamed `serialized` locks, tighter timeouts, removed outcomes and new error
  outcomes, faults callers must now handle (`BREAKING_ADDED_CALLER_FAULT`: the action dropped
  `best_effort`, or a layer made it raise a new fault), removed or weakened liveness promises, and
  fields no longer marked `pii` (`BREAKING_REMOVED_PII`: PII egress checks no longer cover them).
- **Trusted groups**: gaining a group membership only widens access, except for the groups checks
  trust by name. A system that joins `InternalSystem` (also when the group is new: without it
  every system is external) is no longer covered by `PII_EGRESS` (`BREAKING_WEAKENED_PII_EGRESS`),
  and a group placed under the staff group (`Staff`, else `Admin`) or `InternalSystem` exempts its
  members from `CONFUSED_DEPUTY` (`BREAKING_WEAKENED_CONFUSED_DEPUTY`).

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

## Header Calls and Spawns
A header `calls X` or `spawns X` that no body statement makes is an effect of the flow all the
same, and every check sees it as the bare statement it stands for:
- an action-level `calls X` that no branch body makes is a `call X` (no arguments) at the end of
  every `on Ok` branch (of every branch, if the action has no `on Ok`); an event-level `calls X`
  or a handler's `calls X` that its body does not make is a `call X` at the end of the handler
  (per handler: another handler's body making the call does not matter);
- a branch or handler `spawns X` its body does not make is a `spawn X` after that, published
  when the branch completes (after its transactions commit).

A branch also completes at a `return`, so these statements run before every `return` too (once
per path: a returned path does not reach the end). A `return` inside a `tx` gets them inside that
`tx` for the path checks, since no statement can follow its commit there. Checks that ask which
`tx` a statement runs in see them after the body only, outside every `tx`, since they run after
that commit and hold none of the branch's locks: lock order, dangling references,
`CROSS_SYSTEM_TX`, and the transaction context of spawns (`DUAL_WRITE_HAZARD`).

Such a call has no position in the branch, so it never counts as something that happens on
every path (e.g. as the cascade covering a `delete`).

## Reliability Checks
- `TOCTOU_INTERLEAVING_BUG`: a row's state is checked (`assume` / `if` over `row.state`, a `state` filter of the query or loop that bound it, or event dispatch), then a remote `call` is made outside a `tx`, then the row is written (assigned, deleted, or passed to a call that writes it) without a re-check that dominates the write, while another flow can change that resource's state. Every remote call makes earlier checks stale; calls inside a `tx` do not.
- `UNCOMPENSATED_PARTIAL_FAILURE`: an `on Ok` path (every `on Ok` branch, with or without a subcode) commits a write — a `tx` write, or a call to an action that writes — and then calls an action of another system (directly or through its own callees). In a loop, a call early in the body comes after the commits of the previous iteration. Some `on Timeout` / fault branch must compensate: write a row the success path wrote (directly or by passing it to a call that writes it), pass one of those rows to a call or `spawn`, delete or write rows of a type the success path created (e.g. `delete Hold by(n)`, also inside a callee), or spawn an event (a spawned event is trusted to reconcile). Writes or calls that touch only unrelated rows do not count.
- `DANGLING_REFERENCE`: a commit unit (one top-level `tx`, or a `delete` outside any `tx`) deletes a row that `ref` fields of other rows may point at, without a cascade in the same unit that runs whenever the delete runs: a loop that deletes each row it visits (and has no `return`, which may end it after the first rows), `for c in query Card by(acct == a) { delete c }` (the rows pointing at `a`) or unfiltered (every row), or a call to an action whose `on Ok` branches make such a cascade for the row passed to it. Deleting some other row of the referencing type does not count; a row deleted by key can only be covered by an unfiltered cascade. "Runs whenever the delete runs" means: not under an `if` arm or inside a loop that the delete is not also under (a cascade loop running zero times is fine — then no row points at the deleted one — but a cascade nested in a loop over other rows, `for x in query Card by(tag == t) { ... }`, runs only if that loop does), and not after the delete with a `return` in between. A cascade followed in its unit by a `create` or `upsert` of the referencing type (directly or in a callee, header calls included) covers nothing: the new row may point at the deleted one again. Inside a loop, an insert anywhere in a loop body that also holds the cascade follows it (it runs again in the next iteration). In a callee, the cascade must run on every path of every `on Ok` branch (no earlier `return`), and the call must not be `try call` or to a `best_effort` action, whose failure does not fail the caller.
- `DUAL_WRITE_HAZARD`: a flow that commits writes (in a `tx`, or through a call to an action that writes) publishes an event outside a transaction that writes: a `spawn` outside any `tx` or in a `tx` with no writes of its own, a header spawn, or a call made there to an action that publishes events that way. A branch header `on Ok spawns X` is published when the branch completes, after its transactions commit, so it counts as a spawn outside the `tx`; write `spawn X(...)` inside the `tx` body that writes instead (transactional outbox). A call inside a writing `tx` joins it, so its spawns are paired with that commit.
- `PII_EGRESS`: a `pii` field value is passed to an action or event of a system outside the `InternalSystem` group (every system, if the spec has no such group), directly or through internal actions and events that pass the argument on (`call Core.Fwd(c.ssn)` where `Core.Fwd` calls `Vendor.Send(v)`). Passing a whole row whose type has `pii` fields (or `x.r` for a `ref` to such a row) to a row parameter of an external action or event is egress too: it hands over every field. Through an internal action, a row is reported where it reaches the external system (the internal action may pass on only its non-`pii` fields). The message names a shortest call path to the external target (also through recursive internal actions).
- `TIMEOUT_BUDGET_EXCEEDED`: an action's `timeout` is not longer than the downstream time its slowest path can wait: per call (header `calls` included), the callee's timeout times its attempts (`retries` + 1); a callee without a timeout costs its own critical path (it waits for its callees). `if` arms take the longer arm.
- `N_PLUS_ONE_LOOP`: a call, `query`, nested `for ... in query`, or `tx` inside a `for ... in query` loop runs once per row.
- `CONFUSED_DEPUTY`: a non-staff, non-`InternalSystem` actor that passes an action's permission must have authority over the rows the action debits (or, when it only credits, over some row it writes). Authority means: some `Actor -> R` relation holds between the actor and the row (**every** such relation in the spec counts as ownership, e.g. `watcher(Actor, Account)` too), a `ref Actor` field of the row is the actor, or an `Actor -> Actor` relation links the actor to that field's actor.
  - `x.f = v` is a credit only when `v >= x.f` is provable from the rules, the permission (as passed by such a non-staff, non-`InternalSystem` actor: an `or actor in Staff` disjunct does not count) and the conditions that dominate the write; anything else (including a state change, a delete, or an undecided proof) is a debit. So `x.f = x.f + n` needs e.g. `assume n > 0`. Conditions and values reading a cell the path already wrote — itself, through a call that may write it, through an `upsert` (which may update any row of its type), or as the same field of another row of the type that may be the same row (`c.bonus = 0 - 5` then reading `a.bonus`, unless `assume a != c`, reading `x.acct.bonus` through a `ref` field, or `y.bonus` through a quantifier variable `y`, which ranges over every row) — are not the pre-state's: such conditions (per `and`-conjunct of an `assume`) do not count and such a value is a debit. Conditions that read rows count only in the stretch of the flow they were read in: an `assume` or `if` read before a top-level `tx`, or in an earlier one, proves nothing inside it (other flows may have changed those rows in between; check them inside the `tx` that writes); conditions on parameters stay. A write, delete, create or upsert outside a `tx` commits on its own and is such a commit point too, and so is a call made outside a `tx` to an action whose `Ok` path commits (runs a `tx` or writes rows outside one, also through its own calls; the caller goes on only after `Ok`, so a `tx` in the callee's `on Timeout` does not count); a `for` loop whose body commits makes conditions read before the loop stale in its body (from the second iteration the body runs after a commit, e.g. of its own credit outside a `tx`; the first iteration is treated alike). The same holds for the permission, which is checked when the action starts: its `and`-conjuncts that read row fields (`src.bonus >= 0`) count only before the flow's first `tx`, while conjuncts on parameters, groups and relations (`owner(actor, src)`, `n > 0`) hold throughout, and so does what a row-reading conjunct says without its row reads (`(n <= 100) or (src.bonus >= 0 and n > 0)` keeps `n <= 100 or n > 0`). A path ends at a `return`: what an `if` arm that returns wrote (header calls before the `return` included) does not affect the statements after the `if`, where the arm's condition is known not to hold. A called action's writes are classified without the caller's permission (it acts for whoever calls it).
  - A row passed to a `call` or `spawn` is debited when the callee or event (transitively, through its own calls and spawns) debits that parameter. Passing `c.acct` (a `ref` field of a row parameter) makes the row it points at an argument too: the actor needs authority over that row (e.g. `owner(actor, c.acct)` in the permission).
  - Rows the caller selects by value (`query`, `for ... in query`, `let x = call`, `delete R by(key)`, a `ref` field of such a row) cannot be related to the actor by a permission, so debiting such rows of an owned resource is reported whenever a non-staff actor passes the permission. This includes rows a called action or spawned event selects and debits itself, and the row parameters a header `calls X` / `spawns X` (no arguments: any rows) leaves for the target to debit. Take the row as a parameter instead. Created and upserted rows do not count.
