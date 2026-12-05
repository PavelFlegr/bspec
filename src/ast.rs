#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SrcLoc {
    pub line: usize,
    pub col: usize,
    /// Index into `Spec::source_files` of the file this location belongs to.
    pub file: usize,
}

/// Resolves `SrcLoc::file` back to a path so errors in imported files name the right file.
pub struct SourceNames {
    fallback: String,
    files: Vec<String>,
}

impl SourceNames {
    pub fn new(fallback: &str, spec: &Spec) -> Self {
        Self {
            fallback: fallback.to_string(),
            files: spec.source_files.clone(),
        }
    }

    /// Formats `file:line:col` for a location.
    pub fn at(&self, loc: SrcLoc) -> String {
        let file = self.files.get(loc.file).unwrap_or(&self.fallback);
        format!("{}:{}:{}", file, loc.line, loc.col)
    }

    /// Name used for errors that have no source location.
    pub fn fallback(&self) -> &str {
        &self.fallback
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueType {
    Unknown,
    Int,
    Bool,
    Key,
    Actor,
    Resource { name: String, res_idx: Option<usize> },
    List { name: String, res_idx: Option<usize> },
    State { res_idx: usize },
}

/// Built-in universal error/outcome categories plus user-defined infrastructure faults declared by engineering.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ErrorCategory {
    Ok,
    Unauthorized,
    InvalidState,
    RuleViolation,
    ResourceUnavailable,
    Timeout,
    NotFound,
    ConcurrencyConflict,
    DuplicateRequest,
    Fault(String),
}

impl ErrorCategory {
    pub fn as_str(&self) -> &str {
        match self {
            ErrorCategory::Ok => "Ok",
            ErrorCategory::Unauthorized => "Unauthorized",
            ErrorCategory::InvalidState => "InvalidState",
            ErrorCategory::RuleViolation => "RuleViolation",
            ErrorCategory::ResourceUnavailable => "ResourceUnavailable",
            ErrorCategory::Timeout => "Timeout",
            ErrorCategory::NotFound => "NotFound",
            ErrorCategory::ConcurrencyConflict => "ConcurrencyConflict",
            ErrorCategory::DuplicateRequest => "DuplicateRequest",
            ErrorCategory::Fault(name) => name.as_str(),
        }
    }

    pub fn from_name(s: &str) -> Self {
        match s {
            "Ok" => Self::Ok,
            "Unauthorized" => Self::Unauthorized,
            "InvalidState" => Self::InvalidState,
            "RuleViolation" => Self::RuleViolation,
            "ResourceUnavailable" => Self::ResourceUnavailable,
            "Timeout" => Self::Timeout,
            "NotFound" => Self::NotFound,
            "ConcurrencyConflict" => Self::ConcurrencyConflict,
            "DuplicateRequest" => Self::DuplicateRequest,
            other => Self::Fault(other.to_string()),
        }
    }

    pub fn fault_name(&self) -> Option<&str> {
        match self {
            ErrorCategory::Fault(name) => Some(name.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub loc: SrcLoc,
    pub kind: ExprKind,
    pub ty: ValueType,
    /// Layer index where this expression was authored (used for `map state` projection).
    pub origin_layer: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    IntLit(i64),
    BoolLit(bool),
    Ident {
        name: String,
        state_res_idx: Option<usize>,
        state_val_idx: Option<usize>,
        /// Resolved index into `spec.systems` when referencing a system as an Actor (`actor == Payments`).
        system_idx: Option<usize>,
    },
    Field {
        target: Box<Expr>,
        field: String,
        res_idx: Option<usize>,
        /// None = `.state`, Some(idx) = user field index
        field_idx: Option<usize>,
    },
    RelCall {
        name: String,
        arg0: Box<Expr>,
        arg1: Box<Expr>,
        rel_idx: Option<usize>,
    },
    InGroup {
        actor: Box<Expr>,
        group_name: String,
        group_idx: Option<usize>,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Quant {
        is_forall: bool,
        var_name: String,
        res_name: String,
        res_idx: Option<usize>,
        body: Box<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SystemDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub groups: Vec<String>,
    pub group_idxs: Vec<usize>,
    /// In a resolved view: the `system` lines of lower layers merged into this one (they may
    /// add groups). Two views share the system only if they share these too (see `report`).
    /// Repeated lines in one layer are merged by the parser without a trace: every view has
    /// all of them.
    pub redeclared_at: Vec<SrcLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub parents: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyRule {
    pub loc: SrcLoc,
    /// Field name, `"state"`, or `"*"` for any field.
    pub field: String,
    pub cond: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyDecl {
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub res_name: String,
    pub res_idx: Option<usize>,
    pub rules: Vec<PolicyRule>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub ty: ValueType,
    pub is_pii: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateMapEntry {
    pub child_state: String,
    pub parent_state: String,
    pub loc: SrcLoc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexDecl {
    pub is_unique: bool,
    pub columns: Vec<String>,
    pub loc: SrcLoc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefineResourceDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub added_states: Vec<String>,
    pub state_maps: Vec<StateMapEntry>,
    pub added_fields: Vec<FieldDecl>,
    pub added_indexes: Vec<IndexDecl>,
    pub layer_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefineActionDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub idempotent: bool,
    pub idempotency_key: Option<String>,
    pub distributed_lock: Option<String>,
    pub best_effort: bool,
    pub timeout_ms: Option<u64>,
    pub http_method: Option<String>,
    pub http_path: Option<String>,
    pub declared_faults: Vec<String>,
    pub calls: Vec<String>,
    pub branches: Vec<Branch>,
    pub layer_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DelegateItem {
    ActionCategories {
        action_name: String,
        categories: Vec<ErrorCategory>,
        loc: SrcLoc,
    },
    Event {
        event_name: String,
        loc: SrcLoc,
    },
    State {
        res_name: String,
        state_name: String,
        loc: SrcLoc,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DelegateDecl {
    pub from_layer: usize,
    pub target_layer_name: String,
    pub target_layer_idx: Option<usize>,
    pub loc: SrcLoc,
    pub items: Vec<DelegateItem>,
}

/// A `subsystem X` line. It names the subsystem of the layer whose `layer` line comes right
/// after it (the studio stores one subsystem per layer and renders each layer that way).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubsystemDecl {
    pub name: String,
    pub loc: SrcLoc,
    /// The layer declared or reopened by the `layer` line right after this line; `None` when
    /// anything else follows (another declaration, or the end of the file).
    pub layer_idx: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayerDecl {
    pub name: String,
    pub parent_name: Option<String>,
    pub parent_idx: Option<usize>,
    pub loc: SrcLoc,
    /// True for the `default` layer created for declarations made outside any `layer` line.
    pub is_implicit: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResourceDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub states: Vec<String>,
    pub state_layer: Vec<usize>,
    pub state_parent_map: Vec<Option<usize>>,
    pub initial_state: Option<String>,
    pub initial_state_idx: Option<usize>,
    pub fields: Vec<FieldDecl>,
    pub indexes: Vec<IndexDecl>,
    /// `refine resource` blocks applied to this resource in the resolved view, in order.
    /// Two views share the resource only if they share these too (see `report`).
    pub refined_at: Vec<SrcLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelationDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub left_type: ValueType,
    pub right_type: ValueType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub res_name: String,
    pub res_idx: Option<usize>,
    pub from_state: String,
    pub from_state_idx: Option<usize>,
    pub target_states: Vec<String>,
    pub target_state_idxs: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub ty: ValueType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermissionDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub action_name: String,
    pub action_idx: Option<usize>,
    pub param_names: Vec<String>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallHandler {
    pub loc: SrcLoc,
    pub category: ErrorCategory,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StmtKind {
    LetCall {
        var_name: String,
        callee: String,
        args: Vec<Expr>,
        retries: u32,
        best_effort: bool,
        /// False for the bare `call X` / `spawn X` shorthand without an argument list.
        has_arg_list: bool,
        /// Per-call failure/compensation handlers (`call Foo(...) { on Timeout { ... } }`).
        handlers: Vec<CallHandler>,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
        retries: u32,
        best_effort: bool,
        /// False for the bare `call X` / `spawn X` shorthand without an argument list.
        has_arg_list: bool,
        /// Per-call failure/compensation handlers (`call Foo(...) { on Timeout { ... } }`).
        handlers: Vec<CallHandler>,
    },
    /// Reusable local helper function invocation (`ReleaseReserve(src, amount_cents)`).
    FnCall {
        name: String,
        args: Vec<Expr>,
    },
    Spawn {
        event_name: String,
        args: Vec<Expr>,
        /// False for the bare `call X` / `spawn X` shorthand without an argument list.
        has_arg_list: bool,
    },
    Assign {
        target_name: String,
        field_name: String,
        value: Expr,
    },
    Create {
        var_name: Option<String>,
        res_name: String,
        fields: Vec<(String, Expr)>,
    },
    Upsert {
        var_name: Option<String>,
        res_name: String,
        fields: Vec<(String, Expr)>,
    },
    Delete {
        target_name: String,
        by_key: Option<Expr>,
    },
    Query {
        var_name: Option<String>,
        res_name: String,
        filter_cols: Vec<String>,
        /// Compared value per filter column (`by(col == expr)`), `None` for a bare column.
        filter_values: Vec<Option<Expr>>,
    },
    Return {
        value: Expr,
    },
    ReturnQuery {
        res_name: String,
        filter_cols: Vec<String>,
        filter_values: Vec<Option<Expr>>,
    },
    Assume {
        cond: Expr,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    Tx {
        label: Option<String>,
        locks: Vec<String>,
        body: Vec<Stmt>,
    },
    ForQuery {
        var_name: String,
        res_name: String,
        filter_cols: Vec<String>,
        /// Compared value per filter column (`by(col == expr)`), `None` for a bare column.
        filter_values: Vec<Option<Expr>>,
        body: Vec<Stmt>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stmt {
    pub loc: SrcLoc,
    pub kind: StmtKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub system_idx: Option<usize>,
    pub params: Vec<ParamDecl>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Branch {
    pub loc: SrcLoc,
    /// The layer that wrote the branch (an action's, or a `refine action`'s that added it).
    pub layer_idx: usize,
    pub category: ErrorCategory,
    pub subcode: Option<String>,
    pub spawns: Vec<String>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventHandler {
    pub loc: SrcLoc,
    pub state_name: String,
    pub state_idx: Option<usize>,
    pub calls: Vec<String>,
    pub spawns: Vec<String>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActionDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub system_idx: Option<usize>,
    pub idempotent: bool,
    pub idempotency_key: Option<String>,
    pub distributed_lock: Option<String>,
    pub best_effort: bool,
    pub timeout_ms: Option<u64>,
    pub http_method: Option<String>,
    pub http_path: Option<String>,
    pub params: Vec<ParamDecl>,
    pub return_type: Option<ValueType>,
    /// Infrastructure faults explicitly declared on this action (or refined onto it).
    pub declared_faults: Vec<String>,
    /// Active faults that must be covered when verifying the target layer.
    pub required_faults: Vec<String>,
    /// Faults any layer delegates to this action in a layer of the verified chain. A handler
    /// for one is legitimate even in a view whose own layers never raise the fault (e.g. a
    /// sibling leaf of the delegating layer), where it is just a branch that never runs.
    pub delegated_faults: Vec<String>,
    /// Other actions called by this action (from header `calls` or `body` statements).
    pub calls: Vec<String>,
    pub branches: Vec<Branch>,
    /// `refine action` blocks and `delegate` items that changed this action in the resolved
    /// view, in order. Two views share the action only if they share these too (see `report`).
    pub refined_at: Vec<SrcLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventDecl {
    pub name: String,
    pub loc: SrcLoc,
    pub layer_idx: usize,
    pub system_idx: Option<usize>,
    pub idempotent: bool,
    pub idempotency_key: Option<String>,
    pub distributed_lock: Option<String>,
    pub params: Vec<ParamDecl>,
    pub calls: Vec<String>,
    pub handlers: Vec<EventHandler>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Spec {
    /// Paths of all parsed files, indexed by `SrcLoc::file`.
    pub source_files: Vec<String>,
    pub subsystems: Vec<SubsystemDecl>,
    pub systems: Vec<SystemDecl>,
    pub imports: Vec<String>,
    pub layers: Vec<LayerDecl>,
    pub refine_resources: Vec<RefineResourceDecl>,
    pub refine_actions: Vec<RefineActionDecl>,
    pub delegates: Vec<DelegateDecl>,

    pub groups: Vec<GroupDecl>,
    pub group_closure: Vec<Vec<bool>>,
    pub resources: Vec<ResourceDecl>,
    pub relations: Vec<RelationDecl>,
    pub rules: Vec<RuleDecl>,
    pub liveness: Vec<LivenessDecl>,
    pub permissions: Vec<PermissionDecl>,
    pub policies: Vec<PolicyDecl>,
    pub actions: Vec<ActionDecl>,
    pub events: Vec<EventDecl>,
    pub functions: Vec<FnDecl>,
    /// Filled by layer resolution, from every layer of the spec (also those outside the
    /// resolved view): the layers that declare each field and state of each resource name.
    pub member_layers: MemberLayers,
}

/// Which layers declare a resource's fields and states: its declaration and every `refine
/// resource` of it. Keyed by resource name, then member name. Sema checks with it that a
/// reference names a member its writer's layer (or an ancestor) declares.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct MemberLayers {
    pub fields: std::collections::HashMap<(String, String), Vec<usize>>,
    pub states: std::collections::HashMap<(String, String), Vec<usize>>,
    pub systems: std::collections::HashMap<String, Vec<usize>>,
    /// Per layer, its entry and exit time in a depth-first walk of the layer tree: layer `v`
    /// sees layer `d` (its own or an ancestor) iff `d`'s interval contains `v`'s.
    pub layer_span: Vec<(usize, usize)>,
}

impl MemberLayers {
    fn sees(&self, viewer: usize, declared_in: usize) -> bool {
        match (self.layer_span.get(viewer), self.layer_span.get(declared_in)) {
            (Some(v), Some(d)) => d.0 <= v.0 && v.1 <= d.1,
            _ => false,
        }
    }

    /// True if only layers below `writer` declare `layers`' member: a reference to it
    /// written in `writer` means nothing in `writer`'s own view.
    fn only_below(&self, layers: Option<&Vec<usize>>, writer: usize) -> bool {
        let Some(layers) = layers else { return false };
        !layers.iter().any(|&d| self.sees(writer, d)) && layers.iter().any(|&d| self.sees(d, writer))
    }

    pub fn field_only_below(&self, res: &str, field: &str, writer: usize) -> bool {
        self.only_below(self.fields.get(&(res.to_string(), field.to_string())), writer)
    }

    pub fn state_only_below(&self, res: &str, state: &str, writer: usize) -> bool {
        self.only_below(self.states.get(&(res.to_string(), state.to_string())), writer)
    }

    pub fn system_only_below(&self, sys: &str, writer: usize) -> bool {
        self.only_below(self.systems.get(sys), writer)
    }
}

/// The writer-layer error message for a field or state (`what`) named `name`.
pub fn lower_layer_member_error(what: &str, name: &str) -> String {
    format!(
        "unknown {} '{}': only a lower layer declares it, and a layer can only refer to its own and its ancestors' declarations",
        what, name
    )
}
