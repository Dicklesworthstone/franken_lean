//! Independent term facts and capture-avoiding rewrites over checker-owned arenas.
//!
//! This module deliberately derives scope and traversal facts from the wire nodes
//! themselves. It never consumes the primary expression data word. Rewrites are
//! memoized per (node, binder context) when variables can be affected: the shared
//! wire schema meets one node beneath different binder depths. Independently
//! derived input-scope facts prove when a rewrite is a pure copy, allowing those
//! subterms to retain their sharing across depths and substitution input roles.

use std::collections::BTreeMap;

use crate::wire::{
    ExprId, ExprNode, LevelId, LevelNode, MAX_BVAR_INDEX, SmallLevels, WireExpr, WireName,
    expression_owned_units, level_owned_units, name_owned_units, usize_units,
};

/// Exact root facts used by checker traversal and pruning.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TermFacts {
    /// One more than the largest bound index that remains external at this root.
    pub external_bound_span: u32,
    pub contains_free: bool,
    pub contains_expression_meta: bool,
    pub contains_universe_meta: bool,
    pub contains_universe_parameter: bool,
    /// Constructor depth saturated at 255, matching the shared schema covenant.
    pub approximate_depth: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TermLimit {
    Steps,
    OutputUnits,
    ArenaNodes,
    BoundIndex,
}

/// Work bounds for one facts walk or rewrite.
///
/// Output units count expression and universe nodes, name parts, metadata
/// entries, level references, natural limbs, and owned UTF-8 bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TermBudget {
    pub max_steps: u64,
    pub max_output_units: u64,
    pub max_arena_nodes: u64,
}

impl TermBudget {
    pub const fn new(max_steps: u64, max_output_units: u64) -> TermBudget {
        TermBudget {
            max_steps,
            max_output_units,
            max_arena_nodes: u32::MAX as u64,
        }
    }

    pub const fn with_max_arena_nodes(mut self, max_arena_nodes: u64) -> TermBudget {
        self.max_arena_nodes = max_arena_nodes;
        self
    }

    pub const fn unlimited() -> TermBudget {
        TermBudget::new(u64::MAX, u64::MAX)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermStop {
    Resource {
        limit: TermLimit,
        allowed: u64,
        observed: u64,
        at: usize,
        completed_steps: u64,
    },
    Cancelled {
        at: usize,
        polls: u64,
        completed_steps: u64,
    },
}

impl TermStop {
    pub(crate) const fn is_cancelled(&self) -> bool {
        matches!(self, TermStop::Cancelled { .. })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TermInput {
    Subject,
    Replacement,
}

/// A broken private arena invariant is an internal fault, never a user rejection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermFault {
    MissingExpression {
        input: TermInput,
        index: usize,
    },
    NonBackwardExpressionReference {
        input: TermInput,
        parent: usize,
        child: usize,
    },
    MissingLevel {
        input: TermInput,
        index: usize,
    },
    NonBackwardLevelReference {
        input: TermInput,
        parent: usize,
        child: usize,
    },
    ValueStack {
        entries: usize,
    },
}

/// Completed value, typed non-answer, or typed implementation fault.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermOutcome<T> {
    Complete(T),
    Inconclusive(TermStop),
    InternalFault(TermFault),
}

enum Halt {
    Stop(TermStop),
    Fault(TermFault),
    LooseBoundVariables { external_bound_span: u32 },
}

fn outcome<T>(result: Result<T, Halt>) -> TermOutcome<T> {
    match result {
        Ok(value) => TermOutcome::Complete(value),
        Err(Halt::Stop(stop)) => TermOutcome::Inconclusive(stop),
        Err(Halt::Fault(fault)) => TermOutcome::InternalFault(fault),
        Err(Halt::LooseBoundVariables { .. }) => {
            TermOutcome::InternalFault(TermFault::ValueStack { entries: 0 })
        }
    }
}

fn outcome_or_loose<T>(result: Result<T, Halt>) -> Result<TermOutcome<T>, u32> {
    match result {
        Ok(value) => Ok(TermOutcome::Complete(value)),
        Err(Halt::Stop(stop)) => Ok(TermOutcome::Inconclusive(stop)),
        Err(Halt::Fault(fault)) => Ok(TermOutcome::InternalFault(fault)),
        Err(Halt::LooseBoundVariables {
            external_bound_span,
        }) => Err(external_bound_span),
    }
}

struct Control<'a> {
    budget: TermBudget,
    steps: u64,
    output_units: u64,
    polls: u64,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl<'a> Control<'a> {
    fn new(budget: TermBudget, cancelled: &'a mut dyn FnMut() -> bool) -> Control<'a> {
        Control {
            budget,
            steps: 0,
            output_units: 0,
            polls: 0,
            cancelled,
        }
    }

    fn poll(&mut self, at: usize) -> Result<(), Halt> {
        self.polls = self.polls.saturating_add(1);
        if (self.cancelled)() {
            return Err(Halt::Stop(TermStop::Cancelled {
                at,
                polls: self.polls,
                completed_steps: self.steps,
            }));
        }
        Ok(())
    }

    fn step(&mut self, at: usize) -> Result<(), Halt> {
        self.poll(at)?;
        let observed = self.steps.saturating_add(1);
        if observed > self.budget.max_steps {
            return Err(Halt::Stop(TermStop::Resource {
                limit: TermLimit::Steps,
                allowed: self.budget.max_steps,
                observed,
                at,
                completed_steps: self.steps,
            }));
        }
        self.steps = observed;
        Ok(())
    }

    fn output(&mut self, units: u64, at: usize) -> Result<(), Halt> {
        self.poll(at)?;
        let observed = self.output_units.saturating_add(units);
        if observed > self.budget.max_output_units {
            return Err(Halt::Stop(TermStop::Resource {
                limit: TermLimit::OutputUnits,
                allowed: self.budget.max_output_units,
                observed,
                at,
                completed_steps: self.steps,
            }));
        }
        self.output_units = observed;
        Ok(())
    }

    fn bound_index(&self, observed: u64, at: usize) -> Halt {
        Halt::Stop(TermStop::Resource {
            limit: TermLimit::BoundIndex,
            allowed: u64::from(MAX_BVAR_INDEX),
            observed,
            at,
            completed_steps: self.steps,
        })
    }

    fn arena_nodes(&self, observed: u64, at: usize) -> Halt {
        Halt::Stop(TermStop::Resource {
            limit: TermLimit::ArenaNodes,
            allowed: self.budget.max_arena_nodes.min(u64::from(u32::MAX)),
            observed,
            at,
            completed_steps: self.steps,
        })
    }

    fn admit_arena_node(&self, observed: u64, at: usize) -> Result<(), Halt> {
        if observed > self.budget.max_arena_nodes.min(u64::from(u32::MAX)) {
            return Err(self.arena_nodes(observed, at));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct UniverseMarks {
    meta: bool,
    parameter: bool,
}

impl UniverseMarks {
    fn union(self, other: UniverseMarks) -> UniverseMarks {
        UniverseMarks {
            meta: self.meta || other.meta,
            parameter: self.parameter || other.parameter,
        }
    }
}

impl TermFacts {
    fn union(self, other: TermFacts) -> TermFacts {
        TermFacts {
            external_bound_span: self.external_bound_span.max(other.external_bound_span),
            contains_free: self.contains_free || other.contains_free,
            contains_expression_meta: self.contains_expression_meta
                || other.contains_expression_meta,
            contains_universe_meta: self.contains_universe_meta || other.contains_universe_meta,
            contains_universe_parameter: self.contains_universe_parameter
                || other.contains_universe_parameter,
            approximate_depth: self.approximate_depth.max(other.approximate_depth),
        }
    }

    fn beneath_binder(self) -> TermFacts {
        TermFacts {
            external_bound_span: self.external_bound_span.saturating_sub(1),
            ..self
        }
    }

    fn parent(self) -> TermFacts {
        TermFacts {
            approximate_depth: self.approximate_depth.saturating_add(1),
            ..self
        }
    }

    fn with_universes(mut self, marks: UniverseMarks) -> TermFacts {
        self.contains_universe_meta |= marks.meta;
        self.contains_universe_parameter |= marks.parameter;
        self
    }
}

fn prior_level(marks: &[UniverseMarks], id: LevelId, parent: usize) -> Result<UniverseMarks, Halt> {
    if id.index() >= parent {
        return Err(Halt::Fault(TermFault::NonBackwardLevelReference {
            input: TermInput::Subject,
            parent,
            child: id.index(),
        }));
    }
    marks
        .get(id.index())
        .copied()
        .ok_or(Halt::Fault(TermFault::MissingLevel {
            input: TermInput::Subject,
            index: id.index(),
        }))
}

fn prior_expr(facts: &[TermFacts], id: ExprId, parent: usize) -> Result<TermFacts, Halt> {
    if id.index() >= parent {
        return Err(Halt::Fault(TermFault::NonBackwardExpressionReference {
            input: TermInput::Subject,
            parent,
            child: id.index(),
        }));
    }
    facts
        .get(id.index())
        .copied()
        .ok_or(Halt::Fault(TermFault::MissingExpression {
            input: TermInput::Subject,
            index: id.index(),
        }))
}

fn inspect_inner(term: &WireExpr, control: &mut Control<'_>) -> Result<TermFacts, Halt> {
    let facts = inspect_nodes_inner(term, control)?;
    facts
        .get(term.root().index())
        .copied()
        .ok_or(Halt::Fault(TermFault::MissingExpression {
            input: TermInput::Subject,
            index: term.root().index(),
        }))
}

fn inspect_nodes_inner(term: &WireExpr, control: &mut Control<'_>) -> Result<Vec<TermFacts>, Halt> {
    let mut universe_marks = Vec::new();
    for (index, node) in term.levels().iter().enumerate() {
        control.step(index)?;
        let marks = match node {
            LevelNode::Zero => UniverseMarks::default(),
            LevelNode::Succ(child) => prior_level(&universe_marks, *child, index)?,
            LevelNode::Max(left, right) | LevelNode::IMax(left, right) => prior_level(
                &universe_marks,
                *left,
                index,
            )?
            .union(prior_level(&universe_marks, *right, index)?),
            LevelNode::Parameter(_) => UniverseMarks {
                parameter: true,
                ..UniverseMarks::default()
            },
            LevelNode::Meta(_) => UniverseMarks {
                meta: true,
                ..UniverseMarks::default()
            },
        };
        universe_marks.push(marks);
    }

    let mut facts = Vec::new();
    for (index, node) in term.nodes().iter().enumerate() {
        control.step(index)?;
        let value = match node {
            ExprNode::Bound { index } => TermFacts {
                external_bound_span: index.saturating_add(1),
                ..TermFacts::default()
            },
            ExprNode::Free { .. } => TermFacts {
                contains_free: true,
                ..TermFacts::default()
            },
            ExprNode::Meta { .. } => TermFacts {
                contains_expression_meta: true,
                ..TermFacts::default()
            },
            ExprNode::Sort { level } => TermFacts::default().with_universes(
                universe_marks
                    .get(level.index())
                    .copied()
                    .ok_or(Halt::Fault(TermFault::MissingLevel {
                        input: TermInput::Subject,
                        index: level.index(),
                    }))?,
            ),
            ExprNode::Constant { levels, .. } => {
                let mut marks = UniverseMarks::default();
                for level in levels {
                    marks = marks.union(universe_marks.get(level.index()).copied().ok_or(
                        Halt::Fault(TermFault::MissingLevel {
                            input: TermInput::Subject,
                            index: level.index(),
                        }),
                    )?);
                }
                TermFacts::default().with_universes(marks)
            }
            ExprNode::Apply { function, argument } => prior_expr(&facts, *function, index)?
                .union(prior_expr(&facts, *argument, index)?)
                .parent(),
            ExprNode::Lambda {
                binder_type, body, ..
            }
            | ExprNode::Forall {
                binder_type, body, ..
            } => prior_expr(&facts, *binder_type, index)?
                .union(prior_expr(&facts, *body, index)?.beneath_binder())
                .parent(),
            ExprNode::Let {
                type_, value, body, ..
            } => prior_expr(&facts, *type_, index)?
                .union(prior_expr(&facts, *value, index)?)
                .union(prior_expr(&facts, *body, index)?.beneath_binder())
                .parent(),
            ExprNode::NatLiteral { .. } | ExprNode::StringLiteral(_) => TermFacts::default(),
            ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
                prior_expr(&facts, *expression, index)?.parent()
            }
        };
        facts.push(value);
    }
    Ok(facts)
}

pub fn inspect(term: &WireExpr, budget: TermBudget) -> TermOutcome<TermFacts> {
    inspect_with(term, budget, || false)
}

pub fn inspect_with(
    term: &WireExpr,
    budget: TermBudget,
    mut cancelled: impl FnMut() -> bool,
) -> TermOutcome<TermFacts> {
    let mut control = Control::new(budget, &mut cancelled);
    outcome(inspect_inner(term, &mut control))
}

/// [`inspect`]'s facts for every node of `term`, indexed by [`ExprId`], so a
/// caller asking about many subterms of one arena validates and walks it once.
pub(crate) fn inspect_nodes_with(
    term: &WireExpr,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<Vec<TermFacts>> {
    let mut control = Control::new(budget, cancelled);
    outcome(inspect_nodes_inner(term, &mut control))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Mode {
    /// No variable in this subterm can be affected by the operation. Unlike a
    /// rewrite, this mode is independent of the occurrence's binder depth.
    Copy,
    Rewrite {
        scope: u64,
    },
    Raise {
        amount: u64,
        cutoff: u64,
    },
}

#[derive(Debug, Clone, Copy)]
enum Operation<'a> {
    Raise,
    Bound {
        target: u32,
    },
    Close {
        name: &'a WireName,
    },
    CloseMany {
        ordinals: &'a BTreeMap<WireName, u32>,
        binder_count: u32,
    },
    OpenMany {
        names: &'a [&'a WireName],
    },
    SubstituteMany {
        replacements: &'a [(&'a WireExpr, ExprId)],
        closed_replacements: bool,
        forbid_loose: bool,
    },
    Free {
        name: &'a WireName,
    },
}

/// Internal arena selector for [`Transformer`]. Slot 0 is always the subject;
/// slots `>= 1` are distinct replacement arenas deduplicated by pointer identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct ArenaSlot(u32);

impl ArenaSlot {
    const SUBJECT: ArenaSlot = ArenaSlot(0);

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }

    fn to_term_input(self) -> TermInput {
        if self.0 == 0 {
            TermInput::Subject
        } else {
            TermInput::Replacement
        }
    }
}

struct SmallArenas<'a> {
    first: &'a WireExpr,
    second: Option<&'a WireExpr>,
    extra: Vec<&'a WireExpr>,
}

impl<'a> SmallArenas<'a> {
    #[inline]
    fn new(subject: &'a WireExpr) -> Self {
        Self {
            first: subject,
            second: None,
            extra: Vec::new(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        1 + usize::from(self.second.is_some()) + self.extra.len()
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&'a WireExpr> {
        match index {
            0 => Some(self.first),
            1 => self.second,
            n => self.extra.get(n - 2).copied(),
        }
    }

    fn intern(&mut self, term: &'a WireExpr) -> ArenaSlot {
        if std::ptr::eq(self.first, term) {
            return ArenaSlot(0);
        }
        if let Some(second) = self.second {
            if std::ptr::eq(second, term) {
                return ArenaSlot(1);
            }
        } else {
            self.second = Some(term);
            return ArenaSlot(1);
        }
        for (i, existing) in self.extra.iter().enumerate() {
            if std::ptr::eq(*existing, term) {
                return ArenaSlot((i + 2) as u32);
            }
        }
        let slot = ArenaSlot((self.extra.len() + 2) as u32);
        self.extra.push(term);
        slot
    }
}

struct SmallCompactLevelMaps {
    first: CompactLevelMap,
    second: CompactLevelMap,
    extra: Vec<CompactLevelMap>,
}

impl SmallCompactLevelMaps {
    #[inline]
    fn new(arena_count: usize) -> Self {
        let extra = if arena_count > 2 {
            (2..arena_count)
                .map(|_| CompactLevelMap::default())
                .collect()
        } else {
            Vec::new()
        };
        Self {
            first: CompactLevelMap::default(),
            second: CompactLevelMap::default(),
            extra,
        }
    }

    #[inline]
    fn get(&self, index: usize) -> &CompactLevelMap {
        match index {
            0 => &self.first,
            1 => &self.second,
            n => &self.extra[n - 2],
        }
    }

    #[inline]
    fn get_mut(&mut self, index: usize) -> &mut CompactLevelMap {
        match index {
            0 => &mut self.first,
            1 => &mut self.second,
            n => &mut self.extra[n - 2],
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct TransformPlan<'a> {
    replacement: Option<(&'a WireExpr, ExprId)>,
    operation: Operation<'a>,
    root_mode: Mode,
    compact_levels: bool,
}

#[derive(Debug, Clone, Copy)]
enum FreeAction {
    Retain,
    Close { index: u64 },
    Replace { scope: u64 },
}

#[derive(Debug, Clone, Copy)]
enum Task {
    Visit {
        input: ArenaSlot,
        id: ExprId,
        mode: Mode,
    },
    /// Build an `Apply` node from the top two values and record under `VisitKey`.
    BuildApply(VisitKey),
    /// Build a non-`Apply` interior node (`key.0`, `key.1`) and record under `VisitKey`.
    BuildNode(VisitKey),
    /// The redirected replacement visit keyed here has just left its result on the value stack.
    Record(VisitKey),
}

/// What a visit's output depends on besides the fixed operation and
/// replacement: which arena, which node, and the binder context it is met in.
type VisitKey = (ArenaSlot, ExprId, Mode);

/// A deterministic multiplicative hasher for the transform memo, which is only
/// ever looked up, never iterated. `std`'s keyed default costs more than the
/// rewrite it saves on the small keys here.
#[derive(Default, Clone, Copy)]
struct KeyHasher(u64);

impl KeyHasher {
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl std::hash::Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.add(u64::from(*byte));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    fn write_isize(&mut self, value: isize) {
        self.add(value as u64);
    }
}

type VisitMemo =
    std::collections::HashMap<VisitKey, ExprId, std::hash::BuildHasherDefault<KeyHasher>>;

/// Raw, occurrence-independent scope facts. These describe the INPUT node,
/// not its rewritten result. They are learned on the ordinary postorder walk,
/// so preserving an unaffected DAG needs neither another traversal nor facts
/// imported from the primary checker.
#[derive(Clone, Copy, Default)]
struct RewriteScope {
    external: u64,
    free: bool,
}

impl RewriteScope {
    fn union(self, other: Self) -> Self {
        Self {
            external: self.external.max(other.external),
            free: self.free || other.free,
        }
    }

    fn beneath_binder(self) -> Self {
        Self {
            external: self.external.saturating_sub(1),
            ..self
        }
    }
}

type ScopeMemo = std::collections::HashMap<
    (ArenaSlot, ExprId),
    RewriteScope,
    std::hash::BuildHasherDefault<KeyHasher>,
>;

type SubjectScopeMemo =
    std::collections::HashMap<ExprId, RewriteScope, std::hash::BuildHasherDefault<KeyHasher>>;

const UNVISITED_SCOPE: RewriteScope = RewriteScope {
    external: u64::MAX,
    free: false,
};

const DENSE_REWRITE_MAX_NODES: usize = 2048;

enum Scopes {
    Small {
        slots: usize,
        subject: Vec<RewriteScope>,
        overflow: ScopeMemo,
    },
    Sparse {
        subject: SubjectScopeMemo,
        overflow: ScopeMemo,
    },
}

impl Scopes {
    #[inline]
    fn get(&self, input: ArenaSlot, id: ExprId) -> Option<RewriteScope> {
        match self {
            Self::Small {
                subject, overflow, ..
            } => {
                if input == ArenaSlot::SUBJECT {
                    subject
                        .get(id.index())
                        .copied()
                        .filter(|scope| scope.external != u64::MAX)
                } else if overflow.is_empty() {
                    None
                } else {
                    overflow.get(&(input, id)).copied()
                }
            }
            Self::Sparse { subject, overflow } => {
                if input == ArenaSlot::SUBJECT {
                    if subject.is_empty() {
                        None
                    } else {
                        subject.get(&id).copied()
                    }
                } else if overflow.is_empty() {
                    None
                } else {
                    overflow.get(&(input, id)).copied()
                }
            }
        }
    }

    #[inline]
    fn insert(&mut self, input: ArenaSlot, id: ExprId, scope: RewriteScope) {
        match self {
            Self::Small {
                slots,
                subject,
                overflow,
            } => {
                if input == ArenaSlot::SUBJECT {
                    if subject.is_empty() {
                        subject.resize(*slots, UNVISITED_SCOPE);
                    }
                    if let Some(slot) = subject.get_mut(id.index()) {
                        *slot = scope;
                    }
                } else {
                    overflow.insert((input, id), scope);
                }
            }
            Self::Sparse { subject, overflow } => {
                if input == ArenaSlot::SUBJECT {
                    subject.insert(id, scope);
                } else {
                    overflow.insert((input, id), scope);
                }
            }
        }
    }
}

/// Per-output-node subject `ExprId` for closed (`external == 0`) subterms.
pub(crate) type ClosedOrigins = Vec<Option<ExprId>>;

/// Past this many subject nodes a pure copy keys its visits in a sparse map
/// keyed only by `ExprId`, avoiding allocating and zeroing large dense tables
/// when copying a small subterm from a large arena.
const DENSE_COPY_MAX_NODES: usize = 2048;

type SparseCopyMemo =
    std::collections::HashMap<ExprId, ExprId, std::hash::BuildHasherDefault<KeyHasher>>;

/// The visits already rewritten, keyed by what their output depends on.
enum Visited {
    /// A pure copy rewrites nothing, so a node's output is the same in every
    /// binder context. One slot per subject node (its output index plus one; 0 is
    /// unvisited) keeps all of the input's sharing and costs no hashing.
    Copy { slots: usize, table: Vec<u32> },
    /// Pure copy from a large arena: pay only for reachable nodes.
    CopySparse(SparseCopyMemo),
    /// Fast path for small-subject rewrites: subject nodes at `Mode::Rewrite { scope: 0 }`
    /// or `Mode::Copy` use lazily allocated O(1) dense tables (`slot = done.index() + 1`,
    /// 0 = unvisited), avoiding HashMap allocation unless nested binders or replacements occur.
    KeyedSmall {
        slots: usize,
        subject_scope0: Vec<u32>,
        subject_copy: Vec<u32>,
        overflow: VisitMemo,
    },
    /// Large-arena rewrites keep compact 8-byte `ExprId -> ExprId` maps for the
    /// dominant `(SUBJECT, id, Rewrite{0})` and `(SUBJECT, id, Copy)` keys,
    /// reserving the wide 48-byte `VisitMemo` only for nested scopes or replacements.
    Keyed {
        subject_scope0: SparseCopyMemo,
        subject_copy: SparseCopyMemo,
        overflow: VisitMemo,
    },
}

impl Visited {
    #[inline]
    fn get(&self, key: &VisitKey) -> Option<ExprId> {
        match self {
            Visited::Copy { table, .. } => table
                .get(key.1.index())
                .and_then(|slot| slot.checked_sub(1))
                .and_then(|index| ExprId::from_index(index as usize)),
            Visited::CopySparse(memo) => {
                if memo.is_empty() {
                    None
                } else {
                    memo.get(&key.1).copied()
                }
            }
            Visited::KeyedSmall {
                subject_scope0,
                subject_copy,
                overflow,
                ..
            } => {
                if key.0 == ArenaSlot::SUBJECT {
                    if key.2 == Mode::Copy {
                        return subject_copy
                            .get(key.1.index())
                            .and_then(|slot| slot.checked_sub(1))
                            .and_then(|index| ExprId::from_index(index as usize));
                    }
                    if key.2 == (Mode::Rewrite { scope: 0 }) {
                        return subject_scope0
                            .get(key.1.index())
                            .and_then(|slot| slot.checked_sub(1))
                            .and_then(|index| ExprId::from_index(index as usize));
                    }
                }
                if overflow.is_empty() {
                    None
                } else {
                    overflow.get(key).copied()
                }
            }
            Visited::Keyed {
                subject_scope0,
                subject_copy,
                overflow,
            } => {
                if key.0 == ArenaSlot::SUBJECT {
                    if key.2 == Mode::Copy {
                        return if subject_copy.is_empty() {
                            None
                        } else {
                            subject_copy.get(&key.1).copied()
                        };
                    }
                    if key.2 == (Mode::Rewrite { scope: 0 }) {
                        return if subject_scope0.is_empty() {
                            None
                        } else {
                            subject_scope0.get(&key.1).copied()
                        };
                    }
                }
                if overflow.is_empty() {
                    None
                } else {
                    overflow.get(key).copied()
                }
            }
        }
    }

    #[inline]
    fn insert(&mut self, key: VisitKey, done: ExprId) {
        match self {
            Visited::Copy { slots, table } => {
                if table.is_empty() {
                    table.resize(*slots, 0);
                }
                if let (Some(slot), Ok(index)) =
                    (table.get_mut(key.1.index()), u32::try_from(done.index()))
                {
                    *slot = index.saturating_add(1);
                }
            }
            Visited::CopySparse(memo) => {
                memo.insert(key.1, done);
            }
            Visited::KeyedSmall {
                slots,
                subject_scope0,
                subject_copy,
                overflow,
            } => {
                if key.0 == ArenaSlot::SUBJECT {
                    if key.2 == Mode::Copy {
                        if subject_copy.is_empty() {
                            subject_copy.resize(*slots, 0);
                        }
                        if let (Some(slot), Ok(index)) = (
                            subject_copy.get_mut(key.1.index()),
                            u32::try_from(done.index()),
                        ) {
                            *slot = index.saturating_add(1);
                        }
                        return;
                    }
                    if key.2 == (Mode::Rewrite { scope: 0 }) {
                        if subject_scope0.is_empty() {
                            subject_scope0.resize(*slots, 0);
                        }
                        if let (Some(slot), Ok(index)) = (
                            subject_scope0.get_mut(key.1.index()),
                            u32::try_from(done.index()),
                        ) {
                            *slot = index.saturating_add(1);
                        }
                        return;
                    }
                }
                overflow.insert(key, done);
            }
            Visited::Keyed {
                subject_scope0,
                subject_copy,
                overflow,
            } => {
                if key.0 == ArenaSlot::SUBJECT {
                    if key.2 == Mode::Copy {
                        subject_copy.insert(key.1, done);
                        return;
                    }
                    if key.2 == (Mode::Rewrite { scope: 0 }) {
                        subject_scope0.insert(key.1, done);
                        return;
                    }
                }
                overflow.insert(key, done);
            }
        }
    }
}

struct SmallExprIds {
    inline: [ExprId; 16],
    inline_len: usize,
    spill: Vec<ExprId>,
}

impl SmallExprIds {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [ExprId::ZERO; 16],
            inline_len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, id: ExprId) {
        if self.spill.is_empty() && self.inline_len < self.inline.len() {
            self.inline[self.inline_len] = id;
            self.inline_len += 1;
        } else {
            self.spill.push(id);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<ExprId> {
        if let Some(id) = self.spill.pop() {
            return Some(id);
        }
        if self.inline_len > 0 {
            self.inline_len -= 1;
            return Some(self.inline[self.inline_len]);
        }
        None
    }

    #[inline]
    fn last(&self) -> Option<&ExprId> {
        if let Some(id) = self.spill.last() {
            return Some(id);
        }
        if self.inline_len > 0 {
            return Some(&self.inline[self.inline_len - 1]);
        }
        None
    }

    #[inline]
    fn len(&self) -> usize {
        self.inline_len + self.spill.len()
    }
}

/// Reusable per-thread working buffers for [`Transformer`] so hot-path
/// term substitutions avoid 7-10 heap `malloc`/`realloc`/`free` cycles per call.
/// Capacities above `MAX_SCRATCH_CAP` are dropped on return to keep TLS RSS tiny.
#[derive(Default)]
struct TransformerScratch {
    tasks: Vec<Task>,
    level_stack: Vec<(LevelId, bool)>,
    opened_names: Vec<Option<ExprId>>,
    visit_u32_a: Vec<u32>,
    visit_u32_b: Vec<u32>,
    visit_overflow: VisitMemo,
    visit_sparse_a: SparseCopyMemo,
    visit_sparse_b: SparseCopyMemo,
    scope_dense: Vec<RewriteScope>,
    scope_subject: SubjectScopeMemo,
    scope_overflow: ScopeMemo,
}

const MAX_SCRATCH_CAP: usize = 4096;

thread_local! {
    static TRANSFORMER_SCRATCH: std::cell::RefCell<Option<TransformerScratch>> =
        const { std::cell::RefCell::new(None) };
}

fn take_transformer_scratch() -> TransformerScratch {
    TRANSFORMER_SCRATCH
        .try_with(|cell| cell.borrow_mut().take())
        .ok()
        .flatten()
        .unwrap_or_default()
}

fn clear_or_drop_vec<T>(mut v: Vec<T>) -> Vec<T> {
    if v.capacity() > MAX_SCRATCH_CAP {
        Vec::new()
    } else {
        v.clear();
        v
    }
}

fn clear_or_drop_map<K, V, S: Default>(
    mut m: std::collections::HashMap<K, V, S>,
) -> std::collections::HashMap<K, V, S> {
    if m.capacity() > MAX_SCRATCH_CAP {
        std::collections::HashMap::with_hasher(S::default())
    } else {
        m.clear();
        m
    }
}

struct Transformer<'a, 'c> {
    arenas: SmallArenas<'a>,
    subject_root: ExprId,
    replacement: Option<(ArenaSlot, ExprId)>,
    replacement_slots: Vec<(ArenaSlot, ExprId)>,
    operation: Operation<'a>,
    control: Control<'c>,
    nodes: Vec<ExprNode>,
    levels: Vec<LevelNode>,
    level_maps: Vec<Option<Vec<LevelId>>>,
    compact_level_maps: SmallCompactLevelMaps,
    level_stack: Vec<(LevelId, bool)>,
    compact_levels: bool,
    values: SmallExprIds,
    tasks: Vec<Task>,
    /// Each affected (arena, node, binder context) is rewritten once. Proven
    /// copies share one entry across contexts, without reusing a changed result
    /// as the original input node.
    memo: Visited,
    scopes: Option<Scopes>,
    closed_origins: Option<ClosedOrigins>,
    /// An opened local is free at every binder depth. Share its emitted node
    /// across distinct bound occurrences, as single-binder substitution shares
    /// its replacement. Unused telescope positions need no cache entry.
    opened_names: Vec<Option<ExprId>>,
    /// Unused scratch buffers parked during this run and reclaimed on drop.
    parked_scratch: TransformerScratch,
}

impl Drop for Transformer<'_, '_> {
    fn drop(&mut self) {
        let mut scratch = std::mem::take(&mut self.parked_scratch);
        scratch.tasks = clear_or_drop_vec(std::mem::take(&mut self.tasks));
        scratch.level_stack = clear_or_drop_vec(std::mem::take(&mut self.level_stack));
        scratch.opened_names = clear_or_drop_vec(std::mem::take(&mut self.opened_names));
        let memo = std::mem::replace(
            &mut self.memo,
            Visited::Copy {
                slots: 0,
                table: Vec::new(),
            },
        );
        match memo {
            Visited::Copy { table, .. } => {
                scratch.visit_u32_a = clear_or_drop_vec(table);
            }
            Visited::CopySparse(m) => {
                scratch.visit_sparse_a = clear_or_drop_map(m);
            }
            Visited::KeyedSmall {
                subject_scope0,
                subject_copy,
                overflow,
                ..
            } => {
                scratch.visit_u32_a = clear_or_drop_vec(subject_scope0);
                scratch.visit_u32_b = clear_or_drop_vec(subject_copy);
                scratch.visit_overflow = clear_or_drop_map(overflow);
            }
            Visited::Keyed {
                subject_scope0,
                subject_copy,
                overflow,
            } => {
                scratch.visit_sparse_a = clear_or_drop_map(subject_scope0);
                scratch.visit_sparse_b = clear_or_drop_map(subject_copy);
                scratch.visit_overflow = clear_or_drop_map(overflow);
            }
        }
        if let Some(scopes) = self.scopes.take() {
            match scopes {
                Scopes::Small {
                    subject, overflow, ..
                } => {
                    scratch.scope_dense = clear_or_drop_vec(subject);
                    scratch.scope_overflow = clear_or_drop_map(overflow);
                }
                Scopes::Sparse { subject, overflow } => {
                    scratch.scope_subject = clear_or_drop_map(subject);
                    scratch.scope_overflow = clear_or_drop_map(overflow);
                }
            }
        }
        let _ = TRANSFORMER_SCRATCH.try_with(|cell| {
            let mut slot = cell.borrow_mut();
            if slot.is_none() {
                *slot = Some(scratch);
            }
        });
    }
}

impl<'a, 'c> Transformer<'a, 'c> {
    fn new(
        subject: &'a WireExpr,
        subject_root: ExprId,
        plan: TransformPlan<'a>,
        budget: TermBudget,
        cancelled: &'c mut dyn FnMut() -> bool,
        track_closed_origins: bool,
    ) -> Transformer<'a, 'c> {
        let mut scratch = take_transformer_scratch();
        let mut arenas = SmallArenas::new(subject);
        let replacement = plan
            .replacement
            .map(|(term, root)| (arenas.intern(term), root));
        let replacement_slots = match plan.operation {
            Operation::SubstituteMany { replacements, .. } => replacements
                .iter()
                .map(|&(term, root)| (arenas.intern(term), root))
                .collect(),
            _ => Vec::new(),
        };
        let arena_count = arenas.len();
        let need_scopes = track_closed_origins
            || !(plan.replacement.is_none()
                && matches!(plan.operation, Operation::Raise)
                && matches!(plan.root_mode, Mode::Rewrite { .. }));
        let scopes = need_scopes.then(|| {
            let slots = subject_root.index().saturating_add(1);
            if slots <= DENSE_REWRITE_MAX_NODES {
                Scopes::Small {
                    slots,
                    subject: std::mem::take(&mut scratch.scope_dense),
                    overflow: std::mem::take(&mut scratch.scope_overflow),
                }
            } else {
                Scopes::Sparse {
                    subject: std::mem::take(&mut scratch.scope_subject),
                    overflow: std::mem::take(&mut scratch.scope_overflow),
                }
            }
        });
        let pure_copy = plan.replacement.is_none()
            && matches!(plan.operation, Operation::Raise)
            && matches!(plan.root_mode, Mode::Rewrite { .. });
        let slots = subject_root.index().saturating_add(1);
        let memo = if pure_copy {
            if slots <= DENSE_COPY_MAX_NODES {
                Visited::Copy {
                    slots,
                    table: std::mem::take(&mut scratch.visit_u32_a),
                }
            } else {
                Visited::CopySparse(std::mem::take(&mut scratch.visit_sparse_a))
            }
        } else if slots <= DENSE_REWRITE_MAX_NODES {
            Visited::KeyedSmall {
                slots,
                subject_scope0: std::mem::take(&mut scratch.visit_u32_a),
                subject_copy: std::mem::take(&mut scratch.visit_u32_b),
                overflow: std::mem::take(&mut scratch.visit_overflow),
            }
        } else {
            Visited::Keyed {
                subject_scope0: std::mem::take(&mut scratch.visit_sparse_a),
                subject_copy: std::mem::take(&mut scratch.visit_sparse_b),
                overflow: std::mem::take(&mut scratch.visit_overflow),
            }
        };
        let mut tasks = std::mem::take(&mut scratch.tasks);
        if tasks.capacity() < 64 {
            tasks.reserve(64 - tasks.len());
        }
        let level_stack = std::mem::take(&mut scratch.level_stack);
        let opened_names = std::mem::take(&mut scratch.opened_names);
        let initial_nodes = subject_root.index().saturating_add(1).min(256);
        Transformer {
            arenas,
            subject_root,
            replacement,
            replacement_slots,
            operation: plan.operation,
            control: Control::new(budget, cancelled),
            nodes: Vec::with_capacity(initial_nodes),
            levels: Vec::new(),
            level_maps: if plan.compact_levels {
                Vec::new()
            } else {
                (0..arena_count).map(|_| None).collect()
            },
            compact_level_maps: SmallCompactLevelMaps::new(if plan.compact_levels {
                arena_count
            } else {
                0
            }),
            level_stack,
            compact_levels: plan.compact_levels,
            values: SmallExprIds::new(),
            tasks,
            memo,
            scopes,
            closed_origins: track_closed_origins.then(Vec::new),
            opened_names,
            parked_scratch: scratch,
        }
    }

    #[inline]
    fn canonical_mode(&self, input: ArenaSlot, id: ExprId, mode: Mode) -> Mode {
        match mode {
            Mode::Copy | Mode::Raise { amount: 0, .. } => return Mode::Copy,
            Mode::Rewrite { .. }
                if matches!(
                    self.operation,
                    Operation::Raise
                        | Operation::CloseMany {
                            binder_count: 0,
                            ..
                        }
                        | Operation::OpenMany { names: [] }
                        | Operation::SubstituteMany {
                            replacements: [],
                            forbid_loose: false,
                            ..
                        }
                ) =>
            {
                return Mode::Copy;
            }
            _ => {}
        }
        let Some(scope) = self.scopes.as_ref().and_then(|memo| memo.get(input, id)) else {
            return mode;
        };
        let unchanged = match mode {
            Mode::Copy => true,
            Mode::Raise { cutoff, .. } => scope.external <= cutoff,
            Mode::Rewrite { scope: depth } => match self.operation {
                Operation::Raise => true,
                Operation::Bound { target } => {
                    scope.external <= depth.saturating_add(u64::from(target))
                }
                Operation::Free { .. } => !scope.free,
                Operation::Close { .. } | Operation::CloseMany { .. } => {
                    !scope.free && scope.external <= depth
                }
                Operation::OpenMany { .. } | Operation::SubstituteMany { .. } => {
                    scope.external <= depth
                }
            },
        };
        if unchanged { Mode::Copy } else { mode }
    }

    fn remember_scope(&mut self, input: ArenaSlot, id: ExprId) -> Result<(), Halt> {
        let Some(scopes) = self.scopes.as_ref() else {
            return Ok(());
        };
        if scopes.get(input, id).is_some() {
            return Ok(());
        }
        let child = |id: ExprId| {
            scopes
                .get(input, id)
                .ok_or(Halt::Fault(TermFault::MissingExpression {
                    input: input.to_term_input(),
                    index: id.index(),
                }))
        };
        let facts = match self.expression(input, id)? {
            ExprNode::Bound { index } => RewriteScope {
                external: u64::from(*index) + 1,
                free: false,
            },
            ExprNode::Free { .. } => RewriteScope {
                external: 0,
                free: true,
            },
            ExprNode::Apply { function, argument } => child(*function)?.union(child(*argument)?),
            ExprNode::Lambda {
                binder_type, body, ..
            }
            | ExprNode::Forall {
                binder_type, body, ..
            } => child(*binder_type)?.union(child(*body)?.beneath_binder()),
            ExprNode::Let {
                type_, value, body, ..
            } => child(*type_)?
                .union(child(*value)?)
                .union(child(*body)?.beneath_binder()),
            ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
                child(*expression)?
            }
            ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Constant { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_) => RewriteScope::default(),
        };
        if let Some(scopes) = self.scopes.as_mut() {
            scopes.insert(input, id, facts);
        }
        Ok(())
    }

    #[inline]
    fn input(&self, input: ArenaSlot) -> Result<&'a WireExpr, Halt> {
        self.arenas
            .get(input.index())
            .ok_or(Halt::Fault(TermFault::MissingExpression {
                input: input.to_term_input(),
                index: 0,
            }))
    }

    fn replacement_target(&self) -> Result<(ArenaSlot, ExprId), Halt> {
        self.replacement
            .ok_or(Halt::Fault(TermFault::MissingExpression {
                input: TermInput::Replacement,
                index: 0,
            }))
    }

    #[inline]
    fn map_index(input: ArenaSlot) -> usize {
        input.index()
    }

    fn expression(&self, input: ArenaSlot, id: ExprId) -> Result<&'a ExprNode, Halt> {
        self.input(input)?
            .node(id)
            .ok_or(Halt::Fault(TermFault::MissingExpression {
                input: input.to_term_input(),
                index: id.index(),
            }))
    }

    fn validate_child(input: ArenaSlot, parent: ExprId, child: ExprId) -> Result<(), Halt> {
        if child.index() >= parent.index() {
            return Err(Halt::Fault(TermFault::NonBackwardExpressionReference {
                input: input.to_term_input(),
                parent: parent.index(),
                child: child.index(),
            }));
        }
        Ok(())
    }

    fn validate_expression(input: ArenaSlot, id: ExprId, node: &ExprNode) -> Result<(), Halt> {
        match node {
            ExprNode::Apply { function, argument } => {
                Self::validate_child(input, id, *function)?;
                Self::validate_child(input, id, *argument)
            }
            ExprNode::Lambda {
                binder_type, body, ..
            }
            | ExprNode::Forall {
                binder_type, body, ..
            } => {
                Self::validate_child(input, id, *binder_type)?;
                Self::validate_child(input, id, *body)
            }
            ExprNode::Let {
                type_, value, body, ..
            } => {
                Self::validate_child(input, id, *type_)?;
                Self::validate_child(input, id, *value)?;
                Self::validate_child(input, id, *body)
            }
            ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
                Self::validate_child(input, id, *expression)
            }
            ExprNode::Bound { .. }
            | ExprNode::Free { .. }
            | ExprNode::Meta { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Constant { .. }
            | ExprNode::NatLiteral { .. }
            | ExprNode::StringLiteral(_) => Ok(()),
        }
    }

    fn push_reserved(&mut self, node: ExprNode, at: usize) -> Result<ExprId, Halt> {
        let observed = usize_units(self.nodes.len()).saturating_add(1);
        self.control.admit_arena_node(observed, at)?;
        let id = ExprId::from_index(self.nodes.len())
            .ok_or_else(|| self.control.arena_nodes(observed, at))?;
        self.nodes.push(node);
        Ok(id)
    }

    fn emit(&mut self, node: ExprNode, at: usize) -> Result<ExprId, Halt> {
        self.control.output(expression_owned_units(&node), at)?;
        self.retain_reserved(node, at)
    }

    fn retain_reserved(&mut self, node: ExprNode, at: usize) -> Result<ExprId, Halt> {
        let id = self.push_reserved(node, at)?;
        self.values.push(id);
        Ok(id)
    }

    fn mapped_level(&mut self, input: ArenaSlot, id: LevelId) -> Result<LevelId, Halt> {
        if self.compact_levels {
            return self.ensure_compact_level(input, id);
        }
        self.ensure_levels(input)?;
        self.level_maps[Self::map_index(input)]
            .as_ref()
            .and_then(|mapping| mapping.get(id.index()))
            .copied()
            .ok_or(Halt::Fault(TermFault::MissingLevel {
                input: input.to_term_input(),
                index: id.index(),
            }))
    }

    fn ensure_levels(&mut self, input: ArenaSlot) -> Result<(), Halt> {
        let map_index = Self::map_index(input);
        if self.level_maps[map_index].is_some() {
            return Ok(());
        }
        let source_len = self.input(input)?.levels().len();
        let mut mapping = Vec::with_capacity(source_len);
        self.levels.reserve(source_len);
        for index in 0..source_len {
            self.control.step(index)?;
            let node = self
                .input(input)?
                .levels()
                .get(index)
                .ok_or(Halt::Fault(TermFault::MissingLevel {
                    input: input.to_term_input(),
                    index,
                }))?
                .clone();
            self.control.output(level_owned_units(&node), index)?;
            let mapped = match node {
                LevelNode::Zero => LevelNode::Zero,
                LevelNode::Succ(child) => {
                    LevelNode::Succ(Self::mapped_prior_level(&mapping, input, index, child)?)
                }
                LevelNode::Max(left, right) => LevelNode::Max(
                    Self::mapped_prior_level(&mapping, input, index, left)?,
                    Self::mapped_prior_level(&mapping, input, index, right)?,
                ),
                LevelNode::IMax(left, right) => LevelNode::IMax(
                    Self::mapped_prior_level(&mapping, input, index, left)?,
                    Self::mapped_prior_level(&mapping, input, index, right)?,
                ),
                LevelNode::Parameter(name) => LevelNode::Parameter(name),
                LevelNode::Meta(name) => LevelNode::Meta(name),
            };
            let observed = usize_units(self.levels.len()).saturating_add(1);
            self.control.admit_arena_node(observed, index)?;
            let id = LevelId::from_index(self.levels.len())
                .ok_or_else(|| self.control.arena_nodes(observed, index))?;
            self.levels.push(mapped);
            mapping.push(id);
        }
        self.level_maps[map_index] = Some(mapping);
        Ok(())
    }

    fn ensure_compact_level(&mut self, input: ArenaSlot, root: LevelId) -> Result<LevelId, Halt> {
        let map_index = Self::map_index(input);
        if let Some(mapped) = self.compact_level_maps.get(map_index).get(root.index()) {
            return Ok(mapped);
        }
        let source_arena = self.input(input)?;
        let Some(root_node) = source_arena.level(root) else {
            return Err(Halt::Fault(TermFault::MissingLevel {
                input: input.to_term_input(),
                index: root.index(),
            }));
        };
        // Fast zero-allocation path for leaf levels (`Zero`, `Parameter`, `Meta`).
        if matches!(
            root_node,
            LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_)
        ) {
            self.control.step(root.index())?;
            self.control
                .output(level_owned_units(root_node), root.index())?;
            let observed = usize_units(self.levels.len()).saturating_add(1);
            self.control.admit_arena_node(observed, root.index())?;
            let mapped = LevelId::from_index(self.levels.len())
                .ok_or_else(|| self.control.arena_nodes(observed, root.index()))?;
            self.levels.push(root_node.clone());
            self.compact_level_maps
                .get_mut(map_index)
                .insert(root.index(), mapped);
            return Ok(mapped);
        }

        self.level_stack.clear();
        self.level_stack.push((root, false));
        while let Some((id, expanded)) = self.level_stack.pop() {
            if self.compact_level_maps.get(map_index).contains(id.index()) {
                continue;
            }
            let node_ref = source_arena
                .level(id)
                .ok_or(Halt::Fault(TermFault::MissingLevel {
                    input: input.to_term_input(),
                    index: id.index(),
                }))?;
            if !expanded {
                let children: [Option<LevelId>; 2] = match node_ref {
                    LevelNode::Succ(child) => [Some(*child), None],
                    LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                        [Some(*left), Some(*right)]
                    }
                    LevelNode::Zero | LevelNode::Parameter(_) | LevelNode::Meta(_) => [None, None],
                };
                for child in children.into_iter().flatten() {
                    if child.index() >= id.index() {
                        return Err(Halt::Fault(TermFault::NonBackwardLevelReference {
                            input: input.to_term_input(),
                            parent: id.index(),
                            child: child.index(),
                        }));
                    }
                    if source_arena.level(child).is_none() {
                        return Err(Halt::Fault(TermFault::MissingLevel {
                            input: input.to_term_input(),
                            index: child.index(),
                        }));
                    }
                }
                self.level_stack.push((id, true));
                let level_map = self.compact_level_maps.get(map_index);
                for child in children.into_iter().rev().flatten() {
                    if !level_map.contains(child.index()) {
                        self.level_stack.push((child, false));
                    }
                }
                continue;
            }

            self.control.step(id.index())?;
            self.control
                .output(level_owned_units(node_ref), id.index())?;
            let level_map = self.compact_level_maps.get(map_index);
            let mapped_node = match node_ref {
                LevelNode::Zero => LevelNode::Zero,
                LevelNode::Succ(child) => LevelNode::Succ(Self::mapped_compact_level(
                    level_map,
                    input,
                    id.index(),
                    *child,
                )?),
                LevelNode::Max(left, right) => LevelNode::Max(
                    Self::mapped_compact_level(level_map, input, id.index(), *left)?,
                    Self::mapped_compact_level(level_map, input, id.index(), *right)?,
                ),
                LevelNode::IMax(left, right) => LevelNode::IMax(
                    Self::mapped_compact_level(level_map, input, id.index(), *left)?,
                    Self::mapped_compact_level(level_map, input, id.index(), *right)?,
                ),
                LevelNode::Parameter(name) => LevelNode::Parameter(name.clone()),
                LevelNode::Meta(name) => LevelNode::Meta(name.clone()),
            };
            let observed = usize_units(self.levels.len()).saturating_add(1);
            self.control.admit_arena_node(observed, id.index())?;
            let mapped = LevelId::from_index(self.levels.len())
                .ok_or_else(|| self.control.arena_nodes(observed, id.index()))?;
            self.levels.push(mapped_node);
            self.compact_level_maps
                .get_mut(map_index)
                .insert(id.index(), mapped);
        }

        self.compact_level_maps
            .get(map_index)
            .get(root.index())
            .ok_or(Halt::Fault(TermFault::MissingLevel {
                input: input.to_term_input(),
                index: root.index(),
            }))
    }

    fn mapped_prior_level(
        mapping: &[LevelId],
        input: ArenaSlot,
        parent: usize,
        child: LevelId,
    ) -> Result<LevelId, Halt> {
        if child.index() >= parent {
            return Err(Halt::Fault(TermFault::NonBackwardLevelReference {
                input: input.to_term_input(),
                parent,
                child: child.index(),
            }));
        }
        mapping
            .get(child.index())
            .copied()
            .ok_or(Halt::Fault(TermFault::MissingLevel {
                input: input.to_term_input(),
                index: child.index(),
            }))
    }

    fn mapped_compact_level(
        mapping: &CompactLevelMap,
        input: ArenaSlot,
        parent: usize,
        child: LevelId,
    ) -> Result<LevelId, Halt> {
        if child.index() >= parent {
            return Err(Halt::Fault(TermFault::NonBackwardLevelReference {
                input: input.to_term_input(),
                parent,
                child: child.index(),
            }));
        }
        mapping
            .get(child.index())
            .ok_or(Halt::Fault(TermFault::MissingLevel {
                input: input.to_term_input(),
                index: child.index(),
            }))
    }

    fn raised(
        index: u32,
        amount: u64,
        cutoff: u64,
        at: usize,
        control: &Control<'_>,
    ) -> Result<u32, Halt> {
        if u64::from(index) < cutoff {
            return Ok(index);
        }
        let observed = u64::from(index).saturating_add(amount);
        if observed > u64::from(MAX_BVAR_INDEX) {
            return Err(control.bound_index(observed, at));
        }
        Ok(observed as u32)
    }

    fn visit_bound(
        &mut self,
        key: VisitKey,
        index: u32,
        mode: Mode,
        at: usize,
    ) -> Result<Option<ExprId>, Halt> {
        match mode {
            Mode::Copy => self.emit(ExprNode::Bound { index }, at).map(Some),
            Mode::Raise { amount, cutoff } => {
                let index = Self::raised(index, amount, cutoff, at, &self.control)?;
                self.emit(ExprNode::Bound { index }, at).map(Some)
            }
            Mode::Rewrite { scope } => match self.operation {
                Operation::Raise => self.emit(ExprNode::Bound { index }, at).map(Some),
                Operation::Bound { target } => {
                    let sought = u64::from(target).saturating_add(scope);
                    match u64::from(index).cmp(&sought) {
                        std::cmp::Ordering::Equal => {
                            let (slot, root) = self.replacement_target()?;
                            self.tasks.push(Task::Record(key));
                            self.tasks.push(Task::Visit {
                                input: slot,
                                id: root,
                                mode: Mode::Raise {
                                    amount: scope,
                                    cutoff: 0,
                                },
                            });
                            Ok(None)
                        }
                        std::cmp::Ordering::Greater => self
                            .emit(ExprNode::Bound { index: index - 1 }, at)
                            .map(Some),
                        std::cmp::Ordering::Less => {
                            self.emit(ExprNode::Bound { index }, at).map(Some)
                        }
                    }
                }
                Operation::Close { .. } => {
                    let index = Self::raised(index, 1, scope, at, &self.control)?;
                    self.emit(ExprNode::Bound { index }, at).map(Some)
                }
                Operation::CloseMany { binder_count, .. } => {
                    let index =
                        Self::raised(index, u64::from(binder_count), scope, at, &self.control)?;
                    self.emit(ExprNode::Bound { index }, at).map(Some)
                }
                Operation::OpenMany { names } => {
                    let Some(external) = u64::from(index).checked_sub(scope) else {
                        return self.emit(ExprNode::Bound { index }, at).map(Some);
                    };
                    let count = usize_units(names.len());
                    if external < count {
                        // Names are outer-to-inner; bound zero denotes the
                        // last name. Free locals need no lifting beneath the
                        // subject's own binders.
                        let ordinal = names.len() - 1 - external as usize;
                        if let Some(Some(done)) = self.opened_names.get(ordinal).copied() {
                            self.values.push(done);
                            return Ok(Some(done));
                        }
                        let name = names[ordinal];
                        self.control
                            .output(1u64.saturating_add(name_owned_units(name)), at)?;
                        let done = self.push_reserved(ExprNode::Free { name: name.clone() }, at)?;
                        if self.opened_names.len() <= ordinal {
                            self.opened_names.resize(ordinal + 1, None);
                        }
                        self.opened_names[ordinal] = Some(done);
                        self.values.push(done);
                        Ok(Some(done))
                    } else {
                        // Every consumed position counts, even when no node
                        // referenced its local. The surviving index is still
                        // in range because count <= external <= index.
                        self.emit(
                            ExprNode::Bound {
                                index: (u64::from(index) - count) as u32,
                            },
                            at,
                        )
                        .map(Some)
                    }
                }
                Operation::SubstituteMany {
                    replacements,
                    closed_replacements,
                    forbid_loose,
                } => {
                    let Some(external) = u64::from(index).checked_sub(scope) else {
                        return self.emit(ExprNode::Bound { index }, at).map(Some);
                    };
                    let count = usize_units(replacements.len());
                    if external < count {
                        let ordinal = replacements.len() - 1 - external as usize;
                        let (slot, root) = self.replacement_slots[ordinal];
                        let mode = if closed_replacements {
                            Mode::Copy
                        } else {
                            Mode::Raise {
                                amount: scope,
                                cutoff: 0,
                            }
                        };
                        self.tasks.push(Task::Record(key));
                        self.tasks.push(Task::Visit {
                            input: slot,
                            id: root,
                            mode,
                        });
                        Ok(None)
                    } else if forbid_loose {
                        let external_bound_span =
                            u32::try_from(external.saturating_add(1)).unwrap_or(u32::MAX);
                        Err(Halt::LooseBoundVariables {
                            external_bound_span,
                        })
                    } else {
                        self.emit(
                            ExprNode::Bound {
                                index: (u64::from(index) - count) as u32,
                            },
                            at,
                        )
                        .map(Some)
                    }
                }
                Operation::Free { .. } => self.emit(ExprNode::Bound { index }, at).map(Some),
            },
        }
    }

    fn child_modes(mode: Mode) -> (Mode, Mode) {
        match mode {
            Mode::Copy => (Mode::Copy, Mode::Copy),
            Mode::Rewrite { scope } => (
                mode,
                Mode::Rewrite {
                    scope: scope.saturating_add(1),
                },
            ),
            Mode::Raise { amount, cutoff } => (
                mode,
                Mode::Raise {
                    amount,
                    cutoff: cutoff.saturating_add(1),
                },
            ),
        }
    }

    fn visit(&mut self, key: VisitKey) -> Result<Option<ExprId>, Halt> {
        let (input, id, mode) = key;
        self.control.step(id.index())?;
        let node = self.expression(input, id)?;
        Self::validate_expression(input, id, node)?;
        match node {
            ExprNode::Bound { index } => {
                return self.visit_bound(key, *index, mode, id.index());
            }
            ExprNode::Free { name } => {
                let action = match mode {
                    Mode::Copy => FreeAction::Retain,
                    Mode::Raise { .. } => FreeAction::Retain,
                    Mode::Rewrite { scope } => match self.operation {
                        Operation::Close { name: target } if name == target => {
                            FreeAction::Close { index: scope }
                        }
                        Operation::CloseMany {
                            ordinals,
                            binder_count,
                        } => match ordinals.get(name) {
                            Some(ordinal) if *ordinal < binder_count => {
                                let index =
                                    u64::from(binder_count - 1 - *ordinal).saturating_add(scope);
                                FreeAction::Close { index }
                            }
                            Some(_) | None => FreeAction::Retain,
                        },
                        Operation::Free { name: target } if name == target => {
                            FreeAction::Replace { scope }
                        }
                        Operation::Raise
                        | Operation::Bound { .. }
                        | Operation::Close { .. }
                        | Operation::OpenMany { .. }
                        | Operation::SubstituteMany { .. }
                        | Operation::Free { .. } => FreeAction::Retain,
                    },
                };
                return match action {
                    FreeAction::Retain => {
                        let output_units = expression_owned_units(node);
                        self.control.output(output_units, id.index())?;
                        self.retain_reserved(ExprNode::Free { name: name.clone() }, id.index())
                            .map(Some)
                    }
                    FreeAction::Close { index } => {
                        if index > u64::from(MAX_BVAR_INDEX) {
                            return Err(self.control.bound_index(index, id.index()));
                        }
                        self.emit(
                            ExprNode::Bound {
                                index: index as u32,
                            },
                            id.index(),
                        )
                        .map(Some)
                    }
                    FreeAction::Replace { scope } => {
                        let (slot, root) = self.replacement_target()?;
                        self.tasks.push(Task::Record(key));
                        self.tasks.push(Task::Visit {
                            input: slot,
                            id: root,
                            mode: Mode::Raise {
                                amount: scope,
                                cutoff: 0,
                            },
                        });
                        Ok(None)
                    }
                };
            }
            _ => {}
        }

        let output_units = expression_owned_units(node);
        self.control.output(output_units, id.index())?;
        match node {
            ExprNode::Bound { .. } | ExprNode::Free { .. } => {
                unreachable!("handled above")
            }
            ExprNode::Apply { function, argument } => {
                let (function, argument) = (*function, *argument);
                self.tasks.push(Task::BuildApply(key));
                self.tasks.push(Task::Visit {
                    input,
                    id: argument,
                    mode,
                });
                self.tasks.push(Task::Visit {
                    input,
                    id: function,
                    mode,
                });
                Ok(None)
            }
            ExprNode::Sort { level } => {
                let level = self.mapped_level(input, *level)?;
                self.retain_reserved(ExprNode::Sort { level }, id.index())
                    .map(Some)
            }
            ExprNode::Constant { name, levels } => {
                let name = name.clone();
                let mut mapped = SmallLevels::with_capacity(levels.len());
                for &level in levels {
                    mapped.push(self.mapped_level(input, level)?);
                }
                self.retain_reserved(
                    ExprNode::Constant {
                        name,
                        levels: mapped,
                    },
                    id.index(),
                )
                .map(Some)
            }
            ExprNode::Meta { name } => {
                let name = name.clone();
                self.retain_reserved(ExprNode::Meta { name }, id.index())
                    .map(Some)
            }
            ExprNode::Lambda {
                binder_type, body, ..
            }
            | ExprNode::Forall {
                binder_type, body, ..
            } => {
                let (binder_type, body) = (*binder_type, *body);
                let (ordinary, body_mode) = Self::child_modes(mode);
                self.tasks.push(Task::BuildNode(key));
                self.tasks.push(Task::Visit {
                    input,
                    id: body,
                    mode: body_mode,
                });
                self.tasks.push(Task::Visit {
                    input,
                    id: binder_type,
                    mode: ordinary,
                });
                Ok(None)
            }
            ExprNode::Let {
                type_, value, body, ..
            } => {
                let (type_, value, body) = (*type_, *value, *body);
                let (ordinary, body_mode) = Self::child_modes(mode);
                self.tasks.push(Task::BuildNode(key));
                self.tasks.push(Task::Visit {
                    input,
                    id: body,
                    mode: body_mode,
                });
                self.tasks.push(Task::Visit {
                    input,
                    id: value,
                    mode: ordinary,
                });
                self.tasks.push(Task::Visit {
                    input,
                    id: type_,
                    mode: ordinary,
                });
                Ok(None)
            }
            ExprNode::NatLiteral { limbs_le } => {
                let limbs_le = limbs_le.clone();
                self.retain_reserved(ExprNode::NatLiteral { limbs_le }, id.index())
                    .map(Some)
            }
            ExprNode::StringLiteral(text) => {
                let text = text.clone();
                self.retain_reserved(ExprNode::StringLiteral(text), id.index())
                    .map(Some)
            }
            ExprNode::Metadata { expression, .. } | ExprNode::Projection { expression, .. } => {
                let expression = *expression;
                self.tasks.push(Task::BuildNode(key));
                self.tasks.push(Task::Visit {
                    input,
                    id: expression,
                    mode,
                });
                Ok(None)
            }
        }
    }

    fn pop_value(&mut self) -> Result<ExprId, Halt> {
        self.values
            .pop()
            .ok_or(Halt::Fault(TermFault::ValueStack { entries: 0 }))
    }

    #[inline]
    fn record(&mut self, key: VisitKey, done: ExprId) -> Result<(), Halt> {
        self.memo.insert(key, done);
        if key.2 != Mode::Copy {
            self.remember_scope(key.0, key.1)?;
            if self.canonical_mode(key.0, key.1, key.2) == Mode::Copy {
                self.memo.insert((key.0, key.1, Mode::Copy), done);
            }
        } else if self.closed_origins.is_some() && key.0 == ArenaSlot::SUBJECT {
            self.remember_scope(key.0, key.1)?;
        }
        if key.0 == ArenaSlot::SUBJECT
            && self.closed_origins.is_some()
            && self.subject_is_closed(key.1)
            && let Some(origins) = self.closed_origins.as_mut()
        {
            if origins.len() <= done.index() {
                origins.resize(done.index() + 1, None);
            }
            if origins[done.index()].is_none() {
                origins[done.index()] = Some(key.1);
            }
        }
        Ok(())
    }

    #[inline]
    fn subject_is_closed(&self, id: ExprId) -> bool {
        self.scopes
            .as_ref()
            .and_then(|memo| memo.get(ArenaSlot::SUBJECT, id))
            .is_some_and(|scope| scope.external == 0)
    }

    fn build_node(&mut self, input: ArenaSlot, id: ExprId) -> Result<ExprId, Halt> {
        let node = match self.expression(input, id)? {
            ExprNode::Lambda {
                binder_name, style, ..
            } => {
                let (binder_name, style) = (binder_name.clone(), *style);
                let body = self.pop_value()?;
                let binder_type = self.pop_value()?;
                ExprNode::Lambda {
                    binder_name,
                    binder_type,
                    body,
                    style,
                }
            }
            ExprNode::Forall {
                binder_name, style, ..
            } => {
                let (binder_name, style) = (binder_name.clone(), *style);
                let body = self.pop_value()?;
                let binder_type = self.pop_value()?;
                ExprNode::Forall {
                    binder_name,
                    binder_type,
                    body,
                    style,
                }
            }
            ExprNode::Let {
                declaration_name,
                non_dependent,
                ..
            } => {
                let (declaration_name, non_dependent) = (declaration_name.clone(), *non_dependent);
                let body = self.pop_value()?;
                let value = self.pop_value()?;
                let type_ = self.pop_value()?;
                ExprNode::Let {
                    declaration_name,
                    type_,
                    value,
                    body,
                    non_dependent,
                }
            }
            ExprNode::Metadata { entries, .. } => {
                let entries = entries.clone();
                let expression = self.pop_value()?;
                ExprNode::Metadata {
                    entries,
                    expression,
                }
            }
            ExprNode::Projection {
                structure_name,
                index,
                ..
            } => {
                let (structure_name, index) = (structure_name.clone(), *index);
                let expression = self.pop_value()?;
                ExprNode::Projection {
                    structure_name,
                    index,
                    expression,
                }
            }
            _ => {
                return Err(Halt::Fault(TermFault::MissingExpression {
                    input: input.to_term_input(),
                    index: id.index(),
                }));
            }
        };
        let done = self.push_reserved(node, self.nodes.len())?;
        self.values.push(done);
        Ok(done)
    }

    fn run(mut self, root_mode: Mode) -> Result<(WireExpr, Option<ClosedOrigins>), Halt> {
        self.tasks.push(Task::Visit {
            input: ArenaSlot::SUBJECT,
            id: self.subject_root,
            mode: root_mode,
        });
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit { input, id, mode } => {
                    let mode = if mode == Mode::Copy {
                        Mode::Copy
                    } else {
                        self.canonical_mode(input, id, mode)
                    };
                    let key = (input, id, mode);
                    if let Some(done) = self.memo.get(&key) {
                        self.values.push(done);
                        continue;
                    }
                    if let Some(done) = self.visit(key)? {
                        self.record(key, done)?;
                    }
                }
                Task::BuildApply(key) => {
                    let argument = self.pop_value()?;
                    let function = self.pop_value()?;
                    let done = self
                        .push_reserved(ExprNode::Apply { function, argument }, self.nodes.len())?;
                    self.values.push(done);
                    self.record(key, done)?;
                }
                Task::BuildNode(key) => {
                    let done = self.build_node(key.0, key.1)?;
                    self.record(key, done)?;
                }
                Task::Record(key) => {
                    let done = *self
                        .values
                        .last()
                        .ok_or(Halt::Fault(TermFault::ValueStack { entries: 0 }))?;
                    self.record(key, done)?;
                }
            }
        }
        if self.values.len() != 1 {
            return Err(Halt::Fault(TermFault::ValueStack {
                entries: self.values.len(),
            }));
        }
        let root = self.values.pop().expect("length checked");
        if let Some(origins) = self.closed_origins.as_mut()
            && origins.len() < self.nodes.len()
        {
            origins.resize(self.nodes.len(), None);
        }
        let output_units = self.control.output_units;
        let nodes = std::mem::take(&mut self.nodes);
        let levels = std::mem::take(&mut self.levels);
        let closed_origins = self.closed_origins.take();
        Ok((
            if self.compact_levels {
                WireExpr::from_compact_parts_with_units(nodes, levels, root, output_units)
            } else {
                WireExpr::from_parts_with_units(nodes, levels, root, output_units)
            },
            closed_origins,
        ))
    }
}

/// Source level index to output level, filled as referenced levels are copied.
/// Uses 4-byte `u32` slots (`u32::MAX` = unmapped) instead of 8-byte `Option<LevelId>`.
#[derive(Default)]
struct CompactLevelMap(Vec<u32>);

impl CompactLevelMap {
    const EMPTY: u32 = u32::MAX;

    #[inline]
    fn get(&self, index: usize) -> Option<LevelId> {
        let raw = *self.0.get(index)?;
        if raw == Self::EMPTY {
            None
        } else {
            LevelId::from_index(raw as usize)
        }
    }

    #[inline]
    fn contains(&self, index: usize) -> bool {
        self.0.get(index).is_some_and(|&raw| raw != Self::EMPTY)
    }

    fn insert(&mut self, index: usize, level: LevelId) {
        if self.0.len() <= index {
            self.0.resize(index + 1, Self::EMPTY);
        }
        if let (Some(slot), Ok(raw)) = (self.0.get_mut(index), u32::try_from(level.index()))
            && raw != Self::EMPTY
        {
            *slot = raw;
        }
    }
}

fn transform_with(
    subject: &WireExpr,
    replacement: Option<&WireExpr>,
    operation: Operation<'_>,
    root_mode: Mode,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_subterms_with(
        subject,
        subject.root(),
        TransformPlan {
            replacement: replacement.map(|term| (term, term.root())),
            operation,
            root_mode,
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

fn transform_subterms_with(
    subject: &WireExpr,
    subject_root: ExprId,
    plan: TransformPlan<'_>,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    let root_mode = plan.root_mode;
    let transformer = Transformer::new(subject, subject_root, plan, budget, cancelled, false);
    outcome(transformer.run(root_mode).map(|(term, _)| term))
}

fn transform_subterms_with_closed_origins(
    subject: &WireExpr,
    subject_root: ExprId,
    plan: TransformPlan<'_>,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<(WireExpr, ClosedOrigins)> {
    let root_mode = plan.root_mode;
    let transformer = Transformer::new(subject, subject_root, plan, budget, cancelled, true);
    outcome(
        transformer
            .run(root_mode)
            .map(|(term, origins)| (term, origins.unwrap_or_default())),
    )
}

/// Instantiate an outer-to-inner telescope simultaneously, in one traversal.
///
/// Bound zero selects the last argument. Bound variables belonging to retained
/// binders remain local, inserted arguments are lifted beneath those binders,
/// and surviving external indices decrease by the telescope length. Arguments
/// are expressions in the caller's context, not in the consumed telescope:
/// they are never substituted into one another. For bound-closed arguments
/// this is exactly repeated substitution at zero, in reverse argument order.
pub(crate) fn instantiate_bound_telescope_with(
    term: &WireExpr,
    arguments: &[(&WireExpr, ExprId)],
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    if usize_units(arguments.len()) > u64::from(MAX_BVAR_INDEX) {
        return TermOutcome::Inconclusive(TermStop::Resource {
            limit: TermLimit::BoundIndex,
            allowed: u64::from(MAX_BVAR_INDEX),
            observed: usize_units(arguments.len()),
            at: 0,
            completed_steps: 0,
        });
    }
    transform_with(
        term,
        None,
        Operation::SubstituteMany {
            replacements: arguments,
            closed_replacements: false,
            forbid_loose: false,
        },
        Mode::Rewrite { scope: 0 },
        budget,
        cancelled,
    )
}

pub(crate) fn substitute_bound_telescope_subterms_with(
    subject: &WireExpr,
    subject_root: ExprId,
    replacements: &[(&WireExpr, ExprId)],
    closed_replacements: bool,
    forbid_loose: bool,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<TermOutcome<WireExpr>, u32> {
    let plan = TransformPlan {
        replacement: None,
        operation: Operation::SubstituteMany {
            replacements,
            closed_replacements,
            forbid_loose,
        },
        root_mode: Mode::Rewrite { scope: 0 },
        compact_levels: true,
    };
    let transformer = Transformer::new(subject, subject_root, plan, budget, cancelled, false);
    outcome_or_loose(
        transformer
            .run(Mode::Rewrite { scope: 0 })
            .map(|(term, _)| term),
    )
}

pub(crate) fn open_bound_telescope_subterm_with_closed_origins(
    term: &WireExpr,
    root: ExprId,
    names: &[&WireName],
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<(WireExpr, ClosedOrigins)> {
    transform_subterms_with_closed_origins(
        term,
        root,
        TransformPlan {
            replacement: None,
            operation: Operation::OpenMany { names },
            root_mode: Mode::Rewrite { scope: 0 },
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

pub(crate) fn copy_subterm_with(
    term: &WireExpr,
    root: ExprId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_subterms_with(
        term,
        root,
        TransformPlan {
            replacement: None,
            operation: Operation::Raise,
            root_mode: Mode::Rewrite { scope: 0 },
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

pub(crate) fn copy_compact_subterm_with(
    term: &WireExpr,
    root: ExprId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_subterms_with(
        term,
        root,
        TransformPlan {
            replacement: None,
            operation: Operation::Raise,
            root_mode: Mode::Rewrite { scope: 0 },
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

pub(crate) fn copy_compact_subterm_with_closed_origins(
    term: &WireExpr,
    root: ExprId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<(WireExpr, ClosedOrigins)> {
    transform_subterms_with_closed_origins(
        term,
        root,
        TransformPlan {
            replacement: None,
            operation: Operation::Raise,
            root_mode: Mode::Rewrite { scope: 0 },
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

pub(crate) fn substitute_bound_subterms_with(
    term: &WireExpr,
    root: ExprId,
    index: u32,
    replacement: &WireExpr,
    replacement_root: ExprId,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_subterms_with(
        term,
        root,
        TransformPlan {
            replacement: Some((replacement, replacement_root)),
            operation: Operation::Bound { target: index },
            root_mode: Mode::Rewrite { scope: 0 },
            compact_levels: true,
        },
        budget,
        cancelled,
    )
}

/// Raise every external bound index at or above `cutoff` by `amount`.
pub fn raise_external_bounds(
    term: &WireExpr,
    amount: u32,
    cutoff: u32,
    budget: TermBudget,
) -> TermOutcome<WireExpr> {
    raise_external_bounds_with(term, amount, cutoff, budget, || false)
}

pub fn raise_external_bounds_with(
    term: &WireExpr,
    amount: u32,
    cutoff: u32,
    budget: TermBudget,
    mut cancelled: impl FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        None,
        Operation::Raise,
        Mode::Raise {
            amount: u64::from(amount),
            cutoff: u64::from(cutoff),
        },
        budget,
        &mut cancelled,
    )
}

/// Consume one bound variable and replace it capture-safely.
///
/// Indices looser than the consumed binder move down by one. If the replacement
/// itself has external bound variables, they are raised beneath nested binders.
pub fn substitute_bound(
    term: &WireExpr,
    index: u32,
    replacement: &WireExpr,
    budget: TermBudget,
) -> TermOutcome<WireExpr> {
    substitute_bound_with(term, index, replacement, budget, || false)
}

pub fn substitute_bound_with(
    term: &WireExpr,
    index: u32,
    replacement: &WireExpr,
    budget: TermBudget,
    mut cancelled: impl FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        Some(replacement),
        Operation::Bound { target: index },
        Mode::Rewrite { scope: 0 },
        budget,
        &mut cancelled,
    )
}

/// Open an outer-to-inner telescope as free query-local names in one walk.
///
/// The last name replaces bound zero, the preceding name replaces bound one,
/// and so on. Any surviving external index decreases by the number of names.
/// Nested binders retain their indices; inserted free names cannot be captured.
/// This is equivalent to substituting each free name at bound zero in reverse
/// order, without copying the whole reachable term once per local.
pub(crate) fn open_bound_telescope_with(
    term: &WireExpr,
    names: &[&WireName],
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        None,
        Operation::OpenMany { names },
        Mode::Rewrite { scope: 0 },
        budget,
        cancelled,
    )
}

/// Close a term over one free name, shifting existing external indices away
/// from the new binder.
pub fn abstract_free(
    term: &WireExpr,
    name: &WireName,
    budget: TermBudget,
) -> TermOutcome<WireExpr> {
    abstract_free_with(term, name, budget, || false)
}

pub fn abstract_free_with(
    term: &WireExpr,
    name: &WireName,
    budget: TermBudget,
    mut cancelled: impl FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        None,
        Operation::Close { name },
        Mode::Rewrite { scope: 0 },
        budget,
        &mut cancelled,
    )
}

/// Close a term over an ordered telescope of query-local free names in one
/// occurrence walk.
///
/// `ordinals` records each name's outer-to-inner binder position. A prefix of
/// `binder_count` entries is in scope at the term root, so ordinal `0` becomes
/// bound index `binder_count - 1` and the last active ordinal becomes index
/// zero. Existing external bound variables are raised by the whole prefix at
/// once. Names whose ordinal is outside the active prefix remain free.
pub(crate) fn abstract_free_telescope_with(
    term: &WireExpr,
    ordinals: &BTreeMap<WireName, u32>,
    binder_count: u32,
    budget: TermBudget,
    cancelled: &mut dyn FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        None,
        Operation::CloseMany {
            ordinals,
            binder_count,
        },
        Mode::Rewrite { scope: 0 },
        budget,
        cancelled,
    )
}

/// Replace one free name capture-safely throughout a term.
pub fn substitute_free(
    term: &WireExpr,
    name: &WireName,
    replacement: &WireExpr,
    budget: TermBudget,
) -> TermOutcome<WireExpr> {
    substitute_free_with(term, name, replacement, budget, || false)
}

pub fn substitute_free_with(
    term: &WireExpr,
    name: &WireName,
    replacement: &WireExpr,
    budget: TermBudget,
    mut cancelled: impl FnMut() -> bool,
) -> TermOutcome<WireExpr> {
    transform_with(
        term,
        Some(replacement),
        Operation::Free { name },
        Mode::Rewrite { scope: 0 },
        budget,
        &mut cancelled,
    )
}

#[cfg(test)]
mod telescope_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whnf::{WhnfBudget, WhnfContext, WhnfOutcome, whnf};
    use crate::wire::LevelNode;

    const CHAIN: usize = 1000;

    /// `Sort (succ^999 0)` applied to `Sort 0`, over a level arena holding the
    /// whole 1000-node chain. The `Sort 0` subterm references one level.
    fn bloated() -> Option<(WireExpr, ExprId)> {
        let mut levels = vec![LevelNode::Zero];
        for index in 1..CHAIN {
            levels.push(LevelNode::Succ(LevelId::from_index(index - 1)?));
        }
        let nodes = vec![
            ExprNode::Sort {
                level: LevelId::from_index(CHAIN - 1)?,
            },
            ExprNode::Sort {
                level: LevelId::ZERO,
            },
            ExprNode::Apply {
                function: ExprId::from_index(0)?,
                argument: ExprId::from_index(1)?,
            },
        ];
        Some((
            WireExpr::from_parts(nodes, levels, ExprId::from_index(2)?),
            ExprId::from_index(1)?,
        ))
    }

    /// Copying a subterm carries only the levels it references. Before this,
    /// `copy_subterm_with` copied the source's WHOLE level arena into every
    /// output. Level arenas therefore only grew as rewrites composed, until
    /// one Init proof (`Array.binSearchAux._unary._proof_4`) exhausted a
    /// 20 GB cap inside the checker. With compaction it is admitted in 13 s
    /// at about 0.6 GB.
    #[test]
    fn copying_a_subterm_carries_only_its_own_levels() {
        let fixture = bloated();
        assert!(fixture.is_some(), "fixture construction");
        if let Some((term, small)) = fixture {
            assert_eq!(term.levels().len(), CHAIN);
            let copy = copy_subterm_with(&term, small, TermBudget::unlimited(), &mut || false);
            assert!(
                matches!(&copy, TermOutcome::Complete(copied) if copied.levels().len() == 1),
                "{copy:?}"
            );
        }
    }

    fn name(text: &str) -> WireName {
        WireName::from_parts(vec![crate::wire::NamePart::Text(text.to_owned())])
    }

    fn lambda(binder_type: ExprId, body: ExprId) -> ExprNode {
        ExprNode::Lambda {
            binder_name: name("b"),
            binder_type,
            body,
            style: crate::wire::BinderStyle::Default,
        }
    }

    /// `fun (x : T) => fun (y : T) => T`, where `T` is one node met at binder
    /// depths 0, 1 and 2.
    fn shared_across_depths() -> Option<WireExpr> {
        let nodes = vec![
            ExprNode::Sort {
                level: LevelId::ZERO,
            },
            lambda(ExprId::from_index(0)?, ExprId::from_index(0)?),
            lambda(ExprId::from_index(0)?, ExprId::from_index(1)?),
        ];
        Some(WireExpr::from_parts(
            nodes,
            vec![LevelNode::Zero],
            ExprId::from_index(2)?,
        ))
    }

    /// The tree a term denotes, as text, for comparing shapes.
    fn render(term: &WireExpr, id: ExprId) -> String {
        match term.node(id) {
            Some(ExprNode::Bound { index }) => format!("#{index}"),
            Some(ExprNode::Free { .. }) => "x".to_owned(),
            Some(ExprNode::Sort { .. }) => "Sort".to_owned(),
            Some(ExprNode::Lambda {
                binder_type, body, ..
            }) => format!(
                "(fun {} {})",
                render(term, *binder_type),
                render(term, *body)
            ),
            Some(ExprNode::Apply { function, argument }) => {
                format!("({} {})", render(term, *function), render(term, *argument))
            }
            _ => "?".to_owned(),
        }
    }

    /// A pure copy changes nothing, so a node shared across binder depths is
    /// copied once. Keyed by depth, as the other rewrites must be, `T` came out
    /// three times.
    #[test]
    fn a_pure_copy_keeps_sharing_across_binder_depths() {
        let term = shared_across_depths();
        assert!(term.is_some(), "fixture construction");
        if let Some(term) = term {
            let copy =
                copy_subterm_with(&term, term.root(), TermBudget::unlimited(), &mut || false);
            assert!(
                matches!(&copy, TermOutcome::Complete(copied) if copied.nodes().len() == 3),
                "{copy:?}"
            );
        }
    }

    /// `x (fun (y : Sort 0) => x)`, with `x` free and one node. Closing over
    /// `x` depends on binder depth: the outer `x` becomes index 0 and the inner
    /// one index 1, so this rewrite must still key its visits by depth.
    #[test]
    fn closing_over_a_shared_free_name_respects_binder_depth() {
        let term = (|| {
            Some(WireExpr::from_parts(
                vec![
                    ExprNode::Free { name: name("x") },
                    ExprNode::Sort {
                        level: LevelId::ZERO,
                    },
                    lambda(ExprId::from_index(1)?, ExprId::from_index(0)?),
                    ExprNode::Apply {
                        function: ExprId::from_index(0)?,
                        argument: ExprId::from_index(2)?,
                    },
                ],
                vec![LevelNode::Zero],
                ExprId::from_index(3)?,
            ))
        })();
        assert!(term.is_some(), "fixture construction");
        if let Some(term) = term {
            let closed = abstract_free(&term, &name("x"), TermBudget::unlimited());
            assert!(
                matches!(&closed, TermOutcome::Complete(out) if render(out, out.root()) == "(#0 (fun Sort #1))"),
                "{closed:?}"
            );
        }
    }

    /// The rewrites behind `raise_external_bounds`, `substitute_bound` and the
    /// free-variable operations shed unreferenced levels in the same way, so
    /// an input that arrives bloated does not pass its bloat on.
    #[test]
    fn rewriting_a_term_sheds_levels_it_does_not_reference() {
        let fixture = bloated();
        assert!(fixture.is_some(), "fixture construction");
        if let Some((term, _)) = fixture {
            let root = ExprId::from_index(0);
            assert!(root.is_some());
            if let Some(root) = root {
                let only_zero = WireExpr::from_parts(
                    vec![ExprNode::Sort {
                        level: LevelId::ZERO,
                    }],
                    term.levels().to_vec(),
                    root,
                );
                let raised = raise_external_bounds(&only_zero, 1, 0, TermBudget::unlimited());
                assert!(
                    matches!(&raised, TermOutcome::Complete(out) if out.levels().len() == 1),
                    "{raised:?}"
                );
            }
        }
    }

    fn id(index: usize) -> ExprId {
        ExprId::from_index(index).expect("bounded test arena")
    }

    /// One closed DAG is used as every binder domain, and also replaces the
    /// outer variable beneath all the binders. Both cursors belong to one arena.
    fn scoped_diamond(depth: u32, diamonds: usize) -> (WireExpr, ExprId) {
        let mut nodes = vec![ExprNode::Sort {
            level: LevelId::ZERO,
        }];
        for _ in 0..diamonds {
            let child = id(nodes.len() - 1);
            nodes.push(ExprNode::Apply {
                function: child,
                argument: child,
            });
        }
        let replacement = id(nodes.len() - 1);
        nodes.push(ExprNode::Bound { index: depth });
        for _ in 0..depth {
            nodes.push(lambda(replacement, id(nodes.len() - 1)));
        }
        let root = id(nodes.len() - 1);
        (
            WireExpr::from_parts(nodes, vec![LevelNode::Zero], root),
            replacement,
        )
    }

    #[test]
    fn substitution_preserves_an_unaffected_dag_across_scopes_and_input_roles() {
        let (term, replacement) = scoped_diamond(128, 24);
        let count = term.nodes().len() as u64;
        let result = substitute_bound_subterms_with(
            &term,
            term.root(),
            0,
            &term,
            replacement,
            TermBudget::new(count * 3, count * 12).with_max_arena_nodes(count),
            &mut || false,
        );
        let TermOutcome::Complete(result) = result else {
            panic!("{result:?}")
        };
        assert_eq!(result.nodes().len(), term.nodes().len() - 1);
        let mut cursor = result.root();
        let mut shared_domain = None;
        for _ in 0..128 {
            let ExprNode::Lambda {
                binder_type, body, ..
            } = result.node(cursor).unwrap()
            else {
                panic!("lost binder")
            };
            assert_eq!(*shared_domain.get_or_insert(*binder_type), *binder_type);
            cursor = *body;
        }
        assert_eq!(
            Some(cursor),
            shared_domain,
            "replacement shares the original closed DAG"
        );
    }

    #[test]
    fn unchanged_scopes_never_supply_an_active_bound_rewrite() {
        for first_is_bound in [false, true] {
            let term = WireExpr::from_parts(
                vec![
                    ExprNode::Bound { index: 0 },
                    ExprNode::Sort {
                        level: LevelId::ZERO,
                    },
                    lambda(id(1), id(0)),
                    ExprNode::Apply {
                        function: id(if first_is_bound { 0 } else { 2 }),
                        argument: id(if first_is_bound { 2 } else { 0 }),
                    },
                ],
                vec![LevelNode::Zero],
                id(3),
            );
            let replacement = WireExpr::from_parts(
                vec![ExprNode::NatLiteral {
                    limbs_le: crate::wire::SmallLimbs::one(7),
                }],
                vec![],
                id(0),
            );
            let result = substitute_bound(&term, 0, &replacement, TermBudget::unlimited());
            let TermOutcome::Complete(result) = result else {
                panic!("{result:?}")
            };
            let ExprNode::Apply { function, argument } = result.node(result.root()).unwrap() else {
                panic!("lost application")
            };
            let (bound, nested) = if first_is_bound {
                (*function, *argument)
            } else {
                (*argument, *function)
            };
            assert!(
                matches!(result.node(bound), Some(ExprNode::NatLiteral { limbs_le }) if limbs_le == &[7])
            );
            let ExprNode::Lambda { body, .. } = result.node(nested).unwrap() else {
                panic!("lost lambda")
            };
            assert_eq!(result.node(*body), Some(&ExprNode::Bound { index: 0 }));
        }
    }

    #[test]
    fn equal_slot_numbers_in_different_arenas_never_alias() {
        let subject = WireExpr::from_parts(
            vec![
                ExprNode::NatLiteral {
                    limbs_le: crate::wire::SmallLimbs::one(7),
                },
                ExprNode::Bound { index: 0 },
                ExprNode::Apply {
                    function: id(0),
                    argument: id(1),
                },
            ],
            vec![],
            id(2),
        );
        let replacement = WireExpr::from_parts(
            vec![ExprNode::NatLiteral {
                limbs_le: crate::wire::SmallLimbs::one(9),
            }],
            vec![],
            id(0),
        );
        let result = substitute_bound(&subject, 0, &replacement, TermBudget::unlimited());
        let TermOutcome::Complete(result) = result else {
            panic!("{result:?}")
        };
        let ExprNode::Apply { function, argument } = result.node(result.root()).unwrap() else {
            panic!("lost app")
        };
        assert_ne!(function, argument);
        assert!(
            matches!(result.node(*function), Some(ExprNode::NatLiteral { limbs_le }) if limbs_le == &[7])
        );
        assert!(
            matches!(result.node(*argument), Some(ExprNode::NatLiteral { limbs_le }) if limbs_le == &[9])
        );
    }

    #[test]
    fn shared_scope_rewrites_keep_every_observed_stop_typed_and_recover() {
        let (term, replacement) = scoped_diamond(6, 5);
        let pristine = term.clone();
        let mut polls = 0;
        let success = substitute_bound_subterms_with(
            &term,
            term.root(),
            0,
            &term,
            replacement,
            TermBudget::unlimited(),
            &mut || {
                polls += 1;
                false
            },
        );
        assert!(matches!(success, TermOutcome::Complete(_)));
        for stop in 1..=polls {
            let mut calls = 0;
            let result = substitute_bound_subterms_with(
                &term,
                term.root(),
                0,
                &term,
                replacement,
                TermBudget::unlimited(),
                &mut || {
                    calls += 1;
                    calls == stop
                },
            );
            assert!(
                matches!(
                    result,
                    TermOutcome::Inconclusive(TermStop::Cancelled { .. })
                ),
                "poll {stop}: {result:?}"
            );
            assert_eq!(term, pristine);
        }
        for budget in [
            TermBudget::new(0, u64::MAX),
            TermBudget::new(u64::MAX, 0),
            TermBudget::unlimited().with_max_arena_nodes(1),
        ] {
            assert!(matches!(
                substitute_bound_subterms_with(
                    &term,
                    term.root(),
                    0,
                    &term,
                    replacement,
                    budget,
                    &mut || false,
                ),
                TermOutcome::Inconclusive(TermStop::Resource { .. })
            ));
        }
        assert_eq!(
            substitute_bound_subterms_with(
                &term,
                term.root(),
                0,
                &term,
                replacement,
                TermBudget::unlimited(),
                &mut || false,
            ),
            success
        );
    }

    /// `let x := z; let x := f x x; ...; x`. The binary value is shared
    /// across lexical depths in the input, just as imported let-bound circuits
    /// share syntax. Its normal form denotes an exponential tree but is a DAG
    /// with two application nodes per layer.
    fn circuit_lets(depth: usize) -> (WireExpr, WireExpr) {
        let mut nodes = vec![
            ExprNode::Free { name: name("T") },
            ExprNode::Free { name: name("z") },
            ExprNode::Free { name: name("f") },
            ExprNode::Bound { index: 0 },
            ExprNode::Apply {
                function: id(2),
                argument: id(3),
            },
            ExprNode::Apply {
                function: id(4),
                argument: id(3),
            },
        ];
        let mut body = id(3);
        for _ in 0..depth {
            nodes.push(ExprNode::Let {
                declaration_name: name("x"),
                type_: id(0),
                value: id(5),
                body,
                non_dependent: false,
            });
            body = id(nodes.len() - 1);
        }
        nodes.push(ExprNode::Let {
            declaration_name: name("x"),
            type_: id(0),
            value: id(1),
            body,
            non_dependent: false,
        });
        let root = id(nodes.len() - 1);
        let input = WireExpr::from_parts(nodes, vec![], root);
        let mut nodes = vec![
            ExprNode::Free { name: name("z") },
            ExprNode::Free { name: name("f") },
        ];
        let mut root = id(0);
        for _ in 0..depth {
            let partial = id(nodes.len());
            nodes.push(ExprNode::Apply {
                function: id(1),
                argument: root,
            });
            nodes.push(ExprNode::Apply {
                function: partial,
                argument: root,
            });
            root = id(nodes.len() - 1);
        }
        (input, WireExpr::from_parts(nodes, vec![], root))
    }

    #[test]
    fn zeta_reduction_keeps_a_shared_let_circuit_linear() {
        let depth = 48;
        let (input, expected) = circuit_lets(depth);
        let bound = (4 * depth + 16) as u64;
        let budget = WhnfBudget::new(
            10_000,
            (depth + 1) as u64,
            TermBudget::new(bound * 4, bound * 10).with_max_arena_nodes(bound),
        );
        let result = whnf(&input, &WhnfContext::default(), budget);
        let WhnfOutcome::Complete(result) = result else {
            panic!("{result:?}")
        };
        assert_eq!(result.reductions, (depth + 1) as u64);
        assert_eq!(result.term.nodes().len(), 2 * depth + 2);
        assert!(matches!(
            crate::defeq::def_eq(
                &result.term,
                &expected,
                &WhnfContext::default(),
                crate::defeq::DefEqBudget::unlimited(),
            ),
            crate::defeq::DefEqOutcome::Equal(_)
        ));
        // Inspect the actual DAG, not an expanded rendering of its 2^48 leaves.
        let mut root = result.term.root();
        for _ in 0..depth {
            let ExprNode::Apply { function, argument } = result.term.node(root).unwrap() else {
                panic!("lost application")
            };
            let ExprNode::Apply { argument: left, .. } = result.term.node(*function).unwrap()
            else {
                panic!("lost partial application")
            };
            assert_eq!(left, argument);
            root = *argument;
        }
        assert!(
            matches!(result.term.node(root), Some(ExprNode::Free { name: value }) if value == &name("z"))
        );
    }
}
