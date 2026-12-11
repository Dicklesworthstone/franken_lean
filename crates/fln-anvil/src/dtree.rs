//! §12.2 — Compiled discrimination-tree automata (`FLNDTREE` V1).
//!
//! [`DTree`] is the live in-memory first-order discrimination trie;
//! [`DiscriminationTree`] is its canonical, version-tagged, SHA-256 content-addressed
//! CAS artifact. Every compilation, decoding, validation, and direct automaton lookup
//! is iterative (zero recursion), metered, cancellable (FL-INV-07), and strictly
//! deterministic (FL-INV-01).
//!
//! Retrieval is a **sound pre-filter**: returned candidate rule names are a
//! deterministic, deduplicated superset of every indexed rule whose pattern could
//! match the query term. It grants zero proof or admission authority (FL-INV-06).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::name::{LeafView, Name};

use crate::SimpSet;

/// Current canonical compiled discrimination-tree automaton format version.
pub const DTREE_AUTOMATON_VERSION: u32 = 1;

const MAGIC: &[u8; 8] = b"FLNDTREE";
const ENVELOPE_LEN: usize = 8 + 4 + 32; // magic + version + sha256(body)
const HEADER_LEN: usize = ENVELOPE_LEN + 4 * 4; // 60 bytes

const NAME_TAG_STR: u8 = 0;
const NAME_TAG_NUM: u8 = 1;
const NAME_TAG_NUM_OVERFLOW: u8 = 2;

const KEY_TAG_CONST: u8 = 0;
const KEY_TAG_BVAR: u8 = 1;
const KEY_TAG_STAR: u8 = 2;
const KEY_TAG_NAT: u8 = 3;
const KEY_TAG_STR: u8 = 4;

/// A key in the discrimination tree, representing a flattened term pattern.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DTreeKey {
    /// A constant head (fully qualified name + arity).
    Const { name: Name, arity: u32 },
    /// A bound variable (de Bruijn index in the pattern).
    BVar(u32),
    /// A wildcard matching any subterm.
    Star,
    /// A literal value.
    Literal(DTreeLiteral),
}

impl DTreeKey {
    /// The number of immediate child subterms this key's node carries in a
    /// flattened preorder sequence: a `Const` head is followed by exactly `arity`
    /// child subterms; every other key is a leaf.
    pub(crate) const fn arity(&self) -> u32 {
        match self {
            DTreeKey::Const { arity, .. } => *arity,
            DTreeKey::BVar(_) | DTreeKey::Star | DTreeKey::Literal(_) => 0,
        }
    }
}

/// Literal values in discrimination-tree keys.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DTreeLiteral {
    Nat(u64),
    String(String),
}

/// Resource limits for compiling, validating, decoding, and querying
/// [`DiscriminationTree`] artifacts (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DTreeLimits {
    pub max_bytes: usize,
    pub max_nodes: usize,
    pub max_edges: usize,
    pub max_rules: usize,
    pub max_names: usize,
    pub max_name_components: usize,
    pub max_string_bytes: usize,
    pub max_steps: u64,
}

impl Default for DTreeLimits {
    fn default() -> Self {
        Self {
            max_bytes: 64 * 1024 * 1024,
            max_nodes: 1_000_000,
            max_edges: 2_000_000,
            max_rules: 2_000_000,
            max_names: 1_000_000,
            max_name_components: 256,
            max_string_bytes: 64 * 1024,
            max_steps: 5_000_000,
        }
    }
}

/// Typed non-answer reason when compilation, decoding, validation, or lookup
/// hits a resource or cancellation bound (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DTreeInconclusive {
    Cancelled,
    ByteLimit,
    NodeLimit,
    EdgeLimit,
    RuleLimit,
    NameLimit,
    NameComponentLimit,
    StringLimit,
    StepLimit,
}

/// Typed failure when compiling, validating, decoding, or querying a
/// [`DiscriminationTree`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DTreeCodecError {
    UnsupportedVersion(u32),
    HashMismatch {
        expected: [u8; 32],
        actual: [u8; 32],
    },
    RuleCountMismatch {
        header: u32,
        decoded: u32,
    },
    Encoding(&'static str),
    Inconclusive(DTreeInconclusive),
}

impl From<DTreeInconclusive> for DTreeCodecError {
    fn from(value: DTreeInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for DTreeCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported discrimination-tree version {v}"),
            Self::HashMismatch { .. } => write!(f, "discrimination-tree source hash mismatch"),
            Self::RuleCountMismatch { header, decoded } => write!(
                f,
                "discrimination-tree rule count mismatch: header {header}, decoded {decoded}"
            ),
            Self::Encoding(reason) => write!(f, "malformed discrimination-tree encoding: {reason}"),
            Self::Inconclusive(reason) => write!(f, "discrimination-tree inconclusive: {reason:?}"),
        }
    }
}

/// A compiled discrimination-tree automaton for fast rule lookup.
///
/// Per-library indexes are shipped as CAS artifacts (olean-next attachments)
/// and loaded at elaboration time. The content hash of the backing `SimpSet`
/// determines cache identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscriminationTree {
    /// SHA-256 content hash of the canonical automaton payload.
    pub source_hash: [u8; 32],
    /// Number of rule entries indexed.
    pub rule_count: u32,
    /// The serialized automaton state (format is version-tagged `FLNDTREE` V1).
    pub automaton: Vec<u8>,
}

/// Flatten an expression into the preorder discrimination-tree key sequence that
/// [`DTree`] indexes and queries.
///
/// This is the first-order approximation Lean's discrimination trees use: a
/// constant-headed application `f a₁ … aₙ` becomes
/// `[Const{f, n}, ⟨a₁⟩, …, ⟨aₙ⟩]`; a bare constant is `Const{name, 0}`; a bound
/// variable keeps its de Bruijn index; a `Nat`/`String` literal becomes a
/// `Literal`; and everything a first-order key cannot name precisely —
/// metavariables, free variables, sorts, binders, projections, a `Nat` literal
/// too large for `u64`, and a non-constant application head — collapses to
/// [`DTreeKey::Star`], which matches any subterm. `MData` wrappers are
/// transparent. Over-approximating with `Star` keeps retrieval sound as a
/// pre-filter: it never drops a genuine match, it only admits extra candidates
/// the caller confirms with real unification.
pub fn flatten(expr: &Expr) -> Vec<DTreeKey> {
    let mut keys = Vec::new();
    let mut stack = vec![expr];
    while let Some(mut current) = stack.pop() {
        while let ExprNode::MData { expr, .. } = current.node() {
            current = expr;
        }
        match current.node() {
            ExprNode::App { .. } => {
                let (head, arguments) = unwind_application(current);
                if let ExprNode::Const { name, .. } = head.node() {
                    keys.push(DTreeKey::Const {
                        name: name.clone(),
                        arity: u32::try_from(arguments.len()).unwrap_or(u32::MAX),
                    });
                    for argument in arguments.into_iter().rev() {
                        stack.push(argument);
                    }
                } else {
                    keys.push(DTreeKey::Star);
                }
            }
            ExprNode::Const { name, .. } => keys.push(DTreeKey::Const {
                name: name.clone(),
                arity: 0,
            }),
            ExprNode::BVar { idx } => keys.push(DTreeKey::BVar(*idx)),
            ExprNode::Lit { literal } => keys.push(match literal {
                Literal::Nat(value) => match value.to_u64() {
                    Some(value) => DTreeKey::Literal(DTreeLiteral::Nat(value)),
                    None => DTreeKey::Star,
                },
                Literal::Str(value) => DTreeKey::Literal(DTreeLiteral::String(value.clone())),
            }),
            ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lam { .. }
            | ExprNode::ForallE { .. }
            | ExprNode::LetE { .. }
            | ExprNode::Proj { .. } => keys.push(DTreeKey::Star),
            ExprNode::MData { .. } => unreachable!("MData is unwrapped above"),
        }
    }
    keys
}

/// Metered, cancellable equivalent of [`flatten`]. Produces the exact same
/// preorder key sequence while charging `meter` for every visited node, `MData`
/// wrapper, and application-spine link so exponential shared-DAG expressions
/// terminate with [`DTreeInconclusive::StepLimit`] or
/// [`DTreeInconclusive::Cancelled`] instead of exhausting memory or CPU.
fn flatten_with_meter(
    expr: &Expr,
    meter: &mut DTreeMeter<'_>,
) -> Result<Vec<DTreeKey>, DTreeCodecError> {
    let mut keys = Vec::new();
    let mut stack = vec![expr];
    while let Some(mut current) = stack.pop() {
        meter.tick(1)?;
        while let ExprNode::MData { expr, .. } = current.node() {
            meter.tick(1)?;
            current = expr;
        }
        match current.node() {
            ExprNode::App { .. } => {
                let (head, arguments) = unwind_application_with_meter(current, meter)?;
                if let ExprNode::Const { name, .. } = head.node() {
                    keys.push(DTreeKey::Const {
                        name: name.clone(),
                        arity: u32::try_from(arguments.len()).unwrap_or(u32::MAX),
                    });
                    for argument in arguments.into_iter().rev() {
                        stack.push(argument);
                    }
                } else {
                    keys.push(DTreeKey::Star);
                }
            }
            ExprNode::Const { name, .. } => keys.push(DTreeKey::Const {
                name: name.clone(),
                arity: 0,
            }),
            ExprNode::BVar { idx } => keys.push(DTreeKey::BVar(*idx)),
            ExprNode::Lit { literal } => keys.push(match literal {
                Literal::Nat(value) => match value.to_u64() {
                    Some(value) => DTreeKey::Literal(DTreeLiteral::Nat(value)),
                    None => DTreeKey::Star,
                },
                Literal::Str(value) => DTreeKey::Literal(DTreeLiteral::String(value.clone())),
            }),
            ExprNode::FVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Lam { .. }
            | ExprNode::ForallE { .. }
            | ExprNode::LetE { .. }
            | ExprNode::Proj { .. } => keys.push(DTreeKey::Star),
            ExprNode::MData { .. } => unreachable!("MData is unwrapped above"),
        }
    }
    Ok(keys)
}

/// Unwind an application spine `f a₁ … aₙ` into its head `f` (transparent through
/// `MData`) and its arguments in application order.
fn unwind_application(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut arguments = Vec::new();
    let mut head = expr;
    loop {
        while let ExprNode::MData { expr, .. } = head.node() {
            head = expr;
        }
        match head.node() {
            ExprNode::App { f, a } => {
                arguments.push(a);
                head = f;
            }
            _ => break,
        }
    }
    arguments.reverse();
    (head, arguments)
}

/// Metered, cancellable equivalent of [`unwind_application`].
fn unwind_application_with_meter<'a>(
    expr: &'a Expr,
    meter: &mut DTreeMeter<'_>,
) -> Result<(&'a Expr, Vec<&'a Expr>), DTreeCodecError> {
    let mut arguments = Vec::new();
    let mut head = expr;
    loop {
        while let ExprNode::MData { expr, .. } = head.node() {
            meter.tick(1)?;
            head = expr;
        }
        match head.node() {
            ExprNode::App { f, a } => {
                meter.tick(1)?;
                arguments.push(a);
                head = f;
            }
            _ => break,
        }
    }
    arguments.reverse();
    Ok((head, arguments))
}

/// The index one past the complete subterm that begins at `start` in a flattened
/// preorder key sequence, computed from each key's [`DTreeKey::arity`].
fn subterm_end(keys: &[DTreeKey], start: usize) -> usize {
    let mut pending = 1usize;
    let mut position = start;
    while pending > 0 {
        let Some(key) = keys.get(position) else {
            break;
        };
        pending = (pending - 1).saturating_add(key.arity() as usize);
        position += 1;
    }
    position
}

/// Metered, cancellable equivalent of [`subterm_end`].
fn subterm_end_with_meter(
    keys: &[DTreeKey],
    start: usize,
    meter: &mut DTreeMeter<'_>,
) -> Result<usize, DTreeCodecError> {
    let mut pending = 1usize;
    let mut position = start;
    while pending > 0 {
        meter.tick(1)?;
        let Some(key) = keys.get(position) else {
            break;
        };
        pending = (pending - 1).saturating_add(key.arity() as usize);
        position += 1;
    }
    Ok(position)
}

/// A node in the live discrimination trie: rules that terminate here, and the
/// keyed edges to deeper positions. `BTreeMap`/`BTreeSet` keep child and rule
/// order deterministic.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct DTreeNode {
    children: BTreeMap<DTreeKey, DTreeNode>,
    rules: BTreeSet<Name>,
}

/// A live first-order discrimination tree: the in-memory lookup substrate `simp`
/// and `aesop` query for rewrite candidates. Rule left-hand sides are inserted as
/// flattened key sequences ([`flatten`]); a query term retrieves every rule whose
/// pattern could match it, by the standard wildcard-skip retrieval.
///
/// This is the queryable form; [`DiscriminationTree`] is its serialized CAS
/// artifact. Retrieval is a **sound pre-filter**: the returned candidates are a
/// superset of the true matches — a stored wildcard matches any subterm, so some
/// candidates still need real unification — ordered deterministically by rule
/// name. It never drops a genuine match.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DTree {
    root: DTreeNode,
    rule_count: u32,
}

impl DTree {
    /// An empty discrimination tree.
    pub fn new() -> Self {
        Self::default()
    }

    /// Build a live discrimination tree from every rule's LHS in a [`SimpSet`].
    pub fn from_simp_set(set: &SimpSet) -> Self {
        let mut tree = Self::new();
        for (name, rule) in &set.rules {
            tree.insert(&rule.lhs, name.clone());
        }
        tree
    }

    /// Compile a [`SimpSet`] directly into a versioned CAS [`DiscriminationTree`].
    pub fn compile_from_simp_set(set: &SimpSet) -> Result<DiscriminationTree, DTreeCodecError> {
        Self::from_simp_set(set).compile()
    }

    /// The number of distinct `(pattern, rule)` entries indexed.
    pub fn rule_count(&self) -> u32 {
        self.rule_count
    }

    /// Index `rule` under the discrimination key of `pattern` (a rule's LHS).
    pub fn insert(&mut self, pattern: &Expr, rule: Name) {
        let mut node = &mut self.root;
        for key in flatten(pattern) {
            node = node.children.entry(key).or_default();
        }
        if node.rules.insert(rule) {
            self.rule_count = self.rule_count.saturating_add(1);
        }
    }

    /// Every indexed rule whose pattern could match `term`, deterministically
    /// ordered by rule name and deduplicated. A stored wildcard matches any
    /// subterm of `term`; a stored concrete key must equal the term's key at that
    /// position.
    pub fn candidates(&self, term: &Expr) -> Vec<Name> {
        let keys = flatten(term);
        let mut matches = Vec::new();
        // Explicit worklist rather than recursion: a deeply nested term must not
        // overflow the stack (the discipline the kernel term-walkers keep).
        let mut work = vec![(&self.root, 0usize)];
        while let Some((node, position)) = work.pop() {
            let Some(key) = keys.get(position) else {
                matches.extend(node.rules.iter().cloned());
                continue;
            };
            if let Some(child) = node.children.get(key) {
                work.push((child, position + 1));
            }
            // A stored wildcard matches the term's whole subterm at `position`.
            // Skip that branch when the term's own key is already a wildcard: the
            // exact edge above already followed it, and taking it twice would
            // double-count the same match.
            if *key != DTreeKey::Star
                && let Some(child) = node.children.get(&DTreeKey::Star)
            {
                work.push((child, subterm_end(&keys, position)));
            }
        }
        matches.sort();
        matches.dedup();
        matches
    }

    /// Compile this live trie into a canonical, content-addressed `FLNDTREE` V1
    /// [`DiscriminationTree`] CAS artifact under default limits.
    pub fn compile(&self) -> Result<DiscriminationTree, DTreeCodecError> {
        self.compile_with_limits(DTreeLimits::default(), &mut || false)
    }

    /// Compile this live trie into a canonical `FLNDTREE` V1 artifact under
    /// explicit resource limits and cancellation callback.
    pub fn compile_with_limits(
        &self,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<DiscriminationTree, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        // Pass 1: BFS-order every node iteratively so parent < child strictly
        // and all unique names are collected in canonical `BTreeSet` order.
        let mut bfs_nodes: Vec<&DTreeNode> = Vec::new();
        let mut node_children_ids: Vec<Vec<(&DTreeKey, u32)>> = Vec::new();
        let mut name_set: BTreeSet<Name> = BTreeSet::new();
        let mut total_edges: usize = 0;
        let mut total_rules: usize = 0;

        bfs_nodes.push(&self.root);
        let mut cursor = 0usize;
        while cursor < bfs_nodes.len() {
            meter.tick(1)?;
            if bfs_nodes.len() > limits.max_nodes {
                return Err(DTreeInconclusive::NodeLimit.into());
            }
            let node = bfs_nodes[cursor];
            let mut edges = Vec::with_capacity(node.children.len());
            for (key, child) in &node.children {
                meter.tick(1)?;
                total_edges = total_edges
                    .checked_add(1)
                    .ok_or(DTreeInconclusive::EdgeLimit)?;
                if total_edges > limits.max_edges {
                    return Err(DTreeInconclusive::EdgeLimit.into());
                }
                if let DTreeKey::Const { name, .. } = key {
                    name_set.insert(name.clone());
                }
                if let DTreeKey::Literal(DTreeLiteral::String(s)) = key
                    && s.len() > limits.max_string_bytes
                {
                    return Err(DTreeInconclusive::StringLimit.into());
                }
                let child_id =
                    u32::try_from(bfs_nodes.len()).map_err(|_| DTreeInconclusive::NodeLimit)?;
                bfs_nodes.push(child);
                if bfs_nodes.len() > limits.max_nodes {
                    return Err(DTreeInconclusive::NodeLimit.into());
                }
                edges.push((key, child_id));
            }
            for rule in &node.rules {
                meter.tick(1)?;
                total_rules = total_rules
                    .checked_add(1)
                    .ok_or(DTreeInconclusive::RuleLimit)?;
                if total_rules > limits.max_rules {
                    return Err(DTreeInconclusive::RuleLimit.into());
                }
                name_set.insert(rule.clone());
            }
            node_children_ids.push(edges);
            cursor += 1;
        }

        if name_set.len() > limits.max_names {
            return Err(DTreeInconclusive::NameLimit.into());
        }
        let rule_count = u32::try_from(total_rules).map_err(|_| DTreeInconclusive::RuleLimit)?;
        let node_count =
            u32::try_from(bfs_nodes.len()).map_err(|_| DTreeInconclusive::NodeLimit)?;
        let edge_count = u32::try_from(total_edges).map_err(|_| DTreeInconclusive::EdgeLimit)?;
        let name_count = u32::try_from(name_set.len()).map_err(|_| DTreeInconclusive::NameLimit)?;

        // Build deterministic Name -> u32 table in strict Ord order.
        let mut name_table: Vec<Name> = Vec::with_capacity(name_set.len());
        let mut name_ids: BTreeMap<Name, u32> = BTreeMap::new();
        for name in name_set {
            meter.tick(1)?;
            let id = u32::try_from(name_table.len()).map_err(|_| DTreeInconclusive::NameLimit)?;
            name_ids.insert(name.clone(), id);
            name_table.push(name);
        }

        // Encode payload after the fixed 64-byte header so `source_hash = sha256(payload)`.
        let mut payload = Vec::new();

        // 1. Name table.
        for name in &name_table {
            encode_name(&mut payload, name, &mut meter)?;
        }

        // 2. Node records: (edge_start, edge_len, rule_start, rule_len).
        let mut edge_offset = 0u32;
        let mut rule_offset = 0u32;
        for (idx, node) in bfs_nodes.iter().enumerate() {
            meter.tick(1)?;
            let edge_len = u32::try_from(node_children_ids[idx].len())
                .map_err(|_| DTreeInconclusive::EdgeLimit)?;
            let rule_len =
                u32::try_from(node.rules.len()).map_err(|_| DTreeInconclusive::RuleLimit)?;
            push_u32(&mut payload, edge_offset, &mut meter)?;
            push_u32(&mut payload, edge_len, &mut meter)?;
            push_u32(&mut payload, rule_offset, &mut meter)?;
            push_u32(&mut payload, rule_len, &mut meter)?;
            edge_offset = edge_offset
                .checked_add(edge_len)
                .ok_or(DTreeInconclusive::EdgeLimit)?;
            rule_offset = rule_offset
                .checked_add(rule_len)
                .ok_or(DTreeInconclusive::RuleLimit)?;
        }

        // 3. Edge table (strictly ascending DTreeKey per node because `children` is a BTreeMap).
        for edges in &node_children_ids {
            for (key, target) in edges {
                meter.tick(1)?;
                encode_key(&mut payload, key, &name_ids, &mut meter)?;
                push_u32(&mut payload, *target, &mut meter)?;
            }
        }

        // 4. Rule entry table (strictly ascending Name index per node because `rules` is a BTreeSet).
        for node in &bfs_nodes {
            for rule in &node.rules {
                meter.tick(1)?;
                let id = *name_ids
                    .get(rule)
                    .ok_or(DTreeCodecError::Encoding("missing rule name id"))?;
                push_u32(&mut payload, id, &mut meter)?;
            }
        }

        let total_len = HEADER_LEN
            .checked_add(payload.len())
            .ok_or(DTreeInconclusive::ByteLimit)?;
        if total_len > limits.max_bytes {
            return Err(DTreeInconclusive::ByteLimit.into());
        }

        let mut automaton = Vec::with_capacity(total_len);
        automaton.extend_from_slice(MAGIC);
        automaton.extend_from_slice(&DTREE_AUTOMATON_VERSION.to_le_bytes());
        automaton.extend_from_slice(&[0u8; 32]);
        automaton.extend_from_slice(&rule_count.to_le_bytes());
        automaton.extend_from_slice(&name_count.to_le_bytes());
        automaton.extend_from_slice(&node_count.to_le_bytes());
        automaton.extend_from_slice(&edge_count.to_le_bytes());
        automaton.extend_from_slice(&payload);

        let source_hash = sha256(&automaton[ENVELOPE_LEN..]);
        automaton[12..44].copy_from_slice(&source_hash);

        Ok(DiscriminationTree {
            source_hash,
            rule_count,
            automaton,
        })
    }
}

#[derive(Debug, Clone, Copy)]
struct FlatNode {
    edge_start: usize,
    edge_len: usize,
    rule_start: usize,
    rule_len: usize,
}

#[derive(Debug, Clone)]
struct FlatEdge {
    key: DTreeKey,
    target: usize,
}

/// A loaded, validated, read-only compiled discrimination-tree automaton.
///
/// Built once from a [`DiscriminationTree`] CAS artifact via
/// [`DiscriminationTree::load`] (verifying magic, version, SHA-256 content
/// hash, canonical ordering, and tree topology once) and then queried
/// repeatedly via [`CompiledDTree::candidates`] in `O(depth * log branching)`
/// with zero re-parsing or re-hashing.
#[derive(Debug, Clone)]
pub struct CompiledDTree {
    source_hash: [u8; 32],
    names: Vec<Name>,
    nodes: Vec<FlatNode>,
    edges: Vec<FlatEdge>,
    rules: Vec<u32>,
    rule_count: u32,
}

impl CompiledDTree {
    /// Content hash of the backing automaton.
    pub const fn source_hash(&self) -> [u8; 32] {
        self.source_hash
    }

    /// Number of rule entries indexed.
    pub const fn rule_count(&self) -> u32 {
        self.rule_count
    }

    /// Number of trie nodes in the flat automaton.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Number of directed edges in the flat automaton.
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Query candidate rewrite rules directly over the loaded flat automaton
    /// using binary search on sorted edge slices (matching [`DTree::candidates`]
    /// bit-for-bit without re-hashing or rebuilding a `BTreeMap` trie).
    pub fn candidates(&self, term: &Expr) -> Vec<Name> {
        let keys = flatten(term);
        let mut matches = Vec::new();
        let mut work = vec![(0usize, 0usize)];
        while let Some((node_idx, position)) = work.pop() {
            let node = self.nodes[node_idx];
            let Some(key) = keys.get(position) else {
                for &rule_id in &self.rules[node.rule_start..node.rule_start + node.rule_len] {
                    matches.push(self.names[rule_id as usize].clone());
                }
                continue;
            };
            let edges = &self.edges[node.edge_start..node.edge_start + node.edge_len];
            if let Ok(found) = edges.binary_search_by(|edge| edge.key.cmp(key)) {
                work.push((edges[found].target, position + 1));
            }
            if *key != DTreeKey::Star
                && let Ok(star_pos) = edges.binary_search_by(|edge| edge.key.cmp(&DTreeKey::Star))
            {
                work.push((edges[star_pos].target, subterm_end(&keys, position)));
            }
        }
        matches.sort();
        matches.dedup();
        matches
    }

    /// Metered, cancellable candidate query over the loaded flat automaton.
    pub fn candidates_with_limits(
        &self,
        term: &Expr,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<Vec<Name>, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        self.candidates_with_meter(term, &mut meter)
    }

    fn candidates_with_meter(
        &self,
        term: &Expr,
        meter: &mut DTreeMeter<'_>,
    ) -> Result<Vec<Name>, DTreeCodecError> {
        let keys = flatten_with_meter(term, meter)?;
        let mut matches = Vec::new();
        let mut work = vec![(0usize, 0usize)];
        while let Some((node_idx, position)) = work.pop() {
            meter.tick(1)?;
            let node = self.nodes[node_idx];
            let Some(key) = keys.get(position) else {
                for &rule_id in &self.rules[node.rule_start..node.rule_start + node.rule_len] {
                    meter.tick(1)?;
                    matches.push(self.names[rule_id as usize].clone());
                }
                continue;
            };
            let edges = &self.edges[node.edge_start..node.edge_start + node.edge_len];
            if let Ok(found) = edges.binary_search_by(|edge| edge.key.cmp(key)) {
                work.push((edges[found].target, position + 1));
            }
            if *key != DTreeKey::Star
                && let Ok(star_pos) = edges.binary_search_by(|edge| edge.key.cmp(&DTreeKey::Star))
            {
                let end = subterm_end_with_meter(&keys, position, meter)?;
                work.push((edges[star_pos].target, end));
            }
        }
        matches.sort();
        matches.dedup();
        Ok(matches)
    }

    /// Convert this loaded flat automaton into a mutable live [`DTree`].
    pub fn to_dtree(
        &self,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<DTree, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        self.to_dtree_with_meter(&mut meter)
    }

    fn to_dtree_with_meter(&self, meter: &mut DTreeMeter<'_>) -> Result<DTree, DTreeCodecError> {
        // Bottom-up assembly in reverse topological order (valid because every
        // edge satisfies `target > parent`). Zero recursion.
        let mut built: Vec<Option<DTreeNode>> = (0..self.nodes.len()).map(|_| None).collect();
        for idx in (0..self.nodes.len()).rev() {
            meter.tick(1)?;
            let flat = self.nodes[idx];
            let mut children = BTreeMap::new();
            for edge in &self.edges[flat.edge_start..flat.edge_start + flat.edge_len] {
                meter.tick(1)?;
                let child_node = built[edge.target]
                    .take()
                    .ok_or(DTreeCodecError::Encoding("shared or invalid child node"))?;
                children.insert(edge.key.clone(), child_node);
            }
            let mut rules = BTreeSet::new();
            for &rule_name_id in &self.rules[flat.rule_start..flat.rule_start + flat.rule_len] {
                meter.tick(1)?;
                rules.insert(self.names[rule_name_id as usize].clone());
            }
            built[idx] = Some(DTreeNode { children, rules });
        }
        let root = built
            .first_mut()
            .and_then(Option::take)
            .ok_or(DTreeCodecError::Encoding("missing root node"))?;
        Ok(DTree {
            root,
            rule_count: self.rule_count,
        })
    }
}

impl DiscriminationTree {
    /// Load and validate this CAS artifact once into a reusable [`CompiledDTree`]
    /// matcher under default limits.
    pub fn load(&self) -> Result<CompiledDTree, DTreeCodecError> {
        self.load_with_limits(DTreeLimits::default(), &mut || false)
    }

    /// Load and validate this CAS artifact once into a reusable [`CompiledDTree`]
    /// matcher under explicit limits and cancellation.
    pub fn load_with_limits(
        &self,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<CompiledDTree, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        self.parse_flat_with_meter(&mut meter)
    }

    /// Validate integrity (magic, version, SHA-256 content hash, canonical
    /// sorting, acyclic tree topology, and absence of trailing bytes) without
    /// rebuilding a `BTreeMap` trie.
    pub fn validate(
        &self,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<(), DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        let _ = self.parse_flat_with_meter(&mut meter)?;
        Ok(())
    }

    /// Decode this compiled CAS artifact back into a live [`DTree`] under
    /// default limits.
    pub fn decode(&self) -> Result<DTree, DTreeCodecError> {
        self.decode_with_limits(DTreeLimits::default(), &mut || false)
    }

    /// Decode this compiled CAS artifact back into a live [`DTree`] under
    /// explicit limits and cancellation (enforcing one cumulative step budget
    /// across validation and trie assembly).
    pub fn decode_with_limits(
        &self,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<DTree, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        let loaded = self.parse_flat_with_meter(&mut meter)?;
        loaded.to_dtree_with_meter(&mut meter)
    }

    /// One-shot candidate query over the serialized CAS artifact. Prefer
    /// [`DiscriminationTree::load`] + [`CompiledDTree::candidates`] when
    /// querying the same artifact repeatedly.
    pub fn candidates(&self, term: &Expr) -> Result<Vec<Name>, DTreeCodecError> {
        self.candidates_with_limits(term, DTreeLimits::default(), &mut || false)
    }

    /// One-shot metered candidate query over the serialized CAS artifact
    /// (enforcing one cumulative step budget across validation and lookup).
    pub fn candidates_with_limits(
        &self,
        term: &Expr,
        limits: DTreeLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<Vec<Name>, DTreeCodecError> {
        let mut meter = DTreeMeter::new(limits, cancel);
        let loaded = self.parse_flat_with_meter(&mut meter)?;
        loaded.candidates_with_meter(term, &mut meter)
    }

    fn parse_flat_with_meter(
        &self,
        meter: &mut DTreeMeter<'_>,
    ) -> Result<CompiledDTree, DTreeCodecError> {
        let limits = meter.limits;
        meter.tick(1)?;
        if self.automaton.len() > limits.max_bytes {
            return Err(DTreeInconclusive::ByteLimit.into());
        }
        if self.automaton.len() < HEADER_LEN {
            return Err(DTreeCodecError::Encoding("truncated header"));
        }
        if &self.automaton[..8] != MAGIC {
            return Err(DTreeCodecError::Encoding("automaton magic"));
        }
        let version = u32::from_le_bytes(
            self.automaton[8..12]
                .try_into()
                .expect("4-byte version slice"),
        );
        if version != DTREE_AUTOMATON_VERSION {
            return Err(DTreeCodecError::UnsupportedVersion(version));
        }
        let mut header_hash = [0u8; 32];
        header_hash.copy_from_slice(&self.automaton[12..44]);
        let header_rule_count = u32::from_le_bytes(self.automaton[44..48].try_into().expect("u32"));
        let name_count =
            u32::from_le_bytes(self.automaton[48..52].try_into().expect("u32")) as usize;
        let node_count =
            u32::from_le_bytes(self.automaton[52..56].try_into().expect("u32")) as usize;
        let edge_count =
            u32::from_le_bytes(self.automaton[56..60].try_into().expect("u32")) as usize;
        let rule_entry_count = header_rule_count as usize;

        if self.source_hash != header_hash {
            return Err(DTreeCodecError::HashMismatch {
                expected: self.source_hash,
                actual: header_hash,
            });
        }
        let actual_hash = sha256(&self.automaton[ENVELOPE_LEN..]);
        if actual_hash != header_hash {
            return Err(DTreeCodecError::HashMismatch {
                expected: header_hash,
                actual: actual_hash,
            });
        }
        let payload = &self.automaton[HEADER_LEN..];
        if self.rule_count != header_rule_count {
            return Err(DTreeCodecError::RuleCountMismatch {
                header: self.rule_count,
                decoded: header_rule_count,
            });
        }
        if name_count > limits.max_names {
            return Err(DTreeInconclusive::NameLimit.into());
        }
        if node_count == 0 {
            return Err(DTreeCodecError::Encoding("empty node table"));
        }
        if node_count > limits.max_nodes {
            return Err(DTreeInconclusive::NodeLimit.into());
        }
        if edge_count > limits.max_edges {
            return Err(DTreeInconclusive::EdgeLimit.into());
        }
        if rule_entry_count > limits.max_rules {
            return Err(DTreeInconclusive::RuleLimit.into());
        }
        // In a rooted tree of N >= 1 nodes, there must be exactly N - 1 edges.
        if edge_count != node_count - 1 {
            return Err(DTreeCodecError::Encoding("tree edge count mismatch"));
        }

        let mut reader = ByteReader::new(payload);

        // 1. Names (strictly ascending canonical order, no duplicates).
        let mut names: Vec<Name> = Vec::with_capacity(name_count.min(1024));
        for _ in 0..name_count {
            meter.tick(1)?;
            let name = decode_name(&mut reader, meter)?;
            if let Some(prev) = names.last()
                && prev.cmp(&name) != Ordering::Less
            {
                return Err(DTreeCodecError::Encoding("noncanonical name table order"));
            }
            names.push(name);
        }

        // 2. Nodes (contiguous edge and rule slices covering the full tables).
        let mut nodes = Vec::with_capacity(node_count.min(1024));
        let mut expected_edge = 0usize;
        let mut expected_rule = 0usize;
        for _ in 0..node_count {
            meter.tick(1)?;
            let edge_start = reader.read_u32()? as usize;
            let edge_len = reader.read_u32()? as usize;
            let rule_start = reader.read_u32()? as usize;
            let rule_len = reader.read_u32()? as usize;
            if edge_start != expected_edge || rule_start != expected_rule {
                return Err(DTreeCodecError::Encoding("noncontiguous node slice"));
            }
            expected_edge = expected_edge
                .checked_add(edge_len)
                .ok_or(DTreeCodecError::Encoding("edge slice overflow"))?;
            expected_rule = expected_rule
                .checked_add(rule_len)
                .ok_or(DTreeCodecError::Encoding("rule slice overflow"))?;
            if expected_edge > edge_count || expected_rule > rule_entry_count {
                return Err(DTreeCodecError::Encoding("node slice out of bounds"));
            }
            nodes.push(FlatNode {
                edge_start,
                edge_len,
                rule_start,
                rule_len,
            });
        }
        if expected_edge != edge_count || expected_rule != rule_entry_count {
            return Err(DTreeCodecError::Encoding("uncovered edge or rule entries"));
        }

        // 3. Edges (strictly ascending key per node, strict tree topology: target > parent, in-degree == 1 for all non-root nodes).
        let mut edges = Vec::with_capacity(edge_count.min(1024));
        let mut seen_target = vec![false; node_count];
        seen_target[0] = true;
        for (parent_idx, node) in nodes.iter().enumerate() {
            let mut prev_key: Option<DTreeKey> = None;
            for _ in 0..node.edge_len {
                meter.tick(1)?;
                let key = decode_key(&mut reader, &names, meter)?;
                let target = reader.read_u32()? as usize;
                if target <= parent_idx || target >= node_count {
                    return Err(DTreeCodecError::Encoding("invalid edge target"));
                }
                if seen_target[target] {
                    return Err(DTreeCodecError::Encoding("duplicate edge target"));
                }
                seen_target[target] = true;
                if let Some(prev) = &prev_key
                    && prev.cmp(&key) != Ordering::Less
                {
                    return Err(DTreeCodecError::Encoding("unsorted or duplicate edge key"));
                }
                prev_key = Some(key.clone());
                edges.push(FlatEdge { key, target });
            }
        }
        if seen_target.iter().any(|seen| !seen) {
            return Err(DTreeCodecError::Encoding("unreachable node in automaton"));
        }

        // 4. Rules (valid name IDs, strictly ascending per node).
        let mut rules = Vec::with_capacity(rule_entry_count.min(1024));
        for node in &nodes {
            let mut prev_rule: Option<u32> = None;
            for _ in 0..node.rule_len {
                meter.tick(1)?;
                let rule_id = reader.read_u32()?;
                if (rule_id as usize) >= names.len() {
                    return Err(DTreeCodecError::Encoding("rule name id out of range"));
                }
                if let Some(prev) = prev_rule
                    && prev >= rule_id
                {
                    return Err(DTreeCodecError::Encoding(
                        "unsorted or duplicate rule entry",
                    ));
                }
                prev_rule = Some(rule_id);
                rules.push(rule_id);
            }
        }

        if !reader.is_eof() {
            return Err(DTreeCodecError::Encoding("trailing bytes"));
        }

        Ok(CompiledDTree {
            source_hash: header_hash,
            names,
            nodes,
            edges,
            rules,
            rule_count: header_rule_count,
        })
    }
}

struct DTreeMeter<'a> {
    limits: DTreeLimits,
    steps: u64,
    cancel: &'a mut dyn FnMut() -> bool,
}

impl<'a> DTreeMeter<'a> {
    fn new(limits: DTreeLimits, cancel: &'a mut dyn FnMut() -> bool) -> Self {
        Self {
            limits,
            steps: 0,
            cancel,
        }
    }

    fn tick(&mut self, amount: u64) -> Result<(), DTreeCodecError> {
        if (self.cancel)() {
            return Err(DTreeInconclusive::Cancelled.into());
        }
        self.steps = self.steps.saturating_add(amount);
        if self.steps > self.limits.max_steps {
            return Err(DTreeInconclusive::StepLimit.into());
        }
        Ok(())
    }

    fn check_bytes(&self, len: usize) -> Result<(), DTreeCodecError> {
        if len > self.limits.max_bytes {
            return Err(DTreeInconclusive::ByteLimit.into());
        }
        Ok(())
    }
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn is_eof(&self) -> bool {
        self.offset == self.bytes.len()
    }

    fn read_u8(&mut self) -> Result<u8, DTreeCodecError> {
        let byte = *self
            .bytes
            .get(self.offset)
            .ok_or(DTreeCodecError::Encoding("unexpected eof"))?;
        self.offset += 1;
        Ok(byte)
    }

    fn read_u32(&mut self) -> Result<u32, DTreeCodecError> {
        let slice = self.read_slice(4)?;
        Ok(u32::from_le_bytes(slice.try_into().expect("u32")))
    }

    fn read_u64(&mut self) -> Result<u64, DTreeCodecError> {
        let slice = self.read_slice(8)?;
        Ok(u64::from_le_bytes(slice.try_into().expect("u64")))
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], DTreeCodecError> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or(DTreeCodecError::Encoding("slice overflow"))?;
        let slice = self
            .bytes
            .get(self.offset..end)
            .ok_or(DTreeCodecError::Encoding("unexpected eof"))?;
        self.offset = end;
        Ok(slice)
    }
}

fn push_u8(
    out: &mut Vec<u8>,
    value: u8,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    meter.check_bytes(HEADER_LEN.saturating_add(out.len()).saturating_add(1))?;
    out.push(value);
    Ok(())
}

fn push_u32(
    out: &mut Vec<u8>,
    value: u32,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    meter.check_bytes(HEADER_LEN.saturating_add(out.len()).saturating_add(4))?;
    out.extend_from_slice(&value.to_le_bytes());
    Ok(())
}

fn push_u64(
    out: &mut Vec<u8>,
    value: u64,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    meter.check_bytes(HEADER_LEN.saturating_add(out.len()).saturating_add(8))?;
    out.extend_from_slice(&value.to_le_bytes());
    Ok(())
}

fn push_str(
    out: &mut Vec<u8>,
    value: &str,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    if value.len() > meter.limits.max_string_bytes {
        return Err(DTreeInconclusive::StringLimit.into());
    }
    let len = u32::try_from(value.len()).map_err(|_| DTreeInconclusive::StringLimit)?;
    push_u32(out, len, meter)?;
    meter.check_bytes(
        HEADER_LEN
            .saturating_add(out.len())
            .saturating_add(value.len()),
    )?;
    out.extend_from_slice(value.as_bytes());
    Ok(())
}

fn encode_name(
    out: &mut Vec<u8>,
    name: &Name,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    enum Comp {
        Str(String),
        Num(u64),
        NumOverflow(u64),
    }
    let mut parts = Vec::new();
    let mut cur = name.clone();
    while !cur.is_anonymous() {
        meter.tick(1)?;
        if parts.len() >= meter.limits.max_name_components {
            return Err(DTreeInconclusive::NameComponentLimit.into());
        }
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => parts.push(Comp::Str(s.to_owned())),
            LeafView::Num(n) => {
                if cur.component_overflowed() {
                    parts.push(Comp::NumOverflow(n));
                } else {
                    parts.push(Comp::Num(n));
                }
            }
        }
        cur = cur.parent();
    }
    parts.reverse();
    let count = u32::try_from(parts.len()).map_err(|_| DTreeInconclusive::NameComponentLimit)?;
    push_u32(out, count, meter)?;
    for part in parts {
        match part {
            Comp::Str(s) => {
                push_u8(out, NAME_TAG_STR, meter)?;
                push_str(out, &s, meter)?;
            }
            Comp::Num(n) => {
                push_u8(out, NAME_TAG_NUM, meter)?;
                push_u64(out, n, meter)?;
            }
            Comp::NumOverflow(n) => {
                push_u8(out, NAME_TAG_NUM_OVERFLOW, meter)?;
                push_u64(out, n, meter)?;
            }
        }
    }
    Ok(())
}

fn decode_name(
    reader: &mut ByteReader<'_>,
    meter: &mut DTreeMeter<'_>,
) -> Result<Name, DTreeCodecError> {
    let count = reader.read_u32()? as usize;
    if count > meter.limits.max_name_components {
        return Err(DTreeInconclusive::NameComponentLimit.into());
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        meter.tick(1)?;
        match reader.read_u8()? {
            NAME_TAG_STR => {
                let len = reader.read_u32()? as usize;
                if len > meter.limits.max_string_bytes {
                    return Err(DTreeInconclusive::StringLimit.into());
                }
                let raw = reader.read_slice(len)?;
                let text = std::str::from_utf8(raw)
                    .map_err(|_| DTreeCodecError::Encoding("invalid utf-8 in name"))?;
                name = Name::str(name, text);
            }
            NAME_TAG_NUM => {
                let value = reader.read_u64()?;
                name = Name::num(name, value);
            }
            NAME_TAG_NUM_OVERFLOW => {
                let value = reader.read_u64()?;
                name = Name::num_overflowing(name, value);
            }
            _ => return Err(DTreeCodecError::Encoding("unknown name component tag")),
        }
    }
    Ok(name)
}

fn encode_key(
    out: &mut Vec<u8>,
    key: &DTreeKey,
    name_ids: &BTreeMap<Name, u32>,
    meter: &mut DTreeMeter<'_>,
) -> Result<(), DTreeCodecError> {
    match key {
        DTreeKey::Const { name, arity } => {
            let id = *name_ids
                .get(name)
                .ok_or(DTreeCodecError::Encoding("missing key name id"))?;
            push_u8(out, KEY_TAG_CONST, meter)?;
            push_u32(out, id, meter)?;
            push_u32(out, *arity, meter)?;
        }
        DTreeKey::BVar(idx) => {
            push_u8(out, KEY_TAG_BVAR, meter)?;
            push_u32(out, *idx, meter)?;
        }
        DTreeKey::Star => {
            push_u8(out, KEY_TAG_STAR, meter)?;
        }
        DTreeKey::Literal(DTreeLiteral::Nat(n)) => {
            push_u8(out, KEY_TAG_NAT, meter)?;
            push_u64(out, *n, meter)?;
        }
        DTreeKey::Literal(DTreeLiteral::String(s)) => {
            push_u8(out, KEY_TAG_STR, meter)?;
            push_str(out, s, meter)?;
        }
    }
    Ok(())
}

fn decode_key(
    reader: &mut ByteReader<'_>,
    names: &[Name],
    meter: &mut DTreeMeter<'_>,
) -> Result<DTreeKey, DTreeCodecError> {
    match reader.read_u8()? {
        KEY_TAG_CONST => {
            let id = reader.read_u32()? as usize;
            let name = names
                .get(id)
                .ok_or(DTreeCodecError::Encoding("key name id out of range"))?
                .clone();
            let arity = reader.read_u32()?;
            Ok(DTreeKey::Const { name, arity })
        }
        KEY_TAG_BVAR => Ok(DTreeKey::BVar(reader.read_u32()?)),
        KEY_TAG_STAR => Ok(DTreeKey::Star),
        KEY_TAG_NAT => Ok(DTreeKey::Literal(DTreeLiteral::Nat(reader.read_u64()?))),
        KEY_TAG_STR => {
            let len = reader.read_u32()? as usize;
            if len > meter.limits.max_string_bytes {
                return Err(DTreeInconclusive::StringLimit.into());
            }
            let raw = reader.read_slice(len)?;
            let text = std::str::from_utf8(raw)
                .map_err(|_| DTreeCodecError::Encoding("invalid utf-8 in key literal"))?;
            Ok(DTreeKey::Literal(DTreeLiteral::String(text.to_owned())))
        }
        _ => Err(DTreeCodecError::Encoding("unknown key tag")),
    }
}

/// Pure-Rust FIPS 180-4 SHA-256 digest (zero external dependencies, `#![forbid(unsafe_code)]`).
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let compress = |state: &mut [u32; 8], block: &[u8; 64]| {
        let mut w = [0u32; 64];
        let (words, _) = block.as_chunks::<4>();
        for (i, chunk) in words.iter().enumerate() {
            w[i] = u32::from_be_bytes(*chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    };

    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        compress(&mut state, block);
    }
    let mut pad = [0u8; 128];
    pad[..rem.len()].copy_from_slice(rem);
    pad[rem.len()] = 0x80;
    let total_blocks = if rem.len() + 9 <= 64 { 1 } else { 2 };
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let len_offset = total_blocks * 64 - 8;
    pad[len_offset..len_offset + 8].copy_from_slice(&bit_len.to_be_bytes());
    for block_idx in 0..total_blocks {
        let block: &[u8; 64] = pad[block_idx * 64..(block_idx + 1) * 64]
            .try_into()
            .expect("64-byte padded block");
        compress(&mut state, block);
    }

    let mut digest = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        digest[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    digest
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SimpRule;
    use fln_core::expr::{FVarId, MVarId, NatLit};

    fn name(component: &str) -> Name {
        Name::from_components([component])
    }

    fn constant(component: &str) -> Expr {
        Expr::const_(name(component), Vec::new())
    }

    fn apply(head: Expr, args: Vec<Expr>) -> Expr {
        args.into_iter().fold(head, Expr::app)
    }

    fn nat(value: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(value)))
    }

    fn mvar(component: &str) -> Expr {
        Expr::mvar(MVarId(name(component)))
    }

    fn key_const(component: &str, arity: u32) -> DTreeKey {
        DTreeKey::Const {
            name: name(component),
            arity,
        }
    }

    fn hex(bytes: [u8; 32]) -> String {
        let mut out = String::with_capacity(64);
        for b in bytes {
            out.push_str(&format!("{b:02x}"));
        }
        out
    }

    #[test]
    fn sha256_matches_nist_fips_180_4_vectors() {
        assert_eq!(
            hex(sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex(sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn flatten_encodes_constant_headed_application_in_preorder() {
        let term = apply(constant("f"), vec![constant("g"), nat(5)]);
        assert_eq!(
            flatten(&term),
            vec![
                key_const("f", 2),
                key_const("g", 0),
                DTreeKey::Literal(DTreeLiteral::Nat(5)),
            ]
        );
    }

    #[test]
    fn flatten_maps_metavariables_and_fvars_to_star() {
        assert_eq!(flatten(&mvar("x")), vec![DTreeKey::Star]);
        assert_eq!(
            flatten(&Expr::fvar(FVarId(name("y")))),
            vec![DTreeKey::Star]
        );
        let term = apply(constant("f"), vec![mvar("x"), constant("b")]);
        assert_eq!(
            flatten(&term),
            vec![key_const("f", 2), DTreeKey::Star, key_const("b", 0)]
        );
    }

    #[test]
    fn flatten_maps_oversized_nat_literal_to_star() {
        let big = Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![1, 1])));
        assert_eq!(flatten(&big), vec![DTreeKey::Star]);
    }

    #[test]
    fn compiled_automaton_matches_live_dtree_across_all_key_shapes_and_round_trips() {
        let mut tree = DTree::new();
        let num_name = Name::num(Name::str(Name::anonymous(), "Scope"), 7);
        let overflow_name = Name::num_overflowing(Name::str(Name::anonymous(), "Big"), u64::MAX);
        tree.insert(
            &apply(constant("f"), vec![constant("a"), constant("b")]),
            name("R1"),
        );
        tree.insert(
            &apply(constant("f"), vec![mvar("x"), constant("b")]),
            name("R2"),
        );
        tree.insert(&apply(constant("f"), vec![mvar("x")]), num_name.clone());
        tree.insert(
            &apply(
                constant("g"),
                vec![
                    Expr::bvar(2).expect("bvar"),
                    Expr::lit(Literal::Str("hi".into())),
                ],
            ),
            overflow_name.clone(),
        );
        tree.insert(&nat(42), name("NatRule"));
        tree.insert(&mvar("any"), name("CatchAll"));

        let compiled = tree.compile().expect("compile succeeds");
        assert_eq!(compiled.rule_count, 6);
        assert_eq!(
            compiled.validate(DTreeLimits::default(), &mut || false),
            Ok(())
        );

        // Canonical determinism: inserting in reverse order produces byte-identical automaton & hash.
        let mut reversed = DTree::new();
        reversed.insert(&mvar("any"), name("CatchAll"));
        reversed.insert(&nat(42), name("NatRule"));
        reversed.insert(
            &apply(
                constant("g"),
                vec![
                    Expr::bvar(2).expect("bvar"),
                    Expr::lit(Literal::Str("hi".into())),
                ],
            ),
            overflow_name.clone(),
        );
        reversed.insert(&apply(constant("f"), vec![mvar("x")]), num_name.clone());
        reversed.insert(
            &apply(constant("f"), vec![mvar("x"), constant("b")]),
            name("R2"),
        );
        reversed.insert(
            &apply(constant("f"), vec![constant("a"), constant("b")]),
            name("R1"),
        );
        let compiled_rev = reversed.compile().expect("reverse compile succeeds");
        assert_eq!(compiled, compiled_rev);

        // Exact round-trip decode.
        let decoded = compiled.decode().expect("decode succeeds");
        assert_eq!(decoded, tree);

        // Direct compiled lookup matches live DTree::candidates bit-for-bit across queries.
        let queries = vec![
            apply(constant("f"), vec![constant("a"), constant("b")]),
            apply(
                constant("f"),
                vec![
                    apply(constant("h"), vec![constant("x"), constant("y")]),
                    constant("b"),
                ],
            ),
            apply(
                constant("f"),
                vec![apply(
                    constant("h"),
                    vec![constant("a"), constant("b"), constant("c")],
                )],
            ),
            apply(constant("f"), vec![constant("a"), constant("c")]),
            apply(
                constant("g"),
                vec![
                    Expr::bvar(2).expect("bvar"),
                    Expr::lit(Literal::Str("hi".into())),
                ],
            ),
            nat(42),
            nat(43),
            constant("unknown"),
        ];
        // Direct compiled lookup (both one-shot and loaded reusable matcher) matches live DTree bit-for-bit.
        let loaded = compiled.load().expect("load compiled automaton once");
        assert_eq!(loaded.source_hash(), compiled.source_hash);
        assert_eq!(loaded.rule_count(), 6);
        assert_eq!(loaded.edge_count() + 1, loaded.node_count());
        for q in &queries {
            let expected = tree.candidates(q);
            assert_eq!(
                loaded.candidates(q),
                expected,
                "loaded CompiledDTree diverged from live DTree on {q:?}"
            );
            assert_eq!(
                compiled.candidates(q).expect("direct query"),
                expected,
                "compiled automaton diverged from live DTree on {q:?}"
            );
        }
    }

    #[test]
    fn compile_from_simp_set_indexes_rules_deterministically() {
        let mut rules = BTreeMap::new();
        rules.insert(
            name("Nat.add_zero"),
            SimpRule {
                name: name("Nat.add_zero"),
                level_params: Vec::new(),
                lhs: apply(constant("Nat.add"), vec![mvar("n"), nat(0)]),
                rhs: mvar("n"),
                proof: constant("Nat.add_zero"),
                priority: 1000,
            },
        );
        let set = SimpSet { rules };
        let compiled = DTree::compile_from_simp_set(&set).expect("compile from SimpSet");
        assert_eq!(compiled.rule_count, 1);
        assert_eq!(
            compiled
                .candidates(&apply(constant("Nat.add"), vec![constant("x"), nat(0)]))
                .expect("query"),
            vec![name("Nat.add_zero")]
        );
    }

    #[test]
    fn codec_rejects_version_drift_corruption_truncation_trailing_bytes_and_limits() {
        let mut tree = DTree::new();
        tree.insert(&apply(constant("f"), vec![constant("a")]), name("R"));
        let compiled = tree.compile().expect("compile");

        // Bad magic.
        let mut bad_magic = compiled.clone();
        bad_magic.automaton[0] ^= 0xff;
        assert_eq!(
            bad_magic.decode(),
            Err(DTreeCodecError::Encoding("automaton magic"))
        );

        // Drifted version -> UnsupportedVersion.
        let mut bad_ver = compiled.clone();
        bad_ver.automaton[8..12].copy_from_slice(&2u32.to_le_bytes());
        assert_eq!(
            bad_ver.decode(),
            Err(DTreeCodecError::UnsupportedVersion(2))
        );

        // Payload bitflip -> HashMismatch.
        let mut flipped = compiled.clone();
        let last = flipped.automaton.len() - 1;
        flipped.automaton[last] ^= 0x01;
        assert!(matches!(
            flipped.decode(),
            Err(DTreeCodecError::HashMismatch { .. })
        ));

        // Header table-count bitflip -> HashMismatch.
        let mut flipped_count = compiled.clone();
        flipped_count.automaton[52] ^= 0x01;
        assert!(matches!(
            flipped_count.decode(),
            Err(DTreeCodecError::HashMismatch { .. })
        ));

        // Trailing byte with recomputed hash -> Encoding("trailing bytes").
        let mut trailing = compiled.clone();
        trailing.automaton.push(0x00);
        let new_hash = sha256(&trailing.automaton[ENVELOPE_LEN..]);
        trailing.source_hash = new_hash;
        trailing.automaton[12..44].copy_from_slice(&new_hash);
        assert_eq!(
            trailing.decode(),
            Err(DTreeCodecError::Encoding("trailing bytes"))
        );

        // Truncated header.
        let mut trunc = compiled.clone();
        trunc.automaton.truncate(16);
        assert_eq!(
            trunc.decode(),
            Err(DTreeCodecError::Encoding("truncated header"))
        );

        // Cancellation yields typed Inconclusive.
        assert_eq!(
            compiled.decode_with_limits(DTreeLimits::default(), &mut || true),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::Cancelled))
        );

        // Tight byte limit yields typed ByteLimit before allocation.
        let tiny = DTreeLimits {
            max_bytes: 16,
            ..DTreeLimits::default()
        };
        assert_eq!(
            compiled.decode_with_limits(tiny, &mut || false),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::ByteLimit))
        );

        // Cumulative step budget is shared across parse + trie assembly: a cap that
        // barely allows `load_with_limits` must still stop `decode_with_limits`.
        let mut load_min_steps = 1u64;
        while matches!(
            compiled.load_with_limits(
                DTreeLimits {
                    max_steps: load_min_steps,
                    ..DTreeLimits::default()
                },
                &mut || false,
            ),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::StepLimit))
        ) {
            load_min_steps += 1;
        }
        assert_eq!(
            compiled.decode_with_limits(
                DTreeLimits {
                    max_steps: load_min_steps,
                    ..DTreeLimits::default()
                },
                &mut || false,
            ),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::StepLimit))
        );
    }

    #[test]
    fn candidates_with_limits_meters_exponential_shared_dag_and_cancellation() {
        let mut tree = DTree::new();
        let add = constant("add");
        tree.insert(
            &apply(add.clone(), vec![mvar("x"), nat(0)]),
            name("add_zero"),
        );
        let loaded = tree.compile().expect("compile").load().expect("load");

        // Normal query matches exact candidates.
        let normal = apply(add.clone(), vec![nat(1), nat(0)]);
        assert_eq!(
            loaded
                .candidates_with_limits(&normal, DTreeLimits::default(), &mut || false)
                .expect("normal query"),
            loaded.candidates(&normal)
        );

        // 40-layer shared binary DAG has only 40 nodes in memory but 2^40
        // virtual AST nodes; metered flattening must stop with StepLimit
        // immediately rather than hanging or exhausting memory.
        let mut dag = nat(0);
        for _ in 0..40 {
            dag = apply(add.clone(), vec![dag.clone(), dag]);
        }
        assert_eq!(
            loaded.candidates_with_limits(
                &dag,
                DTreeLimits {
                    max_steps: 256,
                    ..DTreeLimits::default()
                },
                &mut || false,
            ),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::StepLimit))
        );
        assert_eq!(
            loaded.candidates_with_limits(&dag, DTreeLimits::default(), &mut || true),
            Err(DTreeCodecError::Inconclusive(DTreeInconclusive::Cancelled))
        );
    }
}
