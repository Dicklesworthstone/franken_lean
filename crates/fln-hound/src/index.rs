//! §16.1 — Incremental live-environment lexical + Loogle-style type-shape
//! structural index for Bloodhound (`fln-hound`).
//!
//! Operates 100% deterministically and offline with zero external runtime
//! dependencies (`fln-core` only), providing the standing lexical/type/graph
//! baseline guaranteed even when optional learned rerankers are absent.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::name::{LeafView, Name};

use crate::RetrievalChannel;

/// Explicit resource bounds governing Bloodhound indexing, search, synthesis,
/// and counterfactual replay (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HoundLimits {
    pub max_declarations: usize,
    pub max_expr_nodes: usize,
    pub max_synthesis_depth: usize,
    pub max_synthesis_candidates: usize,
    pub max_steps: u64,
}

impl Default for HoundLimits {
    fn default() -> Self {
        Self {
            max_declarations: 262_144,
            max_expr_nodes: 250_000,
            max_synthesis_depth: 3,
            max_synthesis_candidates: 64,
            max_steps: 2_000_000,
        }
    }
}

/// Typed non-answer reason for Bloodhound operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HoundInconclusive {
    Cancelled,
    DeclarationLimit,
    ExprNodeLimit,
    StepLimit,
}

impl fmt::Display for HoundInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::DeclarationLimit => write!(f, "declaration limit exceeded"),
            Self::ExprNodeLimit => write!(f, "expression node limit exceeded"),
            Self::StepLimit => write!(f, "step limit exceeded"),
        }
    }
}

/// Typed Bloodhound errors separating invalid query syntax from bounded
/// resource/cancellation stops (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HoundError {
    InvalidPattern(String),
    UnverifiedMinimizationInput(Name),
    Inconclusive(HoundInconclusive),
}

impl From<HoundInconclusive> for HoundError {
    fn from(value: HoundInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for HoundError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPattern(msg) => write!(f, "invalid Bloodhound type pattern: {msg}"),
            Self::UnverifiedMinimizationInput(name) => write!(
                f,
                "cannot minimize unverified candidate `{}`",
                name.to_display_string()
            ),
            Self::Inconclusive(reason) => write!(f, "bloodhound operation inconclusive: {reason}"),
        }
    }
}

/// Structural Loogle-style type-shape fingerprint extracted iteratively from a
/// declaration's statement [`Expr`] (zero recursion; stack-safe on deep terms).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeShapeFingerprint {
    /// Head constant of the conclusion after peeling outer `ForallE` binders and `App` spines.
    pub conclusion_head: Option<Name>,
    /// Number of arguments applied to `conclusion_head` in the conclusion.
    pub conclusion_arity: usize,
    /// Total number of outer `ForallE` binders.
    pub binder_count: usize,
    /// Number of `[InstImplicit]` binders (required typeclass instances).
    pub inst_binder_count: usize,
    /// Head constants of outer `ForallE` hypothesis domains.
    pub hypothesis_heads: BTreeSet<Name>,
    /// All constant names occurring anywhere in the statement.
    pub all_constants: BTreeSet<Name>,
    /// Exact structural node count of the statement.
    pub expr_node_count: usize,
}

impl TypeShapeFingerprint {
    /// Extract a [`TypeShapeFingerprint`] iteratively under `max_expr_nodes`.
    pub fn extract(expr: &Expr, max_expr_nodes: usize) -> Result<Self, HoundError> {
        let mut cur = expr;
        let mut binder_count = 0usize;
        let mut inst_binder_count = 0usize;
        let mut hypothesis_heads = BTreeSet::new();
        let mut steps = 0usize;

        // Peel outer `MData` wrappers and `ForallE` binders iteratively.
        loop {
            steps = steps.saturating_add(1);
            if steps > max_expr_nodes {
                return Err(HoundInconclusive::ExprNodeLimit.into());
            }
            match cur.node() {
                ExprNode::MData { expr: inner, .. } => {
                    cur = inner;
                }
                ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => {
                    binder_count += 1;
                    if *binder_info == BinderInfo::InstImplicit {
                        inst_binder_count += 1;
                    }
                    if let Some((head, _)) = app_head_const(binder_type, max_expr_nodes)? {
                        hypothesis_heads.insert(head);
                    }
                    cur = body;
                }
                _ => break,
            }
        }

        let (conclusion_head, conclusion_arity) = match app_head_const(cur, max_expr_nodes)? {
            Some((h, arity)) => (Some(h), arity),
            None => (None, 0),
        };

        // Full iterative traversal collecting all constant names and total node count.
        let mut all_constants = BTreeSet::new();
        let mut stack: Vec<&Expr> = vec![expr];
        let mut expr_node_count = 0usize;
        while let Some(node_expr) = stack.pop() {
            expr_node_count = expr_node_count.saturating_add(1);
            if expr_node_count > max_expr_nodes {
                return Err(HoundInconclusive::ExprNodeLimit.into());
            }
            match node_expr.node() {
                ExprNode::Const { name, .. } => {
                    all_constants.insert(name.clone());
                }
                ExprNode::App { f, a } => {
                    stack.push(a);
                    stack.push(f);
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push(body);
                    stack.push(binder_type);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    stack.push(body);
                    stack.push(value);
                    stack.push(type_);
                }
                ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                    stack.push(inner);
                }
                ExprNode::BVar { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Lit { .. } => {}
            }
        }

        Ok(Self {
            conclusion_head,
            conclusion_arity,
            binder_count,
            inst_binder_count,
            hypothesis_heads,
            all_constants,
            expr_node_count,
        })
    }
}

/// Extract `(head_const, arg_count)` by iteratively peeling `ExprNode::App` and `MData`.
pub(crate) fn app_head_const(
    expr: &Expr,
    max_steps: usize,
) -> Result<Option<(Name, usize)>, HoundError> {
    let mut cur = expr;
    let mut arity = 0usize;
    let mut steps = 0usize;
    loop {
        steps = steps.saturating_add(1);
        if steps > max_steps {
            return Err(HoundInconclusive::ExprNodeLimit.into());
        }
        match cur.node() {
            ExprNode::App { f, .. } => {
                arity += 1;
                cur = f;
            }
            ExprNode::MData { expr: inner, .. } => {
                cur = inner;
            }
            ExprNode::Const { name, .. } => return Ok(Some((name.clone(), arity))),
            _ => return Ok(None),
        }
    }
}

/// Parsed Loogle-style structural type-shape pattern (§16.1).
///
/// Supported compact syntax:
/// - `Head` (matches conclusion head OR any constant occurrence)
/// - `Hyp1, Hyp2 |- Concl` or `Hyp1 -> Concl` (matches hypothesis heads & conclusion head)
/// - `simp:Head` or `inst:Head` (filters to `@[simp]` or `@[instance]` declarations)
/// - `_` wildcard in hypothesis or conclusion position
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedTypePattern {
    pub required_hyp_heads: Vec<String>,
    pub conclusion_head: Option<String>,
    pub required_constants: Vec<String>,
    pub require_simp: bool,
    pub require_instance: bool,
}

impl ParsedTypePattern {
    pub fn parse(raw: &str) -> Result<Self, HoundError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(HoundError::InvalidPattern("empty pattern".to_owned()));
        }
        let mut require_simp = false;
        let mut require_instance = false;
        let body = if let Some(rest) = trimmed.strip_prefix("simp:") {
            require_simp = true;
            rest.trim()
        } else if let Some(rest) = trimmed.strip_prefix("inst:") {
            require_instance = true;
            rest.trim()
        } else {
            trimmed
        };
        if body.is_empty() {
            return Err(HoundError::InvalidPattern(
                "missing pattern body after prefix".to_owned(),
            ));
        }

        let mut required_hyp_heads = Vec::new();
        let mut required_constants = Vec::new();
        let conclusion_head;

        if let Some((lhs, rhs)) = body.split_once("|-") {
            for part in lhs.split(',') {
                let p = part.trim();
                if !p.is_empty() && p != "_" {
                    required_hyp_heads.push(p.to_owned());
                    required_constants.push(p.to_owned());
                }
            }
            let r = rhs.trim();
            conclusion_head = if r.is_empty() || r == "_" {
                None
            } else {
                required_constants.push(r.to_owned());
                Some(r.to_owned())
            };
        } else if body.contains("->") {
            let parts: Vec<&str> = body.split("->").map(str::trim).collect();
            for &hyp in &parts[..parts.len() - 1] {
                if !hyp.is_empty() && hyp != "_" {
                    required_hyp_heads.push(hyp.to_owned());
                    required_constants.push(hyp.to_owned());
                }
            }
            let last = parts[parts.len() - 1];
            conclusion_head = if last.is_empty() || last == "_" {
                None
            } else {
                required_constants.push(last.to_owned());
                Some(last.to_owned())
            };
        } else {
            // Bare constant query (e.g. `Nat.add` or `simp:Nat.add`): matches any
            // declaration mentioning the constant anywhere in its statement (with
            // a ranking bonus when it is also the conclusion head). Use `_ -> Head`
            // or `|- Head` to pin the conclusion head strictly.
            conclusion_head = None;
            if body != "_" {
                required_constants.push(body.to_owned());
            }
        }

        Ok(Self {
            required_hyp_heads,
            conclusion_head,
            required_constants,
            require_simp,
            require_instance,
        })
    }
}

/// Complete live-environment declaration metadata indexed incrementally at
/// Ledger commit (§16.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexedDeclaration {
    pub name: Name,
    pub statement: Expr,
    pub docstring: Option<String>,
    pub required_imports: Vec<Name>,
    pub required_instances: Vec<Name>,
    pub is_simp: bool,
    pub is_instance: bool,
    pub prior_use_count: u64,
    /// Fragility signal count from Palimpsest (§15.3c / §16.1).
    pub fragility_score: u64,
    pub uses_private_api: bool,
    /// Logical root at which this entry was indexed (detects stale index views).
    pub logical_root: [u8; 32],
}

/// Internal stored entry pairing declaration data with its precomputed
/// [`TypeShapeFingerprint`] and normalized token sets.
#[derive(Debug, Clone)]
pub(crate) struct IndexEntry {
    pub decl: IndexedDeclaration,
    pub fingerprint: TypeShapeFingerprint,
    pub name_tokens: BTreeSet<String>,
    pub doc_tokens: BTreeSet<String>,
}

/// Deterministic incremental lexical + structural type-shape index (§16.1).
#[derive(Debug, Clone, Default)]
pub struct BloodhoundIndex {
    pub(crate) entries: BTreeMap<Name, IndexEntry>,
    pub(crate) name_inverted: BTreeMap<String, BTreeSet<Name>>,
    pub(crate) doc_inverted: BTreeMap<String, BTreeSet<Name>>,
    pub(crate) head_inverted: BTreeMap<Name, BTreeSet<Name>>,
    pub(crate) const_inverted: BTreeMap<Name, BTreeSet<Name>>,
    pub(crate) simp_set: BTreeSet<Name>,
    pub(crate) instance_set: BTreeSet<Name>,
    /// Live worst-case optimal Leapfrog Triejoin structural index (Veldhuizen 2014).
    pub(crate) leapfrog: crate::leapfrog::LoogleLeapfrogIndex,
    pub(crate) index_logical_root: [u8; 32],
}

impl BloodhoundIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn index_logical_root(&self) -> [u8; 32] {
        self.index_logical_root
    }

    pub fn set_index_logical_root(&mut self, logical_root: [u8; 32]) {
        self.index_logical_root = logical_root;
    }

    pub fn get(&self, name: &Name) -> Option<&IndexedDeclaration> {
        self.entries.get(name).map(|e| &e.decl)
    }

    pub fn fingerprint(&self, name: &Name) -> Option<&TypeShapeFingerprint> {
        self.entries.get(name).map(|e| &e.fingerprint)
    }

    /// Borrow the live worst-case optimal Loogle Leapfrog Triejoin index.
    pub fn leapfrog_index(&self) -> &crate::leapfrog::LoogleLeapfrogIndex {
        &self.leapfrog
    }

    /// Incrementally insert or update a single declaration at Ledger commit.
    pub fn upsert(
        &mut self,
        decl: IndexedDeclaration,
        limits: HoundLimits,
    ) -> Result<(), HoundError> {
        if !self.entries.contains_key(&decl.name) && self.entries.len() >= limits.max_declarations {
            return Err(HoundInconclusive::DeclarationLimit.into());
        }
        // Extract fingerprint BEFORE mutating existing inverted entries (atomic on error).
        let fingerprint = TypeShapeFingerprint::extract(&decl.statement, limits.max_expr_nodes)?;
        let name_tokens = tokenize_name(&decl.name);
        let doc_tokens = decl
            .docstring
            .as_deref()
            .map(tokenize_text)
            .unwrap_or_default();

        // Remove stale inverted postings if overwriting an existing declaration.
        self.remove(&decl.name);

        for tok in &name_tokens {
            self.name_inverted
                .entry(tok.clone())
                .or_default()
                .insert(decl.name.clone());
        }
        for tok in &doc_tokens {
            self.doc_inverted
                .entry(tok.clone())
                .or_default()
                .insert(decl.name.clone());
        }
        if let Some(ref head) = fingerprint.conclusion_head {
            self.head_inverted
                .entry(head.clone())
                .or_default()
                .insert(decl.name.clone());
        }
        for c in &fingerprint.all_constants {
            self.const_inverted
                .entry(c.clone())
                .or_default()
                .insert(decl.name.clone());
        }
        if decl.is_simp {
            self.simp_set.insert(decl.name.clone());
        }
        if decl.is_instance {
            self.instance_set.insert(decl.name.clone());
        }
        self.leapfrog.insert(decl.name.clone(), &decl.statement);

        self.index_logical_root = decl.logical_root;
        let key = decl.name.clone();
        self.entries.insert(
            key,
            IndexEntry {
                decl,
                fingerprint,
                name_tokens,
                doc_tokens,
            },
        );
        Ok(())
    }

    /// Incrementally remove a declaration and clean up all empty inverted lists.
    pub fn remove(&mut self, name: &Name) -> bool {
        let Some(old) = self.entries.remove(name) else {
            return false;
        };
        for tok in &old.name_tokens {
            remove_from_posting(&mut self.name_inverted, tok, name);
        }
        for tok in &old.doc_tokens {
            remove_from_posting(&mut self.doc_inverted, tok, name);
        }
        if let Some(ref head) = old.fingerprint.conclusion_head {
            remove_from_posting(&mut self.head_inverted, head, name);
        }
        for c in &old.fingerprint.all_constants {
            remove_from_posting(&mut self.const_inverted, c, name);
        }
        self.simp_set.remove(name);
        self.instance_set.remove(name);
        self.leapfrog.remove(name);
        true
    }
}

fn remove_from_posting<K: Ord>(map: &mut BTreeMap<K, BTreeSet<Name>>, key: &K, name: &Name) {
    let remove_key = if let Some(set) = map.get_mut(key) {
        set.remove(name);
        set.is_empty()
    } else {
        false
    };
    if remove_key {
        map.remove(key);
    }
}

/// Split a Lean `Name` into lowercase identifier tokens across `.`, `_`, and camelCase.
pub(crate) fn tokenize_name(name: &Name) -> BTreeSet<String> {
    let mut tokens = BTreeSet::new();
    let full = name.to_display_string().to_ascii_lowercase();
    if !full.is_empty() {
        tokens.insert(full);
    }
    let mut cur = name.clone();
    while !cur.is_anonymous() {
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => {
                tokens.extend(tokenize_text(s));
            }
            LeafView::Num(n) => {
                tokens.insert(n.to_string());
            }
        }
        cur = cur.parent();
    }
    tokens
}

/// Split free text / identifiers into normalized lowercase tokens (handling
/// camelCase boundaries, Unicode math/Greek identifiers, underscores, dots,
/// and punctuation deterministically).
pub(crate) fn tokenize_text(input: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut cur = String::new();
    let mut prev_is_lower = false;

    for ch in input.chars() {
        if ch.is_alphanumeric() {
            let is_upper = ch.is_uppercase();
            if is_upper && prev_is_lower && !cur.is_empty() {
                out.insert(cur.to_lowercase());
                cur.clear();
            }
            cur.push(ch);
            prev_is_lower = ch.is_lowercase();
        } else {
            if !cur.is_empty() {
                out.insert(cur.to_lowercase());
                cur.clear();
            }
            prev_is_lower = false;
        }
    }
    if !cur.is_empty() {
        out.insert(cur.to_lowercase());
    }
    out
}

/// Check whether a candidate `Name` matches a short or fully-qualified pattern
/// token (e.g., `"add_comm"` matches `Nat.add_comm`, and `"Nat.add_comm"` matches `Nat.add_comm`).
pub(crate) fn name_matches_pattern_token(name: &Name, pattern: &str) -> bool {
    let full = name.to_display_string();
    if full.eq_ignore_ascii_case(pattern) {
        return true;
    }
    if let Some(tail) = full.rsplit('.').next()
        && tail.eq_ignore_ascii_case(pattern)
    {
        return true;
    }
    if let Some(prefix_len) = full.len().checked_sub(pattern.len())
        && prefix_len > 0
        && full.as_bytes()[prefix_len - 1] == b'.'
        && full[prefix_len..].eq_ignore_ascii_case(pattern)
    {
        return true;
    }
    false
}

pub(crate) fn push_channel(channels: &mut Vec<RetrievalChannel>, ch: RetrievalChannel) {
    if !channels.contains(&ch) {
        channels.push(ch);
    }
}
