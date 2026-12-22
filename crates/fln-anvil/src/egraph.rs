//! §12.3 — Native e-graph congruence-closure & equality-saturation lane.
//!
//! Anvil's e-graph lane is an **untrusted accelerator** governed by FL-INV-06:
//! equality saturation produces a compact, self-contained, versioned
//! [`certificate::EGraphCertificate`] which is independently replayed by
//! [`certificate::check`] and lowered by [`proof::synthesize_proof`] into pure
//! `Init.Prelude` Lean `Expr` proof terms (`Eq.refl`, `Eq.symm`, `Eq.trans`,
//! `congrArg`, `congr`) that must cross Crucible K1 and `fln-checker` before
//! anything enters the environment.
//!
//! Determinism (FL-INV-01): every map, worklist, class iteration, e-match order,
//! and union representative choice uses canonical `BTreeMap`/`BTreeSet`/`Ord`
//! ordering — zero hash-map iteration nondeterminism.
//!
//! Resource/cancellation discipline (FL-INV-07): every saturation step,
//! e-match, rebuild, proof-forest walk, and certificate emission polls
//! cancellation and enforces explicit bounds, yielding typed
//! [`EGraphInconclusive`] rather than panicking or misreporting unsatisfiability.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::expr::Expr;
use fln_core::name::Name;

pub mod certificate;
pub mod proof;
pub mod slotted_colored;

#[cfg(test)]
mod tests;

pub use certificate::{
    EGRAPH_CERTIFICATE_VERSION, EGraphCertTerm, EGraphCertificate, EGraphCertificateError,
    EGraphStep, check_certificate, check_certificate_with_cancel, decode_certificate,
    encode_certificate,
};
pub use proof::{
    EGraphProofError, SymbolSignature, SynthesizedEGraphProof, TypedExpr, synthesize_proof,
};
pub use slotted_colored::{
    AppliedClass, ColorId, ColoredEqualityProof, ColoredProofError, ColoredProofStep, SlotId,
    SlottedClassId, SlottedColoredEGraph, SlottedENode, canonicalize_slotted_node,
};

/// An opaque e-class identifier within an e-graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EClassId(pub u32);

impl fmt::Display for EClassId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "e{}", self.0)
    }
}

/// An e-node: a term head with children represented as e-class IDs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ENode {
    /// The head symbol.
    pub head: Name,
    /// Children, each an e-class.
    pub children: Vec<EClassId>,
}

/// A recorded rewrite step for proof extraction from the e-graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteJustification {
    /// The rule that fired.
    pub rule: Name,
    /// Source e-class.
    pub from: EClassId,
    /// Target e-class.
    pub to: EClassId,
}

/// Configuration for e-graph saturation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EGraphConfig {
    /// Maximum number of saturation iterations.
    pub max_iterations: u32,
    /// Maximum number of e-nodes before stopping.
    pub max_enodes: u32,
}

impl Default for EGraphConfig {
    fn default() -> Self {
        Self {
            max_iterations: 100,
            max_enodes: 100_000,
        }
    }
}

/// Outcome of e-graph saturation (summary view).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EGraphOutcome {
    /// Found a proof path between two expressions.
    ProofFound {
        justifications: Vec<RewriteJustification>,
    },
    /// Saturated without finding a connection.
    Saturated { iterations: u32, enodes: u32 },
    /// Resource limit reached.
    Inconclusive { iterations: u32, enodes: u32 },
}

/// A first-order pattern used in e-graph rewrite rules.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Pattern {
    /// Pattern variable index in `0..rule.var_count`.
    Var(u32),
    /// Function/constant application `head(args...)`.
    App { head: Name, args: Vec<Pattern> },
}

impl Pattern {
    /// Construct a zero-argument constant pattern.
    pub fn constant(head: Name) -> Self {
        Self::App {
            head,
            args: Vec::new(),
        }
    }

    /// Construct an application pattern.
    pub fn app(head: Name, args: Vec<Pattern>) -> Self {
        Self::App { head, args }
    }

    /// Convert a ground term into a variable-free pattern (iteratively).
    pub fn from_ground(term: &GroundTerm) -> Self {
        enum Task<'a> {
            Visit(&'a GroundTerm),
            Build(Name, usize),
        }
        let mut stack = vec![Task::Visit(term)];
        let mut out: Vec<Pattern> = Vec::new();
        while let Some(task) = stack.pop() {
            match task {
                Task::Visit(node) => {
                    stack.push(Task::Build(node.head.clone(), node.args.len()));
                    for arg in node.args.iter().rev() {
                        stack.push(Task::Visit(arg));
                    }
                }
                Task::Build(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    out.push(Pattern::App { head, args });
                }
            }
        }
        out.pop().expect("non-empty ground conversion")
    }
}

/// A concrete first-order ground term interned into an e-graph or certificate.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GroundTerm {
    pub head: Name,
    pub args: Vec<GroundTerm>,
}

impl GroundTerm {
    /// Construct a zero-argument constant/atom ground term.
    pub fn atom(head: Name) -> Self {
        Self {
            head,
            args: Vec::new(),
        }
    }

    /// Construct a compound ground term `head(args...)`.
    pub fn app(head: Name, args: Vec<GroundTerm>) -> Self {
        Self { head, args }
    }
}

/// A quantified (or ground, when `var_count == 0`) equational rewrite rule.
///
/// The canonical rule direction proves `lhs[subst] = rhs[subst]`. When
/// `bidirectional` is `true`, e-matching searches in both directions (`lhs -> rhs`
/// and `rhs -> lhs`), while emitted [`EGraphStep::Rule`] steps always apply
/// `lhs = rhs` and use [`EGraphStep::Symm`] for reverse steps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EGraphRule {
    /// Fully qualified lemma/hypothesis name.
    pub name: Name,
    /// Number of pattern variables `0..var_count` passed in order to `proof_head`.
    pub var_count: u32,
    /// Left-hand side pattern.
    pub lhs: Pattern,
    /// Right-hand side pattern.
    pub rhs: Pattern,
    /// Optional Lean `Expr` head proving `∀ v_0 ... v_{k-1}, lhs = rhs`.
    pub proof_head: Option<Expr>,
    /// Whether e-matching may also fire `rhs -> lhs`.
    pub bidirectional: bool,
}

impl EGraphRule {
    /// Construct a ground bidirectional equality hypothesis `lhs = rhs`.
    pub fn ground(name: Name, lhs: GroundTerm, rhs: GroundTerm, proof: Option<Expr>) -> Self {
        Self {
            name,
            var_count: 0,
            lhs: Pattern::from_ground(&lhs),
            rhs: Pattern::from_ground(&rhs),
            proof_head: proof,
            bidirectional: true,
        }
    }
}

/// Resource limits for e-graph saturation, certificate verification, codec,
/// and proof-term synthesis (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EGraphLimits {
    pub max_iterations: u32,
    pub max_enodes: u32,
    pub max_terms: usize,
    pub max_steps: u64,
    pub max_matches_per_iter: usize,
    pub max_cert_steps: usize,
    pub max_cert_bytes: usize,
    pub max_depth: usize,
    pub max_arity: usize,
    pub max_name_components: usize,
    pub max_string_bytes: usize,
}

impl Default for EGraphLimits {
    fn default() -> Self {
        Self {
            max_iterations: 64,
            max_enodes: 50_000,
            max_terms: 100_000,
            max_steps: 5_000_000,
            max_matches_per_iter: 10_000,
            max_cert_steps: 100_000,
            max_cert_bytes: 16 * 1024 * 1024,
            max_depth: 512,
            max_arity: 64,
            max_name_components: 256,
            max_string_bytes: 64 * 1024,
        }
    }
}

impl From<EGraphConfig> for EGraphLimits {
    fn from(config: EGraphConfig) -> Self {
        Self {
            max_iterations: config.max_iterations,
            max_enodes: config.max_enodes,
            ..Self::default()
        }
    }
}

/// Typed non-answer reason when saturation, certificate replay, codec, or proof
/// synthesis exceeds a budget or observes cancellation (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EGraphInconclusive {
    Cancelled,
    IterationLimit,
    ENodeLimit,
    TermLimit,
    StepLimit,
    MatchLimit,
    CertStepLimit,
    ByteLimit,
    DepthLimit,
    ArityLimit,
    NameComponentLimit,
    StringLimit,
}

/// Full result of [`prove_equality`] / [`prove_equality_with_cancel`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EGraphProveOutcome {
    /// Proved `lhs = rhs` with an independently checkable certificate.
    Proved {
        certificate: EGraphCertificate,
        justifications: Vec<RewriteJustification>,
        iterations: u32,
        enodes: u32,
    },
    /// E-graph reached a fixpoint without equating `lhs` and `rhs`.
    Saturated { iterations: u32, enodes: u32 },
    /// Stopped on resource limit or cancellation before deciding.
    Inconclusive {
        reason: EGraphInconclusive,
        iterations: u32,
        enodes: u32,
    },
}

impl EGraphProveOutcome {
    /// Project into the concise [`EGraphOutcome`] summary.
    pub fn to_outcome(&self) -> EGraphOutcome {
        match self {
            Self::Proved { justifications, .. } => EGraphOutcome::ProofFound {
                justifications: justifications.clone(),
            },
            Self::Saturated { iterations, enodes } => EGraphOutcome::Saturated {
                iterations: *iterations,
                enodes: *enodes,
            },
            Self::Inconclusive {
                iterations, enodes, ..
            } => EGraphOutcome::Inconclusive {
                iterations: *iterations,
                enodes: *enodes,
            },
        }
    }
}

/// Prove `lhs = rhs` under `rules` via equality saturation under default limits.
pub fn prove_equality(
    rules: &[EGraphRule],
    lhs: &GroundTerm,
    rhs: &GroundTerm,
) -> EGraphProveOutcome {
    prove_equality_with_cancel(rules, lhs, rhs, EGraphLimits::default(), &mut || false)
}

/// Prove `lhs = rhs` under `rules` via equality saturation with explicit
/// [`EGraphLimits`] and cancellation callback.
pub fn prove_equality_with_cancel(
    rules: &[EGraphRule],
    lhs: &GroundTerm,
    rhs: &GroundTerm,
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> EGraphProveOutcome {
    let mut meter = EGraphMeter::new(limits, cancel);
    let mut graph = EGraphState::new();

    let (lhs_id, rhs_id) = match (
        graph.add_ground_term(lhs, &mut meter),
        graph.add_ground_term(rhs, &mut meter),
    ) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(reason), _) | (_, Err(reason)) => {
            return EGraphProveOutcome::Inconclusive {
                reason,
                iterations: 0,
                enodes: graph.enode_count(),
            };
        }
    };

    if let Err(reason) = graph.rebuild(&mut meter) {
        return EGraphProveOutcome::Inconclusive {
            reason,
            iterations: 0,
            enodes: graph.enode_count(),
        };
    }

    if graph.find_term(lhs_id) == graph.find_term(rhs_id) {
        return match graph.extract_certificate(lhs_id, rhs_id, rules, &mut meter) {
            Ok((certificate, justifications)) => EGraphProveOutcome::Proved {
                certificate,
                justifications,
                iterations: 0,
                enodes: graph.enode_count(),
            },
            Err(reason) => EGraphProveOutcome::Inconclusive {
                reason,
                iterations: 0,
                enodes: graph.enode_count(),
            },
        };
    }

    // Precompute rule eligibility per direction: every RHS variable must appear in LHS
    // (forward), and every LHS variable must appear in RHS (reverse when bidirectional).
    let mut eligible_rules: Vec<EligibleRule> = Vec::new();
    for (idx, rule) in rules.iter().enumerate() {
        if let Err(reason) = meter.tick(1) {
            return EGraphProveOutcome::Inconclusive {
                reason,
                iterations: 0,
                enodes: graph.enode_count(),
            };
        }
        let Ok(rule_index) = u32::try_from(idx) else {
            return EGraphProveOutcome::Inconclusive {
                reason: EGraphInconclusive::StepLimit,
                iterations: 0,
                enodes: graph.enode_count(),
            };
        };
        let lhs_vars = match pattern_vars(&rule.lhs, rule.var_count, &mut meter) {
            Ok(Some(vars)) => vars,
            Ok(None) => continue,
            Err(reason) => {
                return EGraphProveOutcome::Inconclusive {
                    reason,
                    iterations: 0,
                    enodes: graph.enode_count(),
                };
            }
        };
        let rhs_vars = match pattern_vars(&rule.rhs, rule.var_count, &mut meter) {
            Ok(Some(vars)) => vars,
            Ok(None) => continue,
            Err(reason) => {
                return EGraphProveOutcome::Inconclusive {
                    reason,
                    iterations: 0,
                    enodes: graph.enode_count(),
                };
            }
        };
        let forward_ok = lhs_vars.len() == rule.var_count as usize && rhs_vars.is_subset(&lhs_vars);
        let reverse_ok = rule.bidirectional
            && rhs_vars.len() == rule.var_count as usize
            && lhs_vars.is_subset(&rhs_vars);
        if forward_ok || reverse_ok {
            eligible_rules.push(EligibleRule {
                rule_index,
                forward_ok,
                reverse_ok,
            });
        }
    }

    // Ground rules (`var_count == 0`) apply immediately before iterative e-matching so
    // pure congruence-closure problems solve in iteration 1 even if one side of a
    // ground hypothesis was not yet in the initial query terms.
    let mut ground_changed = false;
    for eligible in &eligible_rules {
        let rule = &rules[eligible.rule_index as usize];
        if rule.var_count == 0 {
            let applied = match graph.apply_rule_match(eligible.rule_index, rule, &[], &mut meter) {
                Ok(changed) => changed,
                Err(reason) => {
                    return EGraphProveOutcome::Inconclusive {
                        reason,
                        iterations: 0,
                        enodes: graph.enode_count(),
                    };
                }
            };
            ground_changed |= applied;
        }
    }
    if ground_changed {
        if let Err(reason) = graph.rebuild(&mut meter) {
            return EGraphProveOutcome::Inconclusive {
                reason,
                iterations: 0,
                enodes: graph.enode_count(),
            };
        }
        if graph.find_term(lhs_id) == graph.find_term(rhs_id) {
            return match graph.extract_certificate(lhs_id, rhs_id, rules, &mut meter) {
                Ok((certificate, justifications)) => EGraphProveOutcome::Proved {
                    certificate,
                    justifications,
                    iterations: 1,
                    enodes: graph.enode_count(),
                },
                Err(reason) => EGraphProveOutcome::Inconclusive {
                    reason,
                    iterations: 1,
                    enodes: graph.enode_count(),
                },
            };
        }
    }

    for iter in 0..limits.max_iterations {
        if let Err(reason) = meter.tick(1) {
            return EGraphProveOutcome::Inconclusive {
                reason,
                iterations: iter,
                enodes: graph.enode_count(),
            };
        }
        let class_ids: Vec<EClassId> = graph.classes.keys().copied().collect();
        let mut pending_matches: Vec<(u32, Vec<TermId>)> = Vec::new();

        for eligible in &eligible_rules {
            let rule = &rules[eligible.rule_index as usize];
            if rule.var_count == 0 {
                continue;
            }
            if eligible.forward_ok {
                for &cid in &class_ids {
                    match graph.ematch(&rule.lhs, cid, rule.var_count, &mut meter) {
                        Ok(substs) => {
                            for subst in substs {
                                if pending_matches.len() >= limits.max_matches_per_iter {
                                    return EGraphProveOutcome::Inconclusive {
                                        reason: EGraphInconclusive::MatchLimit,
                                        iterations: iter + 1,
                                        enodes: graph.enode_count(),
                                    };
                                }
                                pending_matches.push((eligible.rule_index, subst));
                            }
                        }
                        Err(reason) => {
                            return EGraphProveOutcome::Inconclusive {
                                reason,
                                iterations: iter + 1,
                                enodes: graph.enode_count(),
                            };
                        }
                    }
                }
            }
            if eligible.reverse_ok {
                for &cid in &class_ids {
                    match graph.ematch(&rule.rhs, cid, rule.var_count, &mut meter) {
                        Ok(substs) => {
                            for subst in substs {
                                if pending_matches.len() >= limits.max_matches_per_iter {
                                    return EGraphProveOutcome::Inconclusive {
                                        reason: EGraphInconclusive::MatchLimit,
                                        iterations: iter + 1,
                                        enodes: graph.enode_count(),
                                    };
                                }
                                pending_matches.push((eligible.rule_index, subst));
                            }
                        }
                        Err(reason) => {
                            return EGraphProveOutcome::Inconclusive {
                                reason,
                                iterations: iter + 1,
                                enodes: graph.enode_count(),
                            };
                        }
                    }
                }
            }
        }

        // Deduplicate pending rule applications deterministically before applying.
        pending_matches.sort();
        pending_matches.dedup();

        let mut changed = false;
        for (rule_index, subst) in pending_matches {
            let rule = &rules[rule_index as usize];
            match graph.apply_rule_match(rule_index, rule, &subst, &mut meter) {
                Ok(c) => changed |= c,
                Err(reason) => {
                    return EGraphProveOutcome::Inconclusive {
                        reason,
                        iterations: iter + 1,
                        enodes: graph.enode_count(),
                    };
                }
            }
        }

        if let Err(reason) = graph.rebuild(&mut meter) {
            return EGraphProveOutcome::Inconclusive {
                reason,
                iterations: iter + 1,
                enodes: graph.enode_count(),
            };
        }

        if graph.find_term(lhs_id) == graph.find_term(rhs_id) {
            return match graph.extract_certificate(lhs_id, rhs_id, rules, &mut meter) {
                Ok((certificate, justifications)) => EGraphProveOutcome::Proved {
                    certificate,
                    justifications,
                    iterations: iter + 1,
                    enodes: graph.enode_count(),
                },
                Err(reason) => EGraphProveOutcome::Inconclusive {
                    reason,
                    iterations: iter + 1,
                    enodes: graph.enode_count(),
                },
            };
        }

        if !changed {
            return EGraphProveOutcome::Saturated {
                iterations: iter + 1,
                enodes: graph.enode_count(),
            };
        }
    }

    EGraphProveOutcome::Inconclusive {
        reason: EGraphInconclusive::IterationLimit,
        iterations: limits.max_iterations,
        enodes: graph.enode_count(),
    }
}

#[derive(Debug, Clone, Copy)]
struct EligibleRule {
    rule_index: u32,
    forward_ok: bool,
    reverse_ok: bool,
}

fn pattern_vars(
    pattern: &Pattern,
    var_count: u32,
    meter: &mut EGraphMeter<'_>,
) -> Result<Option<BTreeSet<u32>>, EGraphInconclusive> {
    let mut vars = BTreeSet::new();
    let mut stack = vec![(pattern, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        meter.tick(1)?;
        meter.check_depth(depth)?;
        match node {
            Pattern::Var(v) => {
                if *v >= var_count {
                    return Ok(None);
                }
                vars.insert(*v);
            }
            Pattern::App { head: _, args } => {
                meter.check_arity(args.len())?;
                for arg in args {
                    stack.push((arg, depth + 1));
                }
            }
        }
    }
    Ok(Some(vars))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct TermId(u32);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct TermNode {
    head: Name,
    args: Vec<TermId>,
}

#[derive(Debug, Clone)]
enum ProofReason {
    Rule {
        rule_index: u32,
        substitution: Vec<TermId>,
    },
    Congruence,
}

#[derive(Debug, Clone)]
struct ProofEdge {
    target: TermId,
    reason: ProofReason,
    /// `true` iff traversing `owner -> target` follows the rule's forward (`lhs -> rhs`) direction.
    forward: bool,
    /// Strictly increasing timestamp; every Congruence sub-explanation only traverses edges `< merge_seq`.
    merge_seq: u64,
}

#[derive(Debug, Clone)]
struct EClassData {
    /// Canonical e-nodes paired with one concrete `TermId` witnessing each e-node.
    nodes: BTreeMap<ENode, TermId>,
    /// Parent `TermId` entries whose children include this e-class.
    parents: Vec<TermId>,
    /// Representative concrete term chosen deterministically by `(ast_size, term_id)`.
    rep_term: TermId,
    rep_size: u64,
}

pub(crate) struct EGraphMeter<'a> {
    pub(crate) limits: EGraphLimits,
    steps: u64,
    cancel: &'a mut dyn FnMut() -> bool,
}

impl<'a> EGraphMeter<'a> {
    pub(crate) fn new(limits: EGraphLimits, cancel: &'a mut dyn FnMut() -> bool) -> Self {
        Self {
            limits,
            steps: 0,
            cancel,
        }
    }

    pub(crate) fn tick(&mut self, amount: u64) -> Result<(), EGraphInconclusive> {
        if (self.cancel)() {
            return Err(EGraphInconclusive::Cancelled);
        }
        self.steps = self.steps.saturating_add(amount);
        if self.steps > self.limits.max_steps {
            return Err(EGraphInconclusive::StepLimit);
        }
        Ok(())
    }

    pub(crate) fn check_depth(&self, depth: usize) -> Result<(), EGraphInconclusive> {
        if depth > self.limits.max_depth {
            return Err(EGraphInconclusive::DepthLimit);
        }
        Ok(())
    }

    pub(crate) fn check_arity(&self, arity: usize) -> Result<(), EGraphInconclusive> {
        if arity > self.limits.max_arity {
            return Err(EGraphInconclusive::ArityLimit);
        }
        Ok(())
    }
}

struct EGraphState {
    terms: Vec<TermNode>,
    term_sizes: Vec<u64>,
    /// Current canonical `ENode` last registered for each `TermId` (keeps `hashcons`
    /// and `EClassData::nodes` free of stale keys across cascading child merges).
    term_enode: Vec<ENode>,
    term_intern: BTreeMap<TermNode, TermId>,
    uf_parent: Vec<EClassId>,
    proof_parent: Vec<Option<ProofEdge>>,
    classes: BTreeMap<EClassId, EClassData>,
    hashcons: BTreeMap<ENode, (EClassId, TermId)>,
    pending_rebuild: Vec<EClassId>,
    next_merge_seq: u64,
}

impl EGraphState {
    fn new() -> Self {
        Self {
            terms: Vec::new(),
            term_sizes: Vec::new(),
            term_enode: Vec::new(),
            term_intern: BTreeMap::new(),
            uf_parent: Vec::new(),
            proof_parent: Vec::new(),
            classes: BTreeMap::new(),
            hashcons: BTreeMap::new(),
            pending_rebuild: Vec::new(),
            next_merge_seq: 1,
        }
    }

    fn enode_count(&self) -> u32 {
        u32::try_from(self.hashcons.len()).unwrap_or(u32::MAX)
    }

    fn find(&mut self, mut id: EClassId) -> EClassId {
        let mut root = id;
        while self.uf_parent[root.0 as usize] != root {
            root = self.uf_parent[root.0 as usize];
        }
        while self.uf_parent[id.0 as usize] != root {
            let next = self.uf_parent[id.0 as usize];
            self.uf_parent[id.0 as usize] = root;
            id = next;
        }
        root
    }

    fn find_term(&mut self, term: TermId) -> EClassId {
        self.find(EClassId(term.0))
    }

    fn find_imm(&self, mut id: EClassId) -> EClassId {
        while self.uf_parent[id.0 as usize] != id {
            id = self.uf_parent[id.0 as usize];
        }
        id
    }

    fn add_ground_term(
        &mut self,
        term: &GroundTerm,
        meter: &mut EGraphMeter<'_>,
    ) -> Result<TermId, EGraphInconclusive> {
        enum Task<'a> {
            Visit(&'a GroundTerm, usize),
            Intern(&'a Name, usize),
        }
        let mut stack = vec![Task::Visit(term, 0)];
        let mut out: Vec<TermId> = Vec::new();
        while let Some(task) = stack.pop() {
            meter.tick(1)?;
            match task {
                Task::Visit(node, depth) => {
                    meter.check_depth(depth)?;
                    meter.check_arity(node.args.len())?;
                    stack.push(Task::Intern(&node.head, node.args.len()));
                    for arg in node.args.iter().rev() {
                        stack.push(Task::Visit(arg, depth + 1));
                    }
                }
                Task::Intern(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    let id = self.intern_term_node(head.clone(), args, meter)?;
                    out.push(id);
                }
            }
        }
        Ok(out.pop().expect("ground term produced one TermId"))
    }

    fn instantiate_pattern(
        &mut self,
        pattern: &Pattern,
        subst: &[TermId],
        meter: &mut EGraphMeter<'_>,
    ) -> Result<TermId, EGraphInconclusive> {
        enum Task<'a> {
            Visit(&'a Pattern, usize),
            Intern(&'a Name, usize),
        }
        let mut stack = vec![Task::Visit(pattern, 0)];
        let mut out: Vec<TermId> = Vec::new();
        while let Some(task) = stack.pop() {
            meter.tick(1)?;
            match task {
                Task::Visit(node, depth) => {
                    meter.check_depth(depth)?;
                    match node {
                        Pattern::Var(v) => {
                            out.push(subst[*v as usize]);
                        }
                        Pattern::App { head, args } => {
                            meter.check_arity(args.len())?;
                            stack.push(Task::Intern(head, args.len()));
                            for arg in args.iter().rev() {
                                stack.push(Task::Visit(arg, depth + 1));
                            }
                        }
                    }
                }
                Task::Intern(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    let id = self.intern_term_node(head.clone(), args, meter)?;
                    out.push(id);
                }
            }
        }
        Ok(out
            .pop()
            .expect("pattern instantiation produced one TermId"))
    }

    fn intern_term_node(
        &mut self,
        head: Name,
        args: Vec<TermId>,
        meter: &mut EGraphMeter<'_>,
    ) -> Result<TermId, EGraphInconclusive> {
        meter.tick(1)?;
        meter.check_arity(args.len())?;
        let key = TermNode { head, args };
        if let Some(&existing) = self.term_intern.get(&key) {
            return Ok(existing);
        }
        if self.terms.len() >= meter.limits.max_terms {
            return Err(EGraphInconclusive::TermLimit);
        }
        let id =
            TermId(u32::try_from(self.terms.len()).map_err(|_| EGraphInconclusive::TermLimit)?);
        let size = key.args.iter().fold(1u64, |acc, arg| {
            acc.saturating_add(self.term_sizes[arg.0 as usize])
        });

        let canon_children: Vec<EClassId> = key.args.iter().map(|a| self.find_term(*a)).collect();
        let enode = ENode {
            head: key.head.clone(),
            children: canon_children.clone(),
        };
        let existing_enode = self.hashcons.get(&enode).copied();
        if existing_enode.is_none() && self.hashcons.len() >= meter.limits.max_enodes as usize {
            return Err(EGraphInconclusive::ENodeLimit);
        }

        self.terms.push(key.clone());
        self.term_sizes.push(size);
        self.term_enode.push(enode.clone());
        self.term_intern.insert(key, id);
        let class_id = EClassId(id.0);
        self.uf_parent.push(class_id);
        self.proof_parent.push(None);

        let mut nodes = BTreeMap::new();
        nodes.insert(enode.clone(), id);
        self.classes.insert(
            class_id,
            EClassData {
                nodes,
                parents: Vec::new(),
                rep_term: id,
                rep_size: size,
            },
        );

        if let Some((existing_class, existing_term)) = existing_enode {
            let target_class = self.find(existing_class);
            if target_class != class_id {
                // `id` is a brand-new singleton and `existing_term` has the exact same head,
                // arity, and pairwise already-equivalent children, so Congruence is sound.
                self.union_terms(id, existing_term, ProofReason::Congruence, meter)?;
            }
        } else {
            self.hashcons.insert(enode, (class_id, id));
            let mut unique_children = canon_children;
            unique_children.sort();
            unique_children.dedup();
            for child in unique_children {
                let c = self.find(child);
                if let Some(data) = self.classes.get_mut(&c) {
                    data.parents.push(id);
                }
            }
        }

        Ok(id)
    }

    fn apply_rule_match(
        &mut self,
        rule_index: u32,
        rule: &EGraphRule,
        subst: &[TermId],
        meter: &mut EGraphMeter<'_>,
    ) -> Result<bool, EGraphInconclusive> {
        let prev_terms = self.terms.len();
        let lhs_term = self.instantiate_pattern(&rule.lhs, subst, meter)?;
        let rhs_term = self.instantiate_pattern(&rule.rhs, subst, meter)?;
        let merged = self.union_terms(
            lhs_term,
            rhs_term,
            ProofReason::Rule {
                rule_index,
                substitution: subst.to_vec(),
            },
            meter,
        )?;
        Ok(merged || self.terms.len() != prev_terms)
    }

    fn union_terms(
        &mut self,
        a: TermId,
        b: TermId,
        reason: ProofReason,
        meter: &mut EGraphMeter<'_>,
    ) -> Result<bool, EGraphInconclusive> {
        meter.tick(1)?;
        let ca = self.find_term(a);
        let cb = self.find_term(b);
        if ca == cb {
            return Ok(false);
        }

        // Reroot `a`'s proof-forest component iteratively so `a` becomes root,
        // preserving every edge's `merge_seq` and inverting its orientation.
        let mut chain: Vec<(TermId, ProofEdge)> = Vec::new();
        let mut cur = a;
        while let Some(edge) = self.proof_parent[cur.0 as usize].take() {
            meter.tick(1)?;
            let next = edge.target;
            chain.push((cur, edge));
            cur = next;
        }
        for (node, edge) in chain {
            self.proof_parent[edge.target.0 as usize] = Some(ProofEdge {
                target: node,
                reason: edge.reason,
                forward: !edge.forward,
                merge_seq: edge.merge_seq,
            });
        }

        let seq = self.next_merge_seq;
        self.next_merge_seq = self.next_merge_seq.saturating_add(1);
        self.proof_parent[a.0 as usize] = Some(ProofEdge {
            target: b,
            reason,
            forward: true,
            merge_seq: seq,
        });

        // Deterministic union-find merge: smaller EClassId wins.
        let (keep, drop) = if ca < cb { (ca, cb) } else { (cb, ca) };
        self.uf_parent[drop.0 as usize] = keep;
        if let Some(drop_data) = self.classes.remove(&drop) {
            let keep_data = self.classes.get_mut(&keep).expect("keep class exists");
            if (drop_data.rep_size, drop_data.rep_term) < (keep_data.rep_size, keep_data.rep_term) {
                keep_data.rep_size = drop_data.rep_size;
                keep_data.rep_term = drop_data.rep_term;
            }
            for (enode, term_id) in drop_data.nodes {
                keep_data.nodes.entry(enode).or_insert(term_id);
            }
            keep_data.parents.extend(drop_data.parents);
        }
        self.pending_rebuild.push(keep);
        Ok(true)
    }

    fn rebuild(&mut self, meter: &mut EGraphMeter<'_>) -> Result<(), EGraphInconclusive> {
        while !self.pending_rebuild.is_empty() {
            let mut todo: Vec<EClassId> = std::mem::take(&mut self.pending_rebuild)
                .into_iter()
                .map(|c| self.find(c))
                .collect();
            todo.sort();
            todo.dedup();
            for cid in todo {
                meter.tick(1)?;
                self.repair_class(cid, meter)?;
            }
        }
        Ok(())
    }

    fn repair_class(
        &mut self,
        cid: EClassId,
        meter: &mut EGraphMeter<'_>,
    ) -> Result<(), EGraphInconclusive> {
        let root = self.find(cid);
        let mut parents = {
            let Some(data) = self.classes.get_mut(&root) else {
                return Ok(());
            };
            std::mem::take(&mut data.parents)
        };
        parents.sort();
        parents.dedup();

        let mut new_parents: BTreeMap<ENode, TermId> = BTreeMap::new();
        for term_id in parents {
            meter.tick(1)?;
            let prev_enode = self.term_enode[term_id.0 as usize].clone();
            let canonical_enode = ENode {
                head: prev_enode.head.clone(),
                children: self.terms[term_id.0 as usize]
                    .args
                    .clone()
                    .into_iter()
                    .map(|a| self.find_term(a))
                    .collect(),
            };
            if prev_enode != canonical_enode {
                if self
                    .hashcons
                    .get(&prev_enode)
                    .is_some_and(|&(_, owner)| owner == term_id)
                {
                    self.hashcons.remove(&prev_enode);
                }
                let cur_owner = self.find_term(term_id);
                if let Some(owner_data) = self.classes.get_mut(&cur_owner)
                    && owner_data.nodes.get(&prev_enode) == Some(&term_id)
                {
                    owner_data.nodes.remove(&prev_enode);
                }
                self.term_enode[term_id.0 as usize] = canonical_enode.clone();
            }
            let owner_class = self.find_term(term_id);
            if let Some(&(other_class, other_term)) = self.hashcons.get(&canonical_enode) {
                let other_root = self.find(other_class);
                if owner_class != other_root {
                    self.union_terms(term_id, other_term, ProofReason::Congruence, meter)?;
                }
                let updated_root = self.find_term(other_term);
                self.hashcons
                    .insert(canonical_enode.clone(), (updated_root, other_term));
            } else {
                self.hashcons
                    .insert(canonical_enode.clone(), (owner_class, term_id));
            }
            let final_owner = self.find_term(term_id);
            if let Some(owner_data) = self.classes.get_mut(&final_owner) {
                owner_data
                    .nodes
                    .entry(canonical_enode.clone())
                    .or_insert(term_id);
            }
            if let Some(&prev_term) = new_parents.get(&canonical_enode) {
                let c1 = self.find_term(prev_term);
                let c2 = self.find_term(term_id);
                if c1 != c2 {
                    self.union_terms(term_id, prev_term, ProofReason::Congruence, meter)?;
                }
            } else {
                new_parents.insert(canonical_enode, term_id);
            }
        }

        let final_root = self.find(root);
        if let Some(data) = self.classes.get_mut(&final_root) {
            data.parents.extend(new_parents.into_values());
        }
        Ok(())
    }

    /// Iterative, deterministic, metered e-matching of `pattern` rooted at `class`.
    fn ematch(
        &self,
        pattern: &Pattern,
        class: EClassId,
        var_count: u32,
        meter: &mut EGraphMeter<'_>,
    ) -> Result<Vec<Vec<TermId>>, EGraphInconclusive> {
        type MatchState<'a> = (Vec<(&'a Pattern, EClassId)>, Vec<Option<TermId>>);
        let mut states: Vec<MatchState<'_>> = vec![(
            vec![(pattern, self.find_imm(class))],
            vec![None; var_count as usize],
        )];
        let mut results: Vec<Vec<TermId>> = Vec::new();

        while let Some((mut goals, subst)) = states.pop() {
            meter.tick(1)?;
            let Some((pat, cid)) = goals.pop() else {
                if subst.iter().all(Option::is_some) {
                    results.push(subst.into_iter().map(Option::unwrap).collect());
                    if results.len() > meter.limits.max_matches_per_iter {
                        return Err(EGraphInconclusive::MatchLimit);
                    }
                }
                continue;
            };
            let root = self.find_imm(cid);
            match pat {
                Pattern::Var(v) => {
                    let idx = *v as usize;
                    if let Some(bound_term) = subst[idx] {
                        if self.find_imm(EClassId(bound_term.0)) == root {
                            states.push((goals, subst));
                        }
                    } else if let Some(data) = self.classes.get(&root) {
                        let mut next_subst = subst;
                        next_subst[idx] = Some(data.rep_term);
                        states.push((goals, next_subst));
                    }
                }
                Pattern::App { head, args } => {
                    let Some(data) = self.classes.get(&root) else {
                        continue;
                    };
                    // Deterministic BTreeMap order over e-nodes in `root`.
                    let mut matching_nodes: Vec<&ENode> = data
                        .nodes
                        .keys()
                        .filter(|enode| &enode.head == head && enode.children.len() == args.len())
                        .collect();
                    // Push in reverse so LIFO pops in ascending canonical order.
                    matching_nodes.reverse();
                    for enode in matching_nodes {
                        meter.tick(1)?;
                        let mut next_goals = goals.clone();
                        for (arg_pat, &child_class) in args.iter().zip(enode.children.iter()).rev()
                        {
                            next_goals.push((arg_pat, self.find_imm(child_class)));
                        }
                        states.push((next_goals, subst.clone()));
                        if states.len() > meter.limits.max_matches_per_iter.saturating_mul(4) {
                            return Err(EGraphInconclusive::MatchLimit);
                        }
                    }
                }
            }
        }
        Ok(results)
    }

    /// Extract a flat, forward-only [`EGraphCertificate`] proving `lhs_id = rhs_id`
    /// iteratively from the proof forest (Nieuwenhuis–Oliveras Lemma 3.2 guarantees
    /// strictly decreasing `merge_seq` across Congruence sub-explanations).
    fn extract_certificate(
        &self,
        lhs_id: TermId,
        rhs_id: TermId,
        rules: &[EGraphRule],
        meter: &mut EGraphMeter<'_>,
    ) -> Result<(EGraphCertificate, Vec<RewriteJustification>), EGraphInconclusive> {
        let mut cert_terms: Vec<EGraphCertTerm> = Vec::new();
        let mut cert_term_map: BTreeMap<TermId, u32> = BTreeMap::new();
        let mut steps: Vec<EGraphStep> = Vec::new();
        let mut explained: BTreeMap<(TermId, TermId), u32> = BTreeMap::new();
        let mut justifications: Vec<RewriteJustification> = Vec::new();

        // Intern a TermId and all its subterms bottom-up into `cert_terms`.
        let intern_cert_term = |root_tid: TermId,
                                terms: &[TermNode],
                                cert_terms: &mut Vec<EGraphCertTerm>,
                                cert_term_map: &mut BTreeMap<TermId, u32>,
                                meter: &mut EGraphMeter<'_>|
         -> Result<u32, EGraphInconclusive> {
            enum Work {
                Visit(TermId, usize),
                Emit(TermId),
            }
            if let Some(&id) = cert_term_map.get(&root_tid) {
                return Ok(id);
            }
            let mut stack = vec![Work::Visit(root_tid, 0)];
            while let Some(item) = stack.pop() {
                meter.tick(1)?;
                match item {
                    Work::Visit(tid, depth) => {
                        meter.check_depth(depth)?;
                        if cert_term_map.contains_key(&tid) {
                            continue;
                        }
                        stack.push(Work::Emit(tid));
                        for &arg in terms[tid.0 as usize].args.iter().rev() {
                            if !cert_term_map.contains_key(&arg) {
                                stack.push(Work::Visit(arg, depth + 1));
                            }
                        }
                    }
                    Work::Emit(tid) => {
                        if cert_term_map.contains_key(&tid) {
                            continue;
                        }
                        if cert_terms.len() >= meter.limits.max_terms {
                            return Err(EGraphInconclusive::TermLimit);
                        }
                        let node = &terms[tid.0 as usize];
                        let args = node.args.iter().map(|arg| cert_term_map[arg]).collect();
                        let cid = u32::try_from(cert_terms.len())
                            .map_err(|_| EGraphInconclusive::TermLimit)?;
                        cert_terms.push(EGraphCertTerm {
                            head: node.head.clone(),
                            args,
                        });
                        cert_term_map.insert(tid, cid);
                    }
                }
            }
            Ok(cert_term_map[&root_tid])
        };

        let cert_lhs = intern_cert_term(
            lhs_id,
            &self.terms,
            &mut cert_terms,
            &mut cert_term_map,
            meter,
        )?;
        let cert_rhs = intern_cert_term(
            rhs_id,
            &self.terms,
            &mut cert_terms,
            &mut cert_term_map,
            meter,
        )?;

        enum Frame {
            Explain {
                from: TermId,
                to: TermId,
                max_seq: u64,
            },
            FinishRule {
                from: TermId,
                to: TermId,
                rule_index: u32,
                substitution: Vec<TermId>,
                forward: bool,
            },
            FinishCongr {
                from: TermId,
                to: TermId,
                head: Name,
                arg_pairs: Vec<(TermId, TermId)>,
            },
            FinishTrans {
                from: TermId,
                to: TermId,
                hops: Vec<(TermId, TermId)>,
            },
        }

        let push_step = |steps: &mut Vec<EGraphStep>,
                         step: EGraphStep,
                         meter: &mut EGraphMeter<'_>|
         -> Result<u32, EGraphInconclusive> {
            if steps.len() >= meter.limits.max_cert_steps {
                return Err(EGraphInconclusive::CertStepLimit);
            }
            let idx = u32::try_from(steps.len()).map_err(|_| EGraphInconclusive::CertStepLimit)?;
            steps.push(step);
            Ok(idx)
        };

        let mut stack = vec![Frame::Explain {
            from: lhs_id,
            to: rhs_id,
            max_seq: u64::MAX,
        }];

        while let Some(frame) = stack.pop() {
            meter.tick(1)?;
            match frame {
                Frame::Explain { from, to, max_seq } => {
                    if explained.contains_key(&(from, to)) {
                        continue;
                    }
                    if from == to {
                        let term = intern_cert_term(
                            from,
                            &self.terms,
                            &mut cert_terms,
                            &mut cert_term_map,
                            meter,
                        )?;
                        let idx = push_step(&mut steps, EGraphStep::Refl { term }, meter)?;
                        explained.insert((from, to), idx);
                        continue;
                    }
                    // Find unique simple path between `from` and `to` in the proof forest via LCA.
                    let mut ancestors: BTreeMap<TermId, usize> = BTreeMap::new();
                    let mut up_from: Vec<(TermId, &ProofEdge)> = Vec::new();
                    let mut cur = from;
                    ancestors.insert(cur, 0);
                    while let Some(edge) = self.proof_parent[cur.0 as usize].as_ref() {
                        meter.tick(1)?;
                        up_from.push((cur, edge));
                        cur = edge.target;
                        ancestors.insert(cur, up_from.len());
                    }

                    let mut up_to: Vec<(TermId, &ProofEdge)> = Vec::new();
                    let mut cur_b = to;
                    while !ancestors.contains_key(&cur_b) {
                        meter.tick(1)?;
                        let edge = self.proof_parent[cur_b.0 as usize]
                            .as_ref()
                            .expect("equivalent terms share a proof-forest component");
                        up_to.push((cur_b, edge));
                        cur_b = edge.target;
                    }
                    let lca_depth = ancestors[&cur_b];
                    up_from.truncate(lca_depth);

                    // Directed hops: `(u, v, reason, dir, merge_seq)`.
                    let mut hops: Vec<(TermId, TermId, &ProofReason, bool, u64)> =
                        Vec::with_capacity(up_from.len() + up_to.len());
                    for (u, edge) in up_from {
                        hops.push((u, edge.target, &edge.reason, edge.forward, edge.merge_seq));
                    }
                    for (v, edge) in up_to.into_iter().rev() {
                        hops.push((edge.target, v, &edge.reason, !edge.forward, edge.merge_seq));
                    }

                    if hops.len() > 1 {
                        let hop_pairs: Vec<(TermId, TermId)> =
                            hops.iter().map(|&(u, v, ..)| (u, v)).collect();
                        stack.push(Frame::FinishTrans {
                            from,
                            to,
                            hops: hop_pairs,
                        });
                    }
                    for (u, v, reason, forward, seq) in hops.into_iter().rev() {
                        if seq >= max_seq {
                            return Err(EGraphInconclusive::DepthLimit);
                        }
                        if explained.contains_key(&(u, v)) {
                            continue;
                        }
                        match reason {
                            ProofReason::Rule {
                                rule_index,
                                substitution,
                            } => {
                                stack.push(Frame::FinishRule {
                                    from: u,
                                    to: v,
                                    rule_index: *rule_index,
                                    substitution: substitution.clone(),
                                    forward,
                                });
                            }
                            ProofReason::Congruence => {
                                let u_node = &self.terms[u.0 as usize];
                                let v_node = &self.terms[v.0 as usize];
                                debug_assert_eq!(u_node.head, v_node.head);
                                debug_assert_eq!(u_node.args.len(), v_node.args.len());
                                let arg_pairs: Vec<(TermId, TermId)> = u_node
                                    .args
                                    .iter()
                                    .copied()
                                    .zip(v_node.args.iter().copied())
                                    .collect();
                                stack.push(Frame::FinishCongr {
                                    from: u,
                                    to: v,
                                    head: u_node.head.clone(),
                                    arg_pairs: arg_pairs.clone(),
                                });
                                for (au, av) in arg_pairs.into_iter().rev() {
                                    stack.push(Frame::Explain {
                                        from: au,
                                        to: av,
                                        max_seq: seq,
                                    });
                                }
                            }
                        }
                    }
                }
                Frame::FinishRule {
                    from,
                    to,
                    rule_index,
                    substitution,
                    forward,
                } => {
                    if explained.contains_key(&(from, to)) {
                        continue;
                    }
                    let mut cert_subst = Vec::with_capacity(substitution.len());
                    for tid in substitution {
                        cert_subst.push(intern_cert_term(
                            tid,
                            &self.terms,
                            &mut cert_terms,
                            &mut cert_term_map,
                            meter,
                        )?);
                    }
                    let rule_step = push_step(
                        &mut steps,
                        EGraphStep::Rule {
                            rule_index,
                            substitution: cert_subst,
                        },
                        meter,
                    )?;
                    let step_idx = if forward {
                        rule_step
                    } else {
                        push_step(&mut steps, EGraphStep::Symm { step: rule_step }, meter)?
                    };
                    justifications.push(RewriteJustification {
                        rule: rules[rule_index as usize].name.clone(),
                        from: EClassId(from.0),
                        to: EClassId(to.0),
                    });
                    explained.insert((from, to), step_idx);
                }
                Frame::FinishCongr {
                    from,
                    to,
                    head,
                    arg_pairs,
                } => {
                    if explained.contains_key(&(from, to)) {
                        continue;
                    }
                    let mut arg_steps = Vec::with_capacity(arg_pairs.len());
                    for pair in arg_pairs {
                        arg_steps.push(explained[&pair]);
                    }
                    let step_idx = push_step(
                        &mut steps,
                        EGraphStep::Congr {
                            head,
                            args: arg_steps,
                        },
                        meter,
                    )?;
                    explained.insert((from, to), step_idx);
                }
                Frame::FinishTrans { from, to, hops } => {
                    if explained.contains_key(&(from, to)) {
                        continue;
                    }
                    let mut acc = explained[&hops[0]];
                    for hop in &hops[1..] {
                        let next_step = explained[hop];
                        acc = push_step(
                            &mut steps,
                            EGraphStep::Trans {
                                left: acc,
                                right: next_step,
                            },
                            meter,
                        )?;
                    }
                    explained.insert((from, to), acc);
                }
            }
        }

        let conclusion = explained[&(lhs_id, rhs_id)];
        Ok((
            EGraphCertificate {
                version: EGRAPH_CERTIFICATE_VERSION,
                terms: cert_terms,
                lhs: cert_lhs,
                rhs: cert_rhs,
                steps,
                conclusion,
            },
            justifications,
        ))
    }
}
