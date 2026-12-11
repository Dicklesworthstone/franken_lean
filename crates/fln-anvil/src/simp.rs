//! §12.1 — Native `simp` rewrite core over compiled [`CompiledDTree`] indexes.
//!
//! [`SimpEngine`] compiles a [`SimpSet`] into a [`CompiledDTree`] automaton
//! (§12.2) — or loads a pre-compiled CAS [`DiscriminationTree`] after verifying
//! its SHA-256 `source_hash` — and performs deterministic, iterative, metered,
//! bottom-up congruence + fixpoint rewriting.
//!
//! FL-INV-06: `SimpEngine` is an **untrusted accelerator**. Every
//! [`SimpOutcome::Simplified`] carries an ordinary pure-`Init.Prelude` Lean
//! `Expr` proof term (`Eq.trans`, `congrArg`, `congr`, `Eq.refl`, and rule
//! proof instantiations) that must cross Crucible K1 and `fln-checker` before
//! anything enters the environment.
//!
//! FL-INV-01: candidate rule order is strictly deterministic by
//! `(rule.priority, &rule.name)` over `BTreeMap`/`BTreeSet` structures.
//!
//! FL-INV-07: exceeding `config.max_steps`, traversal depth, or observing
//! cancellation returns [`SimpOutcome::Inconclusive`] without panicking.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal};
use fln_core::level::Level;
use fln_core::name::Name;

use crate::dtree::{CompiledDTree, DTree, DTreeCodecError, DTreeLimits, DiscriminationTree};
use crate::egraph::proof::{TypedExpr, congr_arg_expr, congr_expr, eq_refl_expr, eq_trans_expr};

/// Maximum AST traversal depth during iterative `simp` matching/rewriting.
const MAX_SIMP_DEPTH: usize = 512;

/// Maximum AST/frame visits across a single `simp` invocation so adversarial
/// shared-DAG expressions (shallow depth, exponential unfolded size) return
/// [`SimpOutcome::Inconclusive`] instead of hanging or exhausting memory.
const MAX_SIMP_VISITS: u64 = 2_000_000;

/// Transparency mode governing how `simp` unfolds definitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Transparency {
    /// Unfold all definitions (default `simp`).
    All,
    /// Unfold only reducible definitions.
    Reducible,
    /// Unfold only instance-relevant definitions.
    Instances,
    /// No unfolding (`dsimp`-like behavior).
    None,
}

impl fmt::Display for Transparency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::All => write!(f, "all"),
            Self::Reducible => write!(f, "reducible"),
            Self::Instances => write!(f, "instances"),
            Self::None => write!(f, "none"),
        }
    }
}

/// A single oriented rewrite rule in a [`SimpSet`].
///
/// Pattern variables in `lhs` and `rhs` are represented by `ExprNode::MVar`.
/// When the rule fires, `proof` is applied to the matched pattern arguments in
/// deterministic first-occurrence preorder of `MVarId`s in `lhs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimpRule {
    /// Fully qualified name of the lemma backing this rule.
    pub name: Name,
    /// Universe parameters bound in this rule.
    pub level_params: Vec<Name>,
    /// Left-hand side pattern (the discrimination-tree key).
    pub lhs: Expr,
    /// Right-hand side replacement.
    pub rhs: Expr,
    /// Proof term head witnessing `∀ vars..., lhs = rhs`.
    pub proof: Expr,
    /// Priority for rule ordering (lower fires first; ties break by `name`).
    pub priority: u32,
}

/// A configured set of rewrite rules driving `simp`.
#[derive(Debug, Clone, Default)]
pub struct SimpSet {
    /// Named rules keyed by their lemma name.
    pub rules: BTreeMap<Name, SimpRule>,
}

impl SimpSet {
    /// An empty `simp` set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert or replace a rewrite rule by its name.
    pub fn insert(&mut self, rule: SimpRule) {
        self.rules.insert(rule.name.clone(), rule);
    }

    /// Compile this rule set's LHS patterns into a canonical `FLNDTREE` V1 CAS
    /// [`DiscriminationTree`] artifact.
    pub fn compile_index(&self) -> Result<DiscriminationTree, DTreeCodecError> {
        DTree::compile_from_simp_set(self)
    }
}

/// Configuration for a `simp` invocation.
#[derive(Debug, Clone)]
pub struct SimpConfig {
    /// Which definitions to unfold.
    pub transparency: Transparency,
    /// Maximum number of rewrite steps before declaring inconclusive.
    pub max_steps: u64,
    /// Whether to use congruence closure over subterms.
    pub use_congruence: bool,
    /// `simp only` mode: restrict to the named rules passed to [`SimpEngine::simplify_only`].
    pub only: bool,
}

impl Default for SimpConfig {
    fn default() -> Self {
        Self {
            transparency: Transparency::All,
            max_steps: 1_000_000,
            use_congruence: true,
            only: false,
        }
    }
}

/// Outcome of a `simp` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimpOutcome {
    /// Successfully simplified to a new expression with a proof.
    Simplified {
        result: Expr,
        proof: Expr,
        steps: u64,
    },
    /// The expression was already in normal form under the given rules.
    Unchanged,
    /// Budget exhausted or cancelled before completing.
    Inconclusive { steps_used: u64, limit: u64 },
}

impl fmt::Display for SimpOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Simplified { steps, .. } => write!(f, "simplified in {steps} steps"),
            Self::Unchanged => write!(f, "unchanged"),
            Self::Inconclusive {
                steps_used, limit, ..
            } => write!(f, "inconclusive ({steps_used}/{limit} steps)"),
        }
    }
}

/// Non-dependent curried signature for an application head expression in
/// [`SimpContext`]: `head : arg_types[0] → ... → arg_types[n-1] → return_type`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeadSignature {
    pub arg_types: Vec<TypedExpr>,
    pub return_type: TypedExpr,
}

impl HeadSignature {
    pub fn new(arg_types: Vec<TypedExpr>, return_type: TypedExpr) -> Self {
        Self {
            arg_types,
            return_type,
        }
    }
}

/// Type context enabling [`SimpEngine`] to synthesize pure `Init.Prelude`
/// `Eq.trans`, `congrArg`, and `congr` proofs over monomorphic and
/// partially-applied polymorphic heads.
#[derive(Debug, Clone, Default)]
pub struct SimpContext {
    /// Non-dependent curried function heads (e.g. `Nat.add`, `@List.append.{0} Nat`,
    /// or local `FVar` functions), bucketed deterministically by `Expr::hash`.
    heads: BTreeMap<u64, Vec<(Expr, HeadSignature)>>,
    /// Types of atomic terms (`FVar`s, nullary constants, etc.) not covered by
    /// built-in `Nat`/`String` literal defaults or `heads`, bucketed by `Expr::hash`.
    atoms: BTreeMap<u64, Vec<(Expr, TypedExpr)>>,
}

impl SimpContext {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a curried non-dependent function head signature.
    pub fn add_head(&mut self, head: Expr, arg_types: Vec<TypedExpr>, return_type: TypedExpr) {
        let sig = HeadSignature::new(arg_types, return_type);
        let bucket = self.heads.entry(head.hash()).or_default();
        if let Some((_, existing)) = bucket.iter_mut().find(|(k, _)| k == &head) {
            *existing = sig;
        } else {
            bucket.push((head, sig));
        }
    }

    /// Register the type of an atomic expression (`FVar`, nullary constant, etc.).
    pub fn add_atom(&mut self, expr: Expr, ty: Expr, level: Level) {
        let typed = TypedExpr::new(ty, level);
        let bucket = self.atoms.entry(expr.hash()).or_default();
        if let Some((_, existing)) = bucket.iter_mut().find(|(k, _)| k == &expr) {
            *existing = typed;
        } else {
            bucket.push((expr, typed));
        }
    }

    fn get_head(&self, expr: &Expr) -> Option<&HeadSignature> {
        self.heads
            .get(&expr.hash())
            .and_then(|bucket| bucket.iter().find(|(k, _)| k == expr).map(|(_, v)| v))
    }

    fn get_atom(&self, expr: &Expr) -> Option<&TypedExpr> {
        self.atoms
            .get(&expr.hash())
            .and_then(|bucket| bucket.iter().find(|(k, _)| k == expr).map(|(_, v)| v))
    }

    /// Infer the closed type `(ty, level)` of `expr` using registered heads,
    /// atoms, and built-in `Nat`/`String` literal defaults.
    pub fn infer_type(&self, expr: &Expr) -> Option<TypedExpr> {
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        if let Some(ty) = self.get_atom(cur) {
            return Some(ty.clone());
        }
        if let Some((sig, _head, _args)) = self.match_head_application(cur) {
            return Some(sig.return_type.clone());
        }
        match cur.node() {
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } => Some(TypedExpr::new(
                Expr::const_(Name::from_components(["Nat"]), Vec::new()),
                Level::one(),
            )),
            ExprNode::Lit {
                literal: Literal::Str(_),
            } => Some(TypedExpr::new(
                Expr::const_(Name::from_components(["String"]), Vec::new()),
                Level::one(),
            )),
            _ => None,
        }
    }

    /// Decompose `expr` into `(signature, head_expr, args)` when a prefix of
    /// `expr`'s application spine matches a registered [`HeadSignature`] with
    /// exact remaining arity.
    pub(crate) fn match_head_application<'a>(
        &'a self,
        expr: &Expr,
    ) -> Option<(&'a HeadSignature, Expr, Vec<Expr>)> {
        let mut args_rev: Vec<Expr> = Vec::new();
        let mut cursor = expr;
        loop {
            while let ExprNode::MData { expr: inner, .. } = cursor.node() {
                cursor = inner;
            }
            if let Some(sig) = self.get_head(cursor)
                && sig.arg_types.len() == args_rev.len()
            {
                let mut args = args_rev;
                args.reverse();
                return Some((sig, cursor.clone(), args));
            }
            match cursor.node() {
                ExprNode::App { f, a } => {
                    args_rev.push(a.clone());
                    cursor = f;
                }
                _ => return None,
            }
        }
    }

    fn has_open_types(&self) -> bool {
        for bucket in self.heads.values() {
            for (_, sig) in bucket {
                if sig.return_type.ty.has_loose_bvars()
                    || sig.arg_types.iter().any(|a| a.ty.has_loose_bvars())
                {
                    return true;
                }
            }
        }
        for bucket in self.atoms.values() {
            for (_, ty) in bucket {
                if ty.ty.has_loose_bvars() {
                    return true;
                }
            }
        }
        false
    }
}

/// Errors when building a [`SimpEngine`] from a [`SimpSet`] or cached
/// [`DiscriminationTree`] CAS artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimpCompileError {
    Codec(DTreeCodecError),
    StaleIndex {
        expected_hash: [u8; 32],
        artifact_hash: [u8; 32],
    },
}

impl From<DTreeCodecError> for SimpCompileError {
    fn from(value: DTreeCodecError) -> Self {
        Self::Codec(value)
    }
}

#[derive(Debug, Clone)]
struct CompiledRule {
    key: Name,
    rule: SimpRule,
    var_order: Vec<Name>,
}

/// Reusable `simp` engine backed by a validated [`CompiledDTree`] automaton.
#[derive(Debug, Clone)]
pub struct SimpEngine {
    index: CompiledDTree,
    rules: BTreeMap<Name, CompiledRule>,
}

impl SimpEngine {
    /// Compile a [`SimpSet`] into a [`SimpEngine`] backed by a validated
    /// `FLNDTREE` V1 [`CompiledDTree`] automaton.
    pub fn compile(set: &SimpSet) -> Result<Self, SimpCompileError> {
        let artifact = set.compile_index()?;
        let index = artifact.load()?;
        Ok(Self::build_from_loaded(set, index))
    }

    /// Construct a [`SimpEngine`] from an already-loaded [`CompiledDTree`]
    /// verified against a Ledger-pinned `expected_hash` without recompiling
    /// `set` (the O(1)-check CAS fast path of §12.2).
    pub fn from_loaded_index(
        set: &SimpSet,
        index: CompiledDTree,
        expected_hash: [u8; 32],
    ) -> Result<Self, SimpCompileError> {
        if index.source_hash() != expected_hash {
            return Err(SimpCompileError::StaleIndex {
                expected_hash,
                artifact_hash: index.source_hash(),
            });
        }
        Ok(Self::build_from_loaded(set, index))
    }

    /// Construct a [`SimpEngine`] from a pre-compiled CAS [`DiscriminationTree`]
    /// artifact, cross-checking its SHA-256 `source_hash` against `set` so stale
    /// indexes are impossible by construction (§12.2).
    pub fn from_cached_index(
        set: &SimpSet,
        artifact: &DiscriminationTree,
    ) -> Result<Self, SimpCompileError> {
        let expected = set.compile_index()?;
        let index = artifact.load()?;
        Self::from_loaded_index(set, index, expected.source_hash)
    }

    fn build_from_loaded(set: &SimpSet, index: CompiledDTree) -> Self {
        let mut rules = BTreeMap::new();
        for (name, rule) in &set.rules {
            let (Some(var_order), Some(rhs_vars)) = (
                extract_first_order_pattern_vars(&rule.lhs),
                extract_first_order_pattern_vars(&rule.rhs),
            ) else {
                continue;
            };
            let lhs_set: BTreeSet<Name> = var_order.iter().cloned().collect();
            // Only first-order rules whose RHS variables are all bound by LHS can instantiate safely.
            if rhs_vars.iter().all(|v| lhs_set.contains(v)) {
                rules.insert(
                    name.clone(),
                    CompiledRule {
                        key: name.clone(),
                        rule: rule.clone(),
                        var_order,
                    },
                );
            }
        }
        Self { index, rules }
    }

    /// SHA-256 content hash of the compiled discrimination-tree automaton.
    pub const fn index_hash(&self) -> [u8; 32] {
        self.index.source_hash()
    }

    /// Number of rules indexed in the compiled automaton.
    pub const fn rule_count(&self) -> u32 {
        self.index.rule_count()
    }

    /// Simplify `expr` under `config` and `ctx` using all rules in the compiled
    /// [`SimpSet`].
    pub fn simplify(
        &self,
        expr: &Expr,
        ctx: &SimpContext,
        config: &SimpConfig,
        cancel: &mut dyn FnMut() -> bool,
    ) -> SimpOutcome {
        self.simplify_internal(expr, ctx, config, None, cancel)
    }

    /// Simplify `expr` under `config` and `ctx`, restricting rewrites to the
    /// named `allowed_rules` (`simp only [...]`).
    pub fn simplify_only(
        &self,
        expr: &Expr,
        ctx: &SimpContext,
        config: &SimpConfig,
        allowed_rules: &BTreeSet<Name>,
        cancel: &mut dyn FnMut() -> bool,
    ) -> SimpOutcome {
        self.simplify_internal(expr, ctx, config, Some(allowed_rules), cancel)
    }

    fn simplify_internal(
        &self,
        expr: &Expr,
        ctx: &SimpContext,
        config: &SimpConfig,
        allowed_rules: Option<&BTreeSet<Name>>,
        cancel: &mut dyn FnMut() -> bool,
    ) -> SimpOutcome {
        // Validate all registered context signatures are closed (no loose BVars).
        if ctx.has_open_types() {
            return SimpOutcome::Unchanged;
        }

        let mut steps = 0u64;
        let mut visits = 0u64;
        let result = self.run_iterative(
            expr,
            ctx,
            config,
            allowed_rules,
            &mut steps,
            &mut visits,
            cancel,
        );
        match result {
            Ok((rewritten, Some(proof))) => SimpOutcome::Simplified {
                result: rewritten,
                proof,
                steps,
            },
            Ok((_, None)) => SimpOutcome::Unchanged,
            Err(SimpStop::Inconclusive) => SimpOutcome::Inconclusive {
                steps_used: steps,
                limit: config.max_steps,
            },
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_iterative(
        &self,
        root: &Expr,
        ctx: &SimpContext,
        config: &SimpConfig,
        allowed_rules: Option<&BTreeSet<Name>>,
        steps: &mut u64,
        visits: &mut u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<(Expr, Option<Expr>), SimpStop> {
        let mut stack: Vec<SimpFrame> = vec![SimpFrame::Simplify {
            expr: root.clone(),
            depth: 0,
        }];
        let mut results: Vec<(Expr, Option<Expr>)> = Vec::new();

        while let Some(frame) = stack.pop() {
            tick_visit(visits, cancel)?;
            match frame {
                SimpFrame::Simplify { expr, depth } => {
                    if depth > MAX_SIMP_DEPTH {
                        return Err(SimpStop::Inconclusive);
                    }
                    if config.use_congruence
                        && let Some((sig, head, args)) = ctx.match_head_application(&expr)
                        && !args.is_empty()
                    {
                        stack.push(SimpFrame::CombineCongr {
                            orig_expr: expr,
                            head,
                            sig: sig.clone(),
                            orig_args: args.clone(),
                            depth,
                        });
                        for arg in args.into_iter().rev() {
                            stack.push(SimpFrame::Simplify {
                                expr: arg,
                                depth: depth + 1,
                            });
                        }
                    } else {
                        self.try_root_rewrite(
                            expr.clone(),
                            expr,
                            None,
                            depth,
                            ctx,
                            config,
                            allowed_rules,
                            steps,
                            visits,
                            cancel,
                            &mut stack,
                            &mut results,
                        )?;
                    }
                }
                SimpFrame::CombineCongr {
                    orig_expr,
                    head,
                    sig,
                    orig_args,
                    depth,
                } => {
                    let arity = orig_args.len();
                    let child_start = results.len() - arity;
                    let child_results = results.split_off(child_start);

                    let any_changed = child_results.iter().any(|(_, p)| p.is_some());
                    if !any_changed {
                        self.try_root_rewrite(
                            orig_expr.clone(),
                            orig_expr,
                            None,
                            depth,
                            ctx,
                            config,
                            allowed_rules,
                            steps,
                            visits,
                            cancel,
                            &mut stack,
                            &mut results,
                        )?;
                        continue;
                    }

                    let new_args: Vec<Expr> =
                        child_results.iter().map(|(e, _)| e.clone()).collect();
                    let new_expr = new_args
                        .iter()
                        .fold(head.clone(), |acc, a| Expr::app(acc, a.clone()));
                    let Some(congr_proof) =
                        build_head_congruence_proof(&head, &sig, &orig_args, &child_results, ctx)
                    else {
                        return Err(SimpStop::Inconclusive);
                    };

                    self.try_root_rewrite(
                        orig_expr,
                        new_expr,
                        Some(congr_proof),
                        depth,
                        ctx,
                        config,
                        allowed_rules,
                        steps,
                        visits,
                        cancel,
                        &mut stack,
                        &mut results,
                    )?;
                }
                SimpFrame::ChainTrans {
                    orig_expr,
                    mid_expr,
                    prev_proof,
                    ty,
                } => {
                    let (final_expr, next_proof) =
                        results.pop().expect("sub-simplification result");
                    match next_proof {
                        None => results.push((mid_expr, Some(prev_proof))),
                        Some(h2) => {
                            let combined = eq_trans_expr(
                                &ty.level,
                                &ty.ty,
                                &orig_expr,
                                &mid_expr,
                                &final_expr,
                                prev_proof,
                                h2,
                            );
                            results.push((final_expr, Some(combined)));
                        }
                    }
                }
            }
        }

        Ok(results.pop().expect("root simplification result"))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_root_rewrite(
        &self,
        orig_expr: Expr,
        cur_expr: Expr,
        cur_proof: Option<Expr>,
        depth: usize,
        ctx: &SimpContext,
        config: &SimpConfig,
        allowed_rules: Option<&BTreeSet<Name>>,
        steps: &mut u64,
        visits: &mut u64,
        cancel: &mut dyn FnMut() -> bool,
        stack: &mut Vec<SimpFrame>,
        results: &mut Vec<(Expr, Option<Expr>)>,
    ) -> Result<(), SimpStop> {
        // `simp only []` (config.only with no allowed set) permits zero rules.
        if config.only && allowed_rules.is_none() {
            results.push((cur_expr, cur_proof));
            return Ok(());
        }

        // O(depth * log branching) compiled discrimination-tree candidate retrieval,
        // metered against the remaining visit budget and cooperative cancellation.
        let remaining_visits = MAX_SIMP_VISITS.saturating_sub(*visits);
        if remaining_visits == 0 {
            return Err(SimpStop::Inconclusive);
        }
        let dtree_limits = DTreeLimits {
            max_steps: remaining_visits,
            ..DTreeLimits::default()
        };
        let candidate_names = self
            .index
            .candidates_with_limits(&cur_expr, dtree_limits, cancel)
            .map_err(|_| SimpStop::Inconclusive)?;
        let mut candidates: Vec<&CompiledRule> = candidate_names
            .iter()
            .filter(|name| allowed_rules.is_none_or(|allowed| allowed.contains(*name)))
            .filter_map(|name| self.rules.get(name))
            .collect();
        // Deterministic FL-INV-01 ordering: lower priority fires first, tie-broken
        // totally by `(rule.name, map key)`.
        candidates.sort_by(|a, b| {
            a.rule
                .priority
                .cmp(&b.rule.priority)
                .then_with(|| a.rule.name.cmp(&b.rule.name))
                .then_with(|| a.key.cmp(&b.key))
        });

        for compiled in candidates {
            tick_visit(visits, cancel)?;
            let Some(subst) = match_pattern(&compiled.rule.lhs, &cur_expr, visits, cancel)? else {
                continue;
            };
            let next_steps = steps.saturating_add(1);
            if next_steps > config.max_steps {
                return Err(SimpStop::Inconclusive);
            }

            let rewritten = instantiate_expr(&compiled.rule.rhs, &subst, visits, cancel)?;
            let step_proof = instantiate_proof(&compiled.rule.proof, &compiled.var_order, &subst);

            let maybe_ty = ctx.infer_type(&cur_expr);
            let combined_proof = match (cur_proof, &maybe_ty) {
                (None, _) => step_proof,
                (Some(prev), Some(ty)) => eq_trans_expr(
                    &ty.level, &ty.ty, &orig_expr, &cur_expr, &rewritten, prev, step_proof,
                ),
                (Some(prev), None) => {
                    // Without a known carrier type we cannot emit a well-typed Eq.trans.
                    results.push((cur_expr, Some(prev)));
                    return Ok(());
                }
            };

            *steps = next_steps;

            if let Some(ty) = maybe_ty {
                stack.push(SimpFrame::ChainTrans {
                    orig_expr,
                    mid_expr: rewritten.clone(),
                    prev_proof: combined_proof,
                    ty,
                });
                stack.push(SimpFrame::Simplify {
                    expr: rewritten,
                    depth,
                });
            } else {
                results.push((rewritten, Some(combined_proof)));
            }
            return Ok(());
        }

        results.push((cur_expr, cur_proof));
        Ok(())
    }
}

enum SimpFrame {
    Simplify {
        expr: Expr,
        depth: usize,
    },
    CombineCongr {
        orig_expr: Expr,
        head: Expr,
        sig: HeadSignature,
        orig_args: Vec<Expr>,
        depth: usize,
    },
    ChainTrans {
        orig_expr: Expr,
        mid_expr: Expr,
        prev_proof: Expr,
        ty: TypedExpr,
    },
}

enum SimpStop {
    Inconclusive,
}

#[inline]
fn tick_visit(visits: &mut u64, cancel: &mut dyn FnMut() -> bool) -> Result<(), SimpStop> {
    if cancel() {
        return Err(SimpStop::Inconclusive);
    }
    let next = visits.saturating_add(1);
    if next > MAX_SIMP_VISITS {
        return Err(SimpStop::Inconclusive);
    }
    *visits = next;
    Ok(())
}

fn build_head_congruence_proof(
    head: &Expr,
    sig: &HeadSignature,
    orig_args: &[Expr],
    child_results: &[(Expr, Option<Expr>)],
    ctx: &SimpContext,
) -> Option<Expr> {
    let n = orig_args.len();
    if n == 0 || n != sig.arg_types.len() || n != child_results.len() {
        return None;
    }

    for i in 0..n {
        let param_ty = &sig.arg_types[i];
        if let Some(orig_ty) = ctx.infer_type(&orig_args[i])
            && orig_ty != *param_ty
        {
            return None;
        }
        if let Some(new_ty) = ctx.infer_type(&child_results[i].0)
            && new_ty != *param_ty
        {
            return None;
        }
    }

    let mut suffix_types: Vec<TypedExpr> = vec![sig.return_type.clone(); n + 1];
    for i in (0..n).rev() {
        let arg_ty = &sig.arg_types[i];
        let next = &suffix_types[i + 1];
        let arrow_ty = Expr::forall_e(
            Name::anonymous(),
            arg_ty.ty.clone(),
            next.ty.clone(),
            BinderInfo::Default,
        );
        let arrow_level = Level::imax(arg_ty.level.clone(), next.level.clone()).ok()?;
        suffix_types[i] = TypedExpr::new(arrow_ty, arrow_level);
    }

    let mut cur_lhs = head.clone();
    let mut cur_rhs = head.clone();
    let mut cur_proof: Option<Expr> = None;

    for i in 0..n {
        let orig_arg = &orig_args[i];
        let (new_arg, arg_proof) = &child_results[i];
        let param_ty = &sig.arg_types[i];
        let rest_ty = &suffix_types[i + 1];
        cur_proof = match (cur_proof, arg_proof) {
            (None, None) => None,
            (None, Some(ha)) => Some(congr_arg_expr(
                &param_ty.level,
                &rest_ty.level,
                &param_ty.ty,
                &rest_ty.ty,
                orig_arg,
                new_arg,
                &cur_lhs,
                ha.clone(),
            )),
            (Some(hf), None) => {
                let ha = eq_refl_expr(&param_ty.level, &param_ty.ty, orig_arg);
                Some(congr_expr(
                    &param_ty.level,
                    &rest_ty.level,
                    &param_ty.ty,
                    &rest_ty.ty,
                    &cur_lhs,
                    &cur_rhs,
                    orig_arg,
                    new_arg,
                    hf,
                    ha,
                ))
            }
            (Some(hf), Some(ha)) => Some(congr_expr(
                &param_ty.level,
                &rest_ty.level,
                &param_ty.ty,
                &rest_ty.ty,
                &cur_lhs,
                &cur_rhs,
                orig_arg,
                new_arg,
                hf,
                ha.clone(),
            )),
        };
        cur_lhs = Expr::app(cur_lhs, orig_arg.clone());
        cur_rhs = Expr::app(cur_rhs, new_arg.clone());
    }

    cur_proof
}

/// Extract distinct `MVarId` pattern variable names in deterministic
/// first-occurrence preorder (iteratively, transparent through `MData`).
/// Returns `None` for binder-bearing (`Lam`/`ForallE`/`LetE`) expressions,
/// which are outside the first-order pattern fragment.
fn extract_first_order_pattern_vars(pattern: &Expr) -> Option<Vec<Name>> {
    let mut seen: BTreeSet<Name> = BTreeSet::new();
    let mut order: Vec<Name> = Vec::new();
    let mut stack = vec![pattern];
    while let Some(mut cur) = stack.pop() {
        while let ExprNode::MData { expr, .. } = cur.node() {
            cur = expr;
        }
        match cur.node() {
            ExprNode::MVar { id } => {
                if seen.insert(id.0.clone()) {
                    order.push(id.0.clone());
                }
            }
            ExprNode::App { f, a } => {
                stack.push(a);
                stack.push(f);
            }
            ExprNode::Proj { expr, .. } => {
                stack.push(expr);
            }
            ExprNode::Lam { .. } | ExprNode::ForallE { .. } | ExprNode::LetE { .. } => {
                return None;
            }
            _ => {}
        }
    }
    Some(order)
}

/// First-order iterative `Expr` pattern matcher (`MVar`s act as pattern variables;
/// repeated `MVar`s require syntactic equality; `MData` wrappers are transparent).
fn match_pattern(
    pattern: &Expr,
    term: &Expr,
    visits: &mut u64,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<Option<BTreeMap<Name, Expr>>, SimpStop> {
    let mut subst: BTreeMap<Name, Expr> = BTreeMap::new();
    let mut work: Vec<(&Expr, &Expr, usize)> = vec![(pattern, term, 0)];
    while let Some((mut pat, mut tgt, depth)) = work.pop() {
        tick_visit(visits, cancel)?;
        if depth > MAX_SIMP_DEPTH {
            return Err(SimpStop::Inconclusive);
        }
        while let ExprNode::MData { expr, .. } = pat.node() {
            pat = expr;
        }
        while let ExprNode::MData { expr, .. } = tgt.node() {
            tgt = expr;
        }
        match (pat.node(), tgt.node()) {
            (ExprNode::MVar { id }, _) => {
                if let Some(prev) = subst.get(&id.0) {
                    if prev != tgt {
                        return Ok(None);
                    }
                } else {
                    subst.insert(id.0.clone(), tgt.clone());
                }
            }
            (ExprNode::App { f: pf, a: pa }, ExprNode::App { f: tf, a: ta }) => {
                work.push((pa, ta, depth + 1));
                work.push((pf, tf, depth + 1));
            }
            (
                ExprNode::Const {
                    name: n1,
                    levels: l1,
                },
                ExprNode::Const {
                    name: n2,
                    levels: l2,
                },
            ) => {
                if n1 != n2 || l1 != l2 {
                    return Ok(None);
                }
            }
            (ExprNode::Lit { literal: l1 }, ExprNode::Lit { literal: l2 }) => {
                if l1 != l2 {
                    return Ok(None);
                }
            }
            (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) => {
                if a != b {
                    return Ok(None);
                }
            }
            (ExprNode::BVar { idx: a }, ExprNode::BVar { idx: b }) => {
                if a != b {
                    return Ok(None);
                }
            }
            (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
                if a != b {
                    return Ok(None);
                }
            }
            (
                ExprNode::Proj {
                    struct_name: t1,
                    idx: i1,
                    expr: s1,
                },
                ExprNode::Proj {
                    struct_name: t2,
                    idx: i2,
                    expr: s2,
                },
            ) => {
                if t1 != t2 || i1 != i2 {
                    return Ok(None);
                }
                work.push((s1, s2, depth + 1));
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(subst))
}

/// Iteratively instantiate `MVar` pattern variables in `template` using `subst`.
fn instantiate_expr(
    template: &Expr,
    subst: &BTreeMap<Name, Expr>,
    visits: &mut u64,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<Expr, SimpStop> {
    enum Task<'a> {
        Visit(&'a Expr, usize),
        BuildApp,
        BuildProj(Name, u64),
    }
    let mut stack = vec![Task::Visit(template, 0)];
    let mut out: Vec<Expr> = Vec::new();
    while let Some(task) = stack.pop() {
        tick_visit(visits, cancel)?;
        match task {
            Task::Visit(mut cur, depth) => {
                if depth > MAX_SIMP_DEPTH {
                    return Err(SimpStop::Inconclusive);
                }
                while let ExprNode::MData { expr, .. } = cur.node() {
                    cur = expr;
                }
                match cur.node() {
                    ExprNode::MVar { id } => {
                        let Some(val) = subst.get(&id.0) else {
                            return Err(SimpStop::Inconclusive);
                        };
                        out.push(val.clone());
                    }
                    ExprNode::App { f, a } => {
                        stack.push(Task::BuildApp);
                        stack.push(Task::Visit(a, depth + 1));
                        stack.push(Task::Visit(f, depth + 1));
                    }
                    ExprNode::Proj {
                        struct_name,
                        idx,
                        expr,
                    } => {
                        stack.push(Task::BuildProj(struct_name.clone(), *idx));
                        stack.push(Task::Visit(expr, depth + 1));
                    }
                    _ => out.push(cur.clone()),
                }
            }
            Task::BuildApp => {
                let a = out.pop().expect("app argument");
                let f = out.pop().expect("app function");
                out.push(Expr::app(f, a));
            }
            Task::BuildProj(struct_name, idx) => {
                let s = out.pop().expect("proj struct");
                out.push(Expr::proj(struct_name, idx, s));
            }
        }
    }
    Ok(out.pop().expect("instantiated expression"))
}

fn instantiate_proof(proof_head: &Expr, var_order: &[Name], subst: &BTreeMap<Name, Expr>) -> Expr {
    var_order.iter().fold(proof_head.clone(), |acc, id| {
        Expr::app(acc, subst[id].clone())
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::thread;

    use fln_core::expr::{FVarId, MVarId, NatLit};

    use super::*;

    fn n(parts: &[&str]) -> Name {
        Name::from_components(parts.iter().copied())
    }

    fn c(parts: &[&str]) -> Expr {
        Expr::const_(n(parts), Vec::new())
    }

    fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
        Expr::app(Expr::app(f, a), b)
    }

    fn nat(v: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(v)))
    }

    fn mv(name: &str) -> Expr {
        Expr::mvar(MVarId(n(&[name])))
    }

    fn nat_context(vars: &[Expr]) -> SimpContext {
        let nat_ty = c(&["Nat"]);
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let mut ctx = SimpContext::new();
        ctx.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(
            c(&["Nat", "mul"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(
            c(&["Nat", "sub"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        for v in vars {
            ctx.add_atom(v.clone(), nat_ty.clone(), Level::one());
        }
        ctx
    }

    fn nat_rules() -> SimpSet {
        let mut set = SimpSet::new();
        set.insert(SimpRule {
            name: n(&["Nat", "add_zero"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
            rhs: mv("n"),
            proof: c(&["Nat", "add_zero"]),
            priority: 1000,
        });
        set.insert(SimpRule {
            name: n(&["Nat", "zero_add"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "add"]), nat(0), mv("n")),
            rhs: mv("n"),
            proof: c(&["Nat", "zero_add"]),
            priority: 1000,
        });
        set.insert(SimpRule {
            name: n(&["Nat", "mul_one"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "mul"]), mv("n"), nat(1)),
            rhs: mv("n"),
            proof: c(&["Nat", "mul_one"]),
            priority: 1000,
        });
        set.insert(SimpRule {
            name: n(&["Nat", "mul_zero"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "mul"]), mv("n"), nat(0)),
            rhs: nat(0),
            proof: c(&["Nat", "mul_zero"]),
            priority: 1000,
        });
        set.insert(SimpRule {
            name: n(&["Nat", "sub_self"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "sub"]), mv("n"), mv("n")),
            rhs: nat(0),
            proof: c(&["Nat", "sub_self"]),
            priority: 1000,
        });
        set
    }

    #[test]
    fn bottom_up_congruence_and_nonlinear_rules_simplify_to_normal_form() {
        let a = Expr::fvar(FVarId(n(&["a"])));
        let b = Expr::fvar(FVarId(n(&["b"])));
        let ctx = nat_context(&[a.clone(), b.clone()]);
        let set = nat_rules();
        let engine = SimpEngine::compile(&set).expect("compile SimpEngine");
        assert_eq!(engine.rule_count(), 5);

        // ((a + 0) * 1 + (0 + b)) + ((a - a) * 0)  ~>  a + b
        let input = app2(
            c(&["Nat", "add"]),
            app2(
                c(&["Nat", "add"]),
                app2(
                    c(&["Nat", "mul"]),
                    app2(c(&["Nat", "add"]), a.clone(), nat(0)),
                    nat(1),
                ),
                app2(c(&["Nat", "add"]), nat(0), b.clone()),
            ),
            app2(
                c(&["Nat", "mul"]),
                app2(c(&["Nat", "sub"]), a.clone(), a.clone()),
                nat(0),
            ),
        );
        let expected = app2(c(&["Nat", "add"]), a.clone(), b.clone());

        let outcome = engine.simplify(&input, &ctx, &SimpConfig::default(), &mut || false);
        let SimpOutcome::Simplified { result, steps, .. } = outcome else {
            panic!("expected Simplified, got {outcome:?}");
        };
        assert_eq!(result, expected);
        assert_eq!(steps, 6);

        // Normal form returns Unchanged.
        assert_eq!(
            engine.simplify(&expected, &ctx, &SimpConfig::default(), &mut || false),
            SimpOutcome::Unchanged
        );

        // Non-linear rule `sub ?n ?n -> 0` must NOT match `sub a b`.
        let distinct = app2(c(&["Nat", "sub"]), a, b);
        assert_eq!(
            engine.simplify(&distinct, &ctx, &SimpConfig::default(), &mut || false),
            SimpOutcome::Unchanged
        );
    }

    #[test]
    fn cached_cas_index_rejects_stale_simp_sets_and_honors_priority_and_only() {
        let a = Expr::fvar(FVarId(n(&["a"])));
        let ctx = nat_context(std::slice::from_ref(&a));

        let mut set = nat_rules();
        let artifact = set.compile_index().expect("compile CAS artifact");
        let engine =
            SimpEngine::from_cached_index(&set, &artifact).expect("load matching CAS index");
        assert_eq!(engine.index_hash(), artifact.source_hash);

        // Mutating the SimpSet invalidates the stale artifact by SHA-256 hash.
        set.insert(SimpRule {
            name: n(&["Custom", "high_prio_add_zero"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
            rhs: mv("n"),
            proof: c(&["Custom", "high_prio_add_zero"]),
            priority: 10,
        });
        assert!(matches!(
            SimpEngine::from_cached_index(&set, &artifact),
            Err(SimpCompileError::StaleIndex { .. })
        ));

        // Lower numeric priority fires first deterministically.
        let prio_engine = SimpEngine::compile(&set).expect("compile priority set");
        let term = app2(c(&["Nat", "add"]), a.clone(), nat(0));
        let SimpOutcome::Simplified { proof, .. } =
            prio_engine.simplify(&term, &ctx, &SimpConfig::default(), &mut || false)
        else {
            panic!("expected Simplified");
        };
        assert_eq!(
            proof,
            Expr::app(c(&["Custom", "high_prio_add_zero"]), a.clone())
        );

        // `simplify_only` restricts to the explicitly allowed rule set.
        let only_zero = BTreeSet::from([n(&["Nat", "zero_add"])]);
        let cfg = SimpConfig {
            only: true,
            ..SimpConfig::default()
        };
        assert_eq!(
            prio_engine.simplify_only(&term, &ctx, &cfg, &only_zero, &mut || false),
            SimpOutcome::Unchanged
        );
        // `only: true` with no allowed list fires zero rules.
        assert_eq!(
            prio_engine.simplify(&term, &ctx, &cfg, &mut || false),
            SimpOutcome::Unchanged
        );
    }

    #[test]
    fn congruence_flag_budget_limits_cancellation_and_thread_determinism() {
        let a = Expr::fvar(FVarId(n(&["a"])));
        let ctx = Arc::new(nat_context(std::slice::from_ref(&a)));
        let engine = Arc::new(SimpEngine::compile(&nat_rules()).expect("compile"));

        // With `use_congruence: false`, an inner redex `0 + (a + 0)` does not simplify `a + 0`
        // until the outer `0 + _` strips it; `f(a + 0)` stays Unchanged if `f` has no root rule.
        let inner = app2(
            c(&["Nat", "add"]),
            app2(c(&["Nat", "add"]), a.clone(), nat(0)),
            a.clone(),
        );
        let no_congr = SimpConfig {
            use_congruence: false,
            ..SimpConfig::default()
        };
        assert_eq!(
            engine.simplify(&inner, &ctx, &no_congr, &mut || false),
            SimpOutcome::Unchanged
        );

        // Looping rule hits max_steps -> typed Inconclusive.
        let mut loop_set = SimpSet::new();
        loop_set.insert(SimpRule {
            name: n(&["Nat", "add_comm"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "add"]), mv("m"), mv("n")),
            rhs: app2(c(&["Nat", "add"]), mv("n"), mv("m")),
            proof: c(&["Nat", "add_comm"]),
            priority: 1000,
        });
        let loop_engine = SimpEngine::compile(&loop_set).expect("compile loop set");
        let tight = SimpConfig {
            max_steps: 5,
            ..SimpConfig::default()
        };
        assert_eq!(
            loop_engine.simplify(&inner, &ctx, &tight, &mut || false),
            SimpOutcome::Inconclusive {
                steps_used: 5,
                limit: 5,
            }
        );

        // Cancellation returns typed Inconclusive immediately.
        assert_eq!(
            engine.simplify(&inner, &ctx, &SimpConfig::default(), &mut || true),
            SimpOutcome::Inconclusive {
                steps_used: 0,
                limit: SimpConfig::default().max_steps,
            }
        );

        // FL-INV-01: identical Simplified output and proof across {1, 8, 32} threads.
        let baseline = engine.simplify(&inner, &ctx, &SimpConfig::default(), &mut || false);
        assert!(matches!(baseline, SimpOutcome::Simplified { .. }));
        for threads in [1usize, 8, 32] {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    let engine = Arc::clone(&engine);
                    let ctx = Arc::clone(&ctx);
                    let term = inner.clone();
                    thread::spawn(move || {
                        engine.simplify(&term, &ctx, &SimpConfig::default(), &mut || false)
                    })
                })
                .collect();
            for handle in handles {
                assert_eq!(handle.join().expect("join"), baseline);
            }
        }
    }

    #[test]
    fn exponential_shared_dag_terminates_inconclusive_with_and_without_congruence() {
        let a = Expr::fvar(FVarId(n(&["a"])));
        let ctx = nat_context(std::slice::from_ref(&a));
        let engine = SimpEngine::compile(&nat_rules()).expect("compile");

        // Depth 40 is well under MAX_SIMP_DEPTH (512), but the unfolded tree has
        // 2^40 nodes. Both the root dtree lookup (use_congruence: false) and the
        // congruence frame traversal (use_congruence: true) must stop cleanly with
        // typed Inconclusive instead of hanging or OOMing.
        let mut dag = a;
        for _ in 0..40 {
            dag = app2(c(&["Nat", "add"]), dag.clone(), dag);
        }

        let no_congr = SimpConfig {
            use_congruence: false,
            ..SimpConfig::default()
        };
        assert!(matches!(
            engine.simplify(&dag, &ctx, &no_congr, &mut || false),
            SimpOutcome::Inconclusive { .. }
        ));

        assert!(matches!(
            engine.simplify(&dag, &ctx, &SimpConfig::default(), &mut || false),
            SimpOutcome::Inconclusive { .. }
        ));
    }
}
