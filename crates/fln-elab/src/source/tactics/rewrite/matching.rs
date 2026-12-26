//! Transactional instantiation of quantified equality rules at goal occurrences.
//! Failed candidates cannot assign another goal's metavariables or consume an
//! unresolved premise. All successful rule applications retain their proof term.

use super::*;
use std::collections::HashSet;
mod instance_args;
mod same_shape;

type KnownTypePair = (Option<Expr>, Option<Expr>);

/// Where a rule instantiation looks for its occurrence.
#[derive(Clone, Copy)]
enum Occurrences<'a> {
    /// Every subterm, in the traversal order of the caller.
    Every,
    /// The target itself only (dsimp's per-node lookup).
    Root,
    /// An unconditional pre rule at one dsimp node, with no deferred premises.
    PreRoot,
    /// Every subterm whose own key the rule's key admits (simp's per-node retrieval).
    Admitted(&'a super::simplify::SimpKey),
    /// Simp theorem matching before children, retaining simp's transparency,
    /// premise discharge and argument policy rather than `rw`'s matching mode.
    Pre(Option<&'a super::simplify::SimpKey>),
    /// The target itself only, leaving the rule's propositional premises undischarged and
    /// returned (`simp?`'s model of the pin's `tryTheoremCore`, which discharges after
    /// unification with its own simplifier).
    RootDeferred,
}

/// The pin's `HeadIndex` (vendored Lean/HeadIndex.lean:28-36).
#[derive(PartialEq, Eq)]
pub(in crate::source) enum HeadIndex {
    Local(FVarId),
    Hole(MVarId),
    Constant(Name),
    Projection(Name, u64),
    Literal(Literal),
    Sort,
    Lambda,
    Forall,
}

/// Which subterms `rw` may abstract: the pin's `kabstract` keys.
enum RewriteKey {
    /// A local pattern is abstracted exactly where it occurs (`Expr.abstract`).
    Local(FVarId),
    /// The head symbol and argument count a candidate must share with the pattern.
    Head(Option<(HeadIndex, usize)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RigidTypeHead {
    Sort,
    Forall,
    Inductive(Name),
    FVar(FVarId),
}

impl Context {
    /// Compile an equivalence to an ordinary equality proof. This is not a
    /// host-side conversion of propositions: the explicit propext application
    /// and the original rule must survive into the checked transport term.
    pub(super) fn equivalence_rewrite_rule(
        &mut self,
        rule: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.tick()?;
        let ExprNode::App { f, a: right } = rule.type_.node() else {
            return Ok(rule);
        };
        let ExprNode::App { f: head, a: left } = f.node() else {
            return Ok(rule);
        };
        if !matches!(head.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["Iff"]) && levels.is_empty())
        {
            return Ok(rule);
        }
        let left = left.clone();
        let right = right.clone();
        // Resolving the actual declaration makes an absent propext a typed
        // refusal even when a later conversion could discard this proof.
        let propext = self.constant(&Name::from_components(["propext"]))?;
        Ok(Typed {
            value: app(propext.value, [left.clone(), right.clone(), rule.value]),
            type_: app(
                Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]),
                [Expr::sort(Level::zero()), left, right],
            ),
        })
    }

    /// A sufficient negative discrimination on types, not a conversion result.
    /// These outer forms cannot reduce into each other. Everything else (holes,
    /// aliases, lets, projections and stuck eliminators) goes to the full solver.
    /// Inductive applications must have their actual admitted arity; mere name
    /// spelling is never enough to classify an expression here.
    pub(super) fn rigid_rewrite_type_head(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<RigidTypeHead>, NatDefinitionElabError> {
        let mut head = expr;
        let mut arguments = 0_u64;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arguments = arguments
                        .checked_add(1)
                        .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                ExprNode::Sort { .. } if arguments == 0 => {
                    return Ok(Some(RigidTypeHead::Sort));
                }
                ExprNode::ForallE { .. } if arguments == 0 => {
                    return Ok(Some(RigidTypeHead::Forall));
                }
                ExprNode::FVar { id } if arguments == 0 && !self.has_matrix_aliases() => {
                    let rigid_sort_param = self.txn.lctx.find(id).is_some_and(|local| {
                        if local.value.is_some() {
                            return false;
                        }
                        let mut ty = &local.type_;
                        while let ExprNode::MData { expr, .. } = ty.node() {
                            ty = expr;
                        }
                        matches!(ty.node(), ExprNode::Sort { .. })
                    });
                    return Ok(rigid_sort_param.then(|| RigidTypeHead::FVar(id.clone())));
                }
                ExprNode::Const { name, levels } => {
                    let Some(fln_env::constants::ConstantInfo::Induct(family)) =
                        self.txn.env.find(name)
                    else {
                        return Ok(None);
                    };
                    return Ok((!family.is_unsafe
                        && levels.len() == family.base.level_params.len()
                        && arguments
                            == u64::from(family.num_params) + u64::from(family.num_indices))
                    .then(|| RigidTypeHead::Inductive(name.clone())));
                }
                _ => return Ok(None),
            }
        }
    }

    pub(super) fn rewrite_types_have_distinct_heads(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let (Some(actual), Some(expected)) = (
            self.rigid_rewrite_type_head(left)?,
            self.rigid_rewrite_type_head(right)?,
        ) else {
            return Ok(false);
        };
        Ok(actual != expected)
    }

    fn level_is_always_nonzero(&mut self, root: &Level) -> Result<bool, NatDefinitionElabError> {
        use fln_core::level::LevelView;
        let mut pending = vec![root.clone()];
        let mut kept = Vec::new();
        let mut visited = HashSet::new();
        while let Some(current) = pending.pop() {
            self.tick()?;
            match current.view() {
                LevelView::Succ(_) => return Ok(true),
                LevelView::Max(left, right) => {
                    if visited.insert((
                        std::ptr::from_ref(left) as usize,
                        std::ptr::from_ref(right) as usize,
                    )) {
                        pending.push(right.clone());
                        pending.push(left.clone());
                    }
                }
                LevelView::IMax(left, right) => {
                    if visited.insert((
                        std::ptr::from_ref(left) as usize,
                        std::ptr::from_ref(right) as usize,
                    )) {
                        pending.push(right.clone());
                    }
                }
                LevelView::MVar(id) => {
                    if visited.insert((std::ptr::from_ref(id) as usize, 0usize))
                        && let Some(assigned) = self.txn.universes.assignments().get(id).cloned()
                    {
                        pending.push(assigned);
                    }
                }
                LevelView::Zero | LevelView::Param(_) => {}
            }
            kept.push(current);
        }
        Ok(false)
    }

    fn level_is_always_zero(&mut self, root: &Level) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if root.is_always_zero() {
            return Ok(true);
        }
        if !root.has_mvar() {
            return Ok(false);
        }
        let remaining = crate::universe::DEFAULT_UNIVERSE_VISIT_LIMIT;
        let Ok(instantiated) = self.txn.universes.instantiate_with_limit(root, remaining) else {
            return Ok(false);
        };
        Ok(instantiated.is_always_zero())
    }

    /// Reject a Prop occurrence against a Type-valued carrier (and vice versa)
    /// before entering unification. Lean has no universe cumulativity, so `Sort 0`
    /// and `Sort (succ _)` are disjoint under every universe assignment; without
    /// this, a lambda-headed `Type u` rule (`List.cons_append_fun`) eta-expands
    /// a pending proof `?h x y` whose type is a defined proposition (`WellFoundedRelation.rel`).
    /// Returns `Ok(None)` when disjoint, or `Ok(Some((left_sort, right_sort)))` with
    /// the already-reconstructed sorts so the caller does not recompute them.
    fn rewrite_type_sorts_compatible(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<KnownTypePair>, NatDefinitionElabError> {
        if left == right {
            return Ok(Some((None, None)));
        }
        let left_raw = match self.syntactic_known_type(left)? {
            Some(ty) => Some(ty),
            None => self.known_type(left)?,
        };
        let right_raw = match self.syntactic_known_type(right)? {
            Some(ty) => Some(ty),
            None => self.known_type(right)?,
        };
        let (Some(mut left_sort), Some(mut right_sort)) = (left_raw.clone(), right_raw.clone())
        else {
            return Ok(Some((left_raw, right_raw)));
        };
        if !matches!(left_sort.node(), ExprNode::Sort { .. }) {
            left_sort = self.whnf_with_transparency(
                &left_sort,
                UnificationTransparency::Abbreviations,
                false,
            )?;
        }
        if !matches!(right_sort.node(), ExprNode::Sort { .. }) {
            right_sort = self.whnf_with_transparency(
                &right_sort,
                UnificationTransparency::Abbreviations,
                false,
            )?;
        }
        let (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) =
            (left_sort.node(), right_sort.node())
        else {
            return Ok(Some((left_raw, right_raw)));
        };
        let a = a.clone();
        let b = b.clone();
        if self.level_is_always_zero(&a)? && self.level_is_always_nonzero(&b)? {
            return Ok(None);
        }
        if self.level_is_always_nonzero(&a)? && self.level_is_always_zero(&b)? {
            return Ok(None);
        }
        Ok(Some((left_raw, right_raw)))
    }

    /// Reject an `apply` candidate only when its eventual conclusion and the
    /// target have different, stable outer heads. Telescope variables cannot
    /// change an admitted inductive head, so no premise holes are needed to
    /// detect that mismatch. A function target may match a partial application;
    /// aliases, projections and other uncertain conclusions need the solver.
    /// When `default_transparency` is set and the candidate's conclusion already
    /// has a rigid head (`Induct`/`Sort`), unfold a non-rigid target at Default
    /// transparency so e.g. `apply Prod.Lex.right` rejects `Nat.lt` immediately.
    pub(in crate::source::tactics) fn apply_conclusion_has_distinct_head_at(
        &mut self,
        type_: &Expr,
        target: &Expr,
        default_transparency: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut conclusion = type_;
        loop {
            self.tick()?;
            match conclusion.node() {
                ExprNode::ForallE { body, .. } => conclusion = body,
                ExprNode::MData { expr, .. } => conclusion = expr,
                _ => break,
            }
        }
        let Some(conclusion_head) = self.rigid_rewrite_type_head(conclusion)? else {
            return Ok(false);
        };
        let target_head = match self.rigid_rewrite_type_head(target)? {
            Some(head) => Some(head),
            None if default_transparency && conclusion_head != RigidTypeHead::Forall => {
                let unfolded =
                    self.whnf_with_transparency(target, UnificationTransparency::Default, true)?;
                self.rigid_rewrite_type_head(&unfolded)?
            }
            None => None,
        };
        let Some(target_head) = target_head else {
            return Ok(false);
        };
        if target_head == RigidTypeHead::Forall {
            return Ok(false);
        }
        Ok(conclusion_head != target_head)
    }

    #[allow(dead_code)]
    pub(in crate::source::tactics) fn apply_conclusion_has_distinct_head(
        &mut self,
        type_: &Expr,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.apply_conclusion_has_distinct_head_at(type_, target, false)
    }

    /// Inspect the type skeleton after EXACTLY the supplied arguments. A bare
    /// constant or partial application can still be function-valued; stripping
    /// its entire telescope would falsely discard rewrites of that function.
    /// Only the stable outer constructors recognized by rigid_rewrite_type_head
    /// are used. A bare result type parameter selects its exact supplied
    /// argument; applied motives, aliases, and redexes stay unknown. This filter
    /// neither unfolds a definition nor infers a caller's argument types.
    pub(super) fn rigid_rewrite_constant_result(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<RigidTypeHead>, NatDefinitionElabError> {
        let mut head = expression;
        let mut arguments = 0_u64;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arguments = arguments
                        .checked_add(1)
                        .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        let mut result = match head.node() {
            ExprNode::Const { name, levels } => {
                let Some(info) = self.txn.env.find(name) else {
                    return Ok(None);
                };
                let base = info.constant_val();
                if levels.len() != base.level_params.len() {
                    return Ok(None);
                }
                base.type_.clone()
            }
            ExprNode::FVar { id } => {
                let Some(local) = self.txn.lctx.find(id) else {
                    return Ok(None);
                };
                if local.type_.has_expr_mvar() {
                    return Ok(None);
                }
                local.type_.clone()
            }
            ExprNode::Sort { .. } | ExprNode::ForallE { .. } if arguments == 0 => {
                return Ok(Some(RigidTypeHead::Sort));
            }
            ExprNode::Lam { .. } if arguments == 0 => {
                return Ok(Some(RigidTypeHead::Forall));
            }
            _ => return Ok(None),
        };
        while arguments != 0 {
            self.tick()?;
            match result.node() {
                ExprNode::ForallE { body, .. } => {
                    result = body.clone();
                    arguments -= 1;
                }
                ExprNode::MData { expr, .. } => result = expr.clone(),
                // Overapplication and reducible/unknown telescope tails must
                // go to ordinary type reconstruction, never guessed arity.
                _ => return Ok(None),
            }
        }
        let mut result_head = &result;
        while let ExprNode::MData { expr, .. } = result_head.node() {
            self.tick()?;
            result_head = expr;
        }
        if let ExprNode::BVar { idx } = result_head.node() {
            // The telescope's last consumed binder has index zero. Walk the
            // actual application spine in the same order; never guess the
            // carrier of a polymorphic constant (including numeric methods).
            let mut applied = expression;
            let mut remaining = *idx;
            loop {
                self.tick()?;
                match applied.node() {
                    ExprNode::MData { expr, .. } => applied = expr,
                    ExprNode::App { f, a } => {
                        if remaining == 0 {
                            return self.rigid_rewrite_type_head(a);
                        }
                        remaining -= 1;
                        applied = f;
                    }
                    _ => return Ok(None),
                }
            }
        }
        self.rigid_rewrite_type_head(result_head)
    }

    pub(in crate::source::tactics) fn rewrite_trial(&self) -> Self {
        self.clone()
    }

    /// Retain the cost of unsuccessful alternatives without retaining their
    /// semantic state. Every trial begins at the already charged parent budget.
    pub(in crate::source::tactics) fn charge_rewrite_trial(&mut self, trial: &Self) {
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.txn.adopt_checked_locals(&trial.txn);
        self.synth_instance_cache = trial.synth_instance_cache.clone();
    }

    pub(super) fn rewrite_nonmatch(error: &NatDefinitionElabError) -> bool {
        if let NatDefinitionElabError::Inference(SourceInferenceError::ConversionRefused(verdict)) =
            error
        {
            return matches!(
                verdict.as_ref(),
                Verdict::Rejected {
                    class: fln_kernel::verdict::RejectClass::NotDefEq,
                    ..
                }
            );
        }
        let NatDefinitionElabError::Inference(SourceInferenceError::Unification(error)) = error
        else {
            return false;
        };
        match error.as_ref() {
            UnificationError::Deferred(_)
            | UnificationError::NatOffsetMismatch
            | UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. }) => true,
            UnificationError::AssignmentCheck { outcome, .. } => {
                matches!(
                    outcome.as_ref(),
                    Outcome::Complete(Verdict::Rejected { .. })
                )
            }
            _ => false,
        }
    }

    /// Queue a selection equation and its universe-typing obligations without
    /// first running ordinary source inference. `constrain` flushes immediately
    /// and may retry at Default transparency before a selection marker exists.
    /// That can unfold an irrelevant rule or change which occurrence it matches.
    fn queue_rewrite_selection_with_types(
        &mut self,
        left: &Expr,
        right: &Expr,
        known_left: Option<Option<Expr>>,
        known_right: Option<Option<Expr>>,
        rewrite: bool,
    ) -> Result<(), NatDefinitionElabError> {
        self.tick()?;
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        let equation = if rewrite {
            SourceEquation::rewrite_selection
        } else {
            SourceEquation::selection
        };
        let a = match known_left {
            Some(known) => known,
            None => self.known_type(&left)?,
        };
        let b = match known_right {
            Some(known) => known,
            None => self.known_type(&right)?,
        };
        if let (Some(a), Some(b)) = (a, b)
            && (a.has_level_mvar() || b.has_level_mvar())
        {
            self.equations.push(equation(a, b));
        }
        self.equations.push(equation(left, right));
        Ok(())
    }

    /// Match the term and its type in ONE selection-policy transaction. Even
    /// ground equations must be established before a rule can be selected.
    /// `rewrite` is `rw`'s query, the pin's `kabstract` `isDefEq` under
    /// `Rewrite.Config` (reducible, offset constraints); otherwise `instances`.
    /// O(1) type lookup for an already-elaborated mvar-free term when the
    /// result type is syntactically determined by its head without inspecting
    /// argument types (literals, sorts, locals, constants, or constant
    /// applications whose declared codomain after `k` `ForallE` binders is
    /// closed, a bound argument `BVar(i)`, or `f (BVar i)` with closed `f`).
    /// Returns `None` whenever full `known_type` inference is needed.
    fn syntactic_known_type(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut cur = expr;
        while let ExprNode::MData { expr: inner, .. } = cur.node() {
            cur = inner;
        }
        if cur.has_loose_bvars() || cur.has_expr_mvar() || cur.has_level_mvar() {
            return Ok(None);
        }
        match cur.node() {
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } => Ok(Some(Expr::const_(
                Name::from_components(["Nat"]),
                Vec::new(),
            ))),
            ExprNode::Lit {
                literal: Literal::Str(_),
            } => Ok(Some(Expr::const_(
                Name::from_components(["String"]),
                Vec::new(),
            ))),
            ExprNode::Sort { level } => Ok(Level::succ(level.clone()).ok().map(Expr::sort)),
            ExprNode::FVar { id } => Ok(self
                .txn
                .lctx
                .find(id)
                .filter(|l| !l.type_.has_expr_mvar() && !l.type_.has_level_mvar())
                .map(|l| l.type_.clone())),
            ExprNode::Const { name, levels } => {
                let Some(info) = self.txn.env.find(name) else {
                    return Ok(None);
                };
                let val = info.constant_val();
                if levels.len() != val.level_params.len() {
                    return Ok(None);
                }
                if val.level_params.is_empty() {
                    Ok(Some(val.type_.clone()))
                } else {
                    let ty = val.type_.clone();
                    let params = val.level_params.clone();
                    Ok(Some(self.instantiate_params(&ty, &params, levels)?))
                }
            }
            ExprNode::App { .. } => {
                let mut head = cur;
                let mut args_rev = Vec::new();
                while let ExprNode::App { f, a } = head.node() {
                    args_rev.push(a);
                    head = f;
                }
                while let ExprNode::MData { expr: inner, .. } = head.node() {
                    head = inner;
                }
                let ExprNode::Const { name, levels } = head.node() else {
                    return Ok(None);
                };
                let Some(info) = self.txn.env.find(name) else {
                    return Ok(None);
                };
                let val = info.constant_val();
                if levels.len() != val.level_params.len() {
                    return Ok(None);
                }
                let k = args_rev.len();
                let mut ret = &val.type_;
                for _ in 0..k {
                    while let ExprNode::MData { expr: inner, .. } = ret.node() {
                        ret = inner;
                    }
                    let ExprNode::ForallE { body, .. } = ret.node() else {
                        return Ok(None);
                    };
                    ret = body;
                }
                while let ExprNode::MData { expr: inner, .. } = ret.node() {
                    ret = inner;
                }
                if !ret.has_loose_bvars() {
                    if let ExprNode::Sort { level } = ret.node()
                        && level.is_always_zero()
                    {
                        return Ok(Some(Expr::sort(Level::zero())));
                    }
                    if val.level_params.is_empty() {
                        return Ok(Some(ret.clone()));
                    }
                    let ty = ret.clone();
                    let params = val.level_params.clone();
                    return Ok(Some(self.instantiate_params(&ty, &params, levels)?));
                }
                match ret.node() {
                    ExprNode::BVar { idx } => Ok(usize::try_from(*idx)
                        .ok()
                        .and_then(|offset| args_rev.get(offset))
                        .map(|arg| (*arg).clone())),
                    ExprNode::App { f, a } if !f.has_loose_bvars() => {
                        if let ExprNode::BVar { idx } = a.node()
                            && let Some(&arg) = usize::try_from(*idx)
                                .ok()
                                .and_then(|offset| args_rev.get(offset))
                        {
                            let f_inst = if val.level_params.is_empty() {
                                f.clone()
                            } else {
                                let f_owned = f.clone();
                                let params = val.level_params.clone();
                                self.instantiate_params(&f_owned, &params, levels)?
                            };
                            Ok(Some(Expr::app(f_inst, arg.clone())))
                        } else {
                            Ok(None)
                        }
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn match_rewrite_occurrence(
        &mut self,
        pattern: &Expr,
        alpha: &Expr,
        occurrence: &Expr,
        rewrite: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.match_same_shape(pattern, alpha, occurrence)? {
            return Ok(true);
        }
        self.match_by_unification(pattern, alpha, occurrence, rewrite)
    }

    fn match_by_unification(
        &mut self,
        pattern: &Expr,
        alpha: &Expr,
        occurrence: &Expr,
        rewrite: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        // Sorts, dependent function types and saturated admitted inductives
        // are rigid as terms too. Distinct heads cannot become equal through
        // conversion; avoid inferring and solving that impossible occurrence.
        if self.rewrite_types_have_distinct_heads(pattern, occurrence)? {
            return Ok(false);
        }
        if let (Some(actual), Some(expected)) = (
            self.rigid_rewrite_constant_result(occurrence)?,
            self.rigid_rewrite_type_head(alpha)?,
        ) && actual != expected
        {
            return Ok(false);
        }
        let Some(type_) = (match self.syntactic_known_type(occurrence)? {
            Some(ty) => Some(ty),
            None => self.known_type(occurrence)?,
        }) else {
            return Ok(false);
        };
        // In a dependent recursor, most visited subterms are types, proofs or
        // partially applied functions, not values of the rule's carrier type.
        // Do not unify their large proof terms after their types already have
        // irreconcilable rigid heads. This accepts nothing and assigns no hole.
        if self.rewrite_types_have_distinct_heads(&type_, alpha)? {
            return Ok(false);
        }
        if self.rewrite_type_sorts_compatible(&type_, alpha)?.is_none() {
            return Ok(false);
        }
        if self.is_unwrapped_lambda(pattern)? && !self.is_unwrapped_lambda(occurrence)? {
            // `isDefEqEta` (vendored `Lean/Meta/ExprDefEq.lean:176-184`) only
            // eta-expands a non-lambda occurrence when `whnfD (inferType b)` is
            // `.forallE`; reject defined non-function types before `unify` opens
            // the lambda body against an incompatible value or metavariable spine.
            let reduced_type =
                self.whnf_with_transparency(&type_, UnificationTransparency::Default, true)?;
            if self
                .rigid_rewrite_type_head(&reduced_type)?
                .is_some_and(|head| head != RigidTypeHead::Forall)
            {
                return Ok(false);
            }
        }
        // Mirror the pin's `MVarId.rewrite` (`Lean/Meta/Tactic/Rewrite.lean:47,59`)
        // and `Simp/Rewrite.lean:119` (`withSimpMetaConfig <| isDefEq lhs e`):
        // match `occurrence =?= pattern` first at selection transparency, and check
        // the motive carrier type (`type_ =?= alpha`, e.g. `ExceptT ε m α =?= m (Except ε α)`
        // or `m α =?= m (stM m (ReaderT ρ m) α)`) at default transparency only after
        // the occurrence matches, rolling back atomically on failure.
        let before = self.rewrite_trial();
        self.queue_rewrite_selection_with_types(
            occurrence,
            pattern,
            Some(Some(type_.clone())),
            Some(Some(alpha.clone())),
            rewrite,
        )?;
        let matched = self.flush(true).and_then(|()| {
            let actual = self.instantiate(&type_)?;
            let expected = self.instantiate(alpha)?;
            if self.rewrite_same(&actual, &expected)? {
                Ok(())
            } else {
                self.constrain(&actual, &expected)?;
                self.flush(true)
            }
        });
        if let Err(error) = matched {
            let mut restored = before;
            restored.txn.budget.heartbeats_consumed = self.txn.budget.heartbeats_consumed;
            restored.txn.adopt_checked_locals(&self.txn);
            restored.synth_instance_cache = self.synth_instance_cache.clone();
            *self = restored;
            return Err(error);
        }
        Ok(true)
    }

    fn discharge_rewrite_premises(
        &mut self,
        holes: &[MVarId],
        selected_rules: &[SimpRule<'_>],
        post_index: Option<&super::simplify::PostRuleIndex>,
        mut failed_discharges: Option<super::simplify::FailedDischargeCache<'_>>,
    ) -> Result<bool, NatDefinitionElabError> {
        loop {
            let before = self.txn.mvars.assignments().len();
            for id in holes {
                self.tick()?;
                if self.txn.mvars.is_assigned(id) || self.instance_goals.contains(id) {
                    continue;
                }
                let raw = self
                    .txn
                    .mvars
                    .get_decl(id)
                    .expect("rule parameter was declared")
                    .type_
                    .clone();
                let target = self.instantiate(&raw)?;
                // Simp may discharge a proposition fixed by the match, or a
                // quantified equality premise whose open RHS metavariable is
                // determined directly by reflexivity (e.g. `map_subtype`'s
                // `∀ x h, f ⟨x, h⟩ = ?g x` solving `?g := fun x => x`).
                if target.has_expr_mvar() || target.has_level_mvar() {
                    if let Some(value) = self.discharge_open_rfl_premise(&target)? {
                        self.txn
                            .assign_mvar(
                                id.clone(),
                                value,
                                AssignmentJustification::Tactic {
                                    tactic_name: Name::from_components(["rewrite", "discharge"]),
                                },
                            )
                            .map_err(|e| {
                                failure(SourceInferenceError::Unification(Box::new(
                                    UnificationError::Metavariable(e),
                                )))
                            })?;
                    }
                    continue;
                }
                let Some(universe) = self.known_type(&target)? else {
                    continue;
                };
                let universe = self.whnf(&universe)?;
                // Data parameters are inferred by the occurrence match, never
                // guessed from a value mentioned in the selected simp set.
                // Reconstructed forall sorts retain raw imax levels. The pin's
                // isProp tests whether that level is always zero, not its shape.
                if !matches!(universe.node(), ExprNode::Sort { level } if level.is_always_zero()) {
                    continue;
                }
                let value = self.simp_discharge_premise(
                    id,
                    &target,
                    selected_rules,
                    post_index,
                    failed_discharges
                        .as_mut()
                        .map(super::simplify::FailedDischargeCache::reborrow),
                )?;
                if let Some(value) = value {
                    self.txn
                        .assign_mvar(
                            id.clone(),
                            value,
                            AssignmentJustification::Tactic {
                                tactic_name: Name::from_components(["rewrite", "discharge"]),
                            },
                        )
                        .map_err(|e| {
                            failure(SourceInferenceError::Unification(Box::new(
                                UnificationError::Metavariable(e),
                            )))
                        })?;
                }
            }
            if holes.iter().all(|id| self.txn.mvars.is_assigned(id)) {
                return Ok(true);
            }
            if self.txn.mvars.assignments().len() == before {
                return Ok(false);
            }
        }
    }

    /// Discharge a quantified equality premise whose RHS contains an open
    /// metavariable determined by reflexivity at reducible transparency
    /// (e.g. `map_subtype`'s `∀ x h, Subtype.val ⟨x, h⟩ = ?g x` solving
    /// `?g := fun x => x`). Commits only if unification solves cleanly and
    /// yields a closed reflexivity proof; otherwise rolls back completely.
    fn discharge_open_rfl_premise(
        &mut self,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut peek = target;
        while let ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } = peek.node()
        {
            peek = body;
        }
        let mut peek_head = peek;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = peek_head.node() {
            peek_head = f;
        }
        match peek_head.node() {
            ExprNode::MVar { .. } => {}
            ExprNode::Const { name, .. } if *name == Name::from_components(["Eq"]) => {}
            _ => return Ok(None),
        }
        let mut trial = self.rewrite_trial();
        let saved_lctx = trial.txn.lctx.clone();
        let attempt = (|| {
            let mut body = trial.instantiate(target)?;
            let mut locals = Vec::new();
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: inner,
                binder_info,
            } = body.node()
            {
                trial.tick()?;
                let domain = trial.instantiate(binder_type)?;
                let id = FVarId(trial.fresh_name()?);
                let decl = trial
                    .txn
                    .lctx
                    .add_param(id.clone(), binder_name.clone(), domain, *binder_info)
                    .clone();
                locals.push(decl);
                body = trial.substitute(inner, &Expr::fvar(id))?;
            }
            let Some((u, alpha, lhs, rhs)) = equality_target(&body) else {
                return Ok(None);
            };
            // Require one side to be expression-mvar-free and the other to carry
            // an open metavariable so unconstrained `?a = ?b` is never guessed.
            if lhs.has_expr_mvar() == rhs.has_expr_mvar() {
                return Ok(None);
            }
            let lhs = trial.whnf_with_transparency(
                &lhs,
                UnificationTransparency::Abbreviations,
                false,
            )?;
            let rhs = trial.whnf_with_transparency(
                &rhs,
                UnificationTransparency::Abbreviations,
                false,
            )?;
            let mut budget = UnificationBudget::new(trial.kernel);
            budget.transparency = UnificationTransparency::Abbreviations;
            budget.zeta_delta = false;
            match trial.txn.unify(&lhs, &rhs, budget) {
                Ok(report) => {
                    assert!(report.awakened.is_empty(), "private source queue");
                }
                Err(UnificationError::Deferred(_))
                | Err(UnificationError::Metavariable(MetavarError::OccursCheckFailed { .. })) => {
                    return Ok(None);
                }
                Err(UnificationError::AssignmentCheck { outcome, .. })
                    if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. })) =>
                {
                    return Ok(None);
                }
                Err(err) => {
                    return Err(failure(SourceInferenceError::Unification(Box::new(err))));
                }
            }
            let u = trial.txn.universes.instantiate(&u).map_err(|err| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Universe(err),
                )))
            })?;
            let alpha = trial.instantiate(&alpha)?;
            let lhs = trial.instantiate(&lhs)?;
            let rhs = trial.instantiate(&rhs)?;
            if alpha.has_expr_mvar() || lhs.has_expr_mvar() || rhs.has_expr_mvar() {
                return Ok(None);
            }
            let mut proof = Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["Eq", "refl"]), vec![u]),
                    alpha,
                ),
                lhs,
            );
            for local in locals.iter().rev() {
                trial.tick()?;
                let domain = trial.instantiate(&local.type_)?;
                if domain.has_expr_mvar() {
                    return Ok(None);
                }
                proof = proof
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                proof = Expr::lam(local.user_name.clone(), domain, proof, local.binder_info);
            }
            Ok(Some(proof))
        })();
        trial.txn.lctx = saved_lctx;
        self.charge_rewrite_trial(&trial);
        match attempt? {
            Some(proof) => {
                *self = trial;
                Ok(Some(proof))
            }
            None => Ok(None),
        }
    }

    /// Instantiate a rule afresh at the first eligible occurrence. Traversal
    /// order is explicit: rewriting searches outside-in, simplification inside-out.
    /// Bound-variable occurrences needing a newly opened binder are not guessed.
    pub(in crate::source) fn instantiate_rewrite_rule_occs(
        &mut self,
        rule: Typed,
        target: &Expr,
        reverse: bool,
        inside_out: bool,
        selected_rules: &[SimpRule<'_>],
        occs: &RewriteOccs,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        self.instantiate_rewrite_rule_with_scope(
            rule,
            target,
            reverse,
            inside_out,
            selected_rules,
            Occurrences::Every,
            occs,
            None,
            None,
        )
    }

    /// Mirror `SimpTheorems.preprocess`'s `And`-splitting
    /// (`Lean/Meta/Tactic/Simp/SimpTheorems.lean:380`): a rule of type
    /// `∀ xs, P ∧ Q` splits into `(fun xs => (e xs).1 : ∀ xs, P)` and
    /// `(fun xs => (e xs).2 : ∀ xs, Q)` recursively (up to a bounded limit).
    /// Returns `None` if the conclusion is not a conjunction.
    pub(super) fn split_simp_conjunction(
        &mut self,
        rule: &Typed,
    ) -> Result<Option<Vec<Typed>>, NatDefinitionElabError> {
        const MAX_CONJUNCTS: usize = 32;
        if rule.value.has_loose_bvars() {
            return Ok(None);
        }
        let and_name = Name::from_components(["And"]);
        type Conjunction = (Vec<(Name, Expr, BinderInfo)>, Expr, Expr);
        let peel_and = |type_: &Expr| -> Option<Conjunction> {
            let mut binders = Vec::new();
            let mut body = type_;
            loop {
                match body.node() {
                    ExprNode::MData { expr, .. } => body = expr,
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body: next,
                        binder_info,
                    } => {
                        binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                        body = next;
                    }
                    _ => break,
                }
            }
            let ExprNode::App { f, a: right } = body.node() else {
                return None;
            };
            let mut f_clean = f;
            while let ExprNode::MData { expr, .. } = f_clean.node() {
                f_clean = expr;
            }
            let ExprNode::App { f: head, a: left } = f_clean.node() else {
                return None;
            };
            let mut head_clean = head;
            while let ExprNode::MData { expr, .. } = head_clean.node() {
                head_clean = expr;
            }
            if matches!(head_clean.node(), ExprNode::Const { name, .. } if name == &and_name) {
                Some((binders, left.clone(), right.clone()))
            } else {
                None
            }
        };
        let root_type = if rule.type_.has_expr_mvar() {
            self.instantiate(&rule.type_)?
        } else {
            rule.type_.clone()
        };
        let Some((binders, left_ty, right_ty)) = peel_and(&root_type) else {
            return Ok(None);
        };
        let make_proj = |value: &Expr,
                         binders: &[(Name, Expr, BinderInfo)],
                         idx: u64,
                         proj_ty: Expr|
         -> Result<Typed, NatDefinitionElabError> {
            let k = binders.len();
            let mut applied = value.clone();
            for i in 0..k {
                let bvar_idx =
                    u32::try_from(k - 1 - i).map_err(|_| failure(SourceInferenceError::Scope))?;
                let bvar =
                    Expr::bvar(bvar_idx).map_err(|_| failure(SourceInferenceError::Scope))?;
                applied = Expr::app(applied, bvar);
            }
            let mut proj_val = Expr::proj(and_name.clone(), idx, applied);
            let mut full_ty = proj_ty;
            for (name, ty, info) in binders.iter().rev() {
                proj_val = Expr::lam(name.clone(), ty.clone(), proj_val, *info);
                full_ty = Expr::forall_e(name.clone(), ty.clone(), full_ty, *info);
            }
            Ok(Typed {
                value: proj_val,
                type_: full_ty,
            })
        };
        let mut out = Vec::new();
        let mut stack = vec![
            make_proj(&rule.value, &binders, 1, right_ty)?,
            make_proj(&rule.value, &binders, 0, left_ty)?,
        ];
        while let Some(current) = stack.pop() {
            self.tick()?;
            if out.len() + stack.len() < MAX_CONJUNCTS
                && let Some((sub_binders, sub_left, sub_right)) = peel_and(&current.type_)
            {
                stack.push(make_proj(&current.value, &sub_binders, 1, sub_right)?);
                stack.push(make_proj(&current.value, &sub_binders, 0, sub_left)?);
            } else {
                out.push(current);
            }
        }
        Ok(Some(out))
    }

    /// Try `rule` in the selected simplification phase at nodes admitted by
    /// its rewrite key (`simp_rule_node_key`), as in the pin's discrimination tree.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instantiate_simp_rule(
        &mut self,
        rule: Typed,
        target: &Expr,
        reverse: bool,
        post: bool,
        selected_rules: &[SimpRule<'_>],
        node_key: Option<&super::simplify::SimpKey>,
        post_index: Option<&super::simplify::PostRuleIndex>,
        mut failed_discharges: Option<super::simplify::FailedDischargeCache<'_>>,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        if let Some(conjuncts) = self.split_simp_conjunction(&rule)? {
            let saved_limit = self.simp_reach_limit;
            let mut best: Option<(Self, RewriteMatch)> = None;
            for conjunct in conjuncts {
                self.tick()?;
                let mut trial = self.rewrite_trial();
                trial.simp_reach_limit = saved_limit;
                if !post {
                    trial.require_unconditional_pre_rule(&conjunct.type_, reverse)?;
                }
                let found = trial.instantiate_rewrite_rule_with_scope(
                    conjunct,
                    target,
                    reverse,
                    true,
                    selected_rules,
                    if post {
                        Occurrences::Every
                    } else {
                        Occurrences::Pre(None)
                    },
                    &RewriteOccs::All,
                    post_index,
                    failed_discharges
                        .as_mut()
                        .map(super::simplify::FailedDischargeCache::reborrow),
                )?;
                self.charge_rewrite_trial(&trial);
                if let Some(matched) = found {
                    if !post {
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        self.simp_reach_limit = None;
                        return Ok(Some(matched));
                    }
                    let replace = match &best {
                        None => true,
                        Some((_, current)) => matched.position < current.position,
                    };
                    if replace {
                        best = Some((trial, matched));
                    }
                }
            }
            self.simp_reach_limit = None;
            if let Some((winner, matched)) = best {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = winner;
                self.txn.budget.heartbeats_consumed = spent;
                return Ok(Some(matched));
            }
            return Ok(None);
        }
        if !post {
            self.require_unconditional_pre_rule(&rule.type_, reverse)?;
        }
        self.instantiate_rewrite_rule_with_scope(
            rule,
            target,
            reverse,
            true,
            selected_rules,
            if post {
                node_key.map_or(Occurrences::Every, Occurrences::Admitted)
            } else {
                Occurrences::Pre(node_key)
            },
            &RewriteOccs::All,
            post_index,
            failed_discharges,
        )
    }

    /// A constant applied to every telescope variable exactly once matches
    /// independently of its children's normal forms. Its checked replacement
    /// may erase, duplicate or rebuild those arguments: the pin revisits that
    /// result before descending (`Simp/Main.lean`, `simpLoop`'s `.visit` branch).
    /// Matching supplies every parameter, so no premise search can run in an
    /// argument that the replacement discards.
    /// A structured or nonlinear pattern can start matching only after child
    /// simplification; it still needs interleaved pre/children/post traversal.
    pub(super) fn require_unconditional_pre_rule(
        &mut self,
        statement: &Expr,
        reverse: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let unsupported = || {
            error(TacticError::SimpSetUnsupported(
                "pre-order theorem outside the unconditional linear-pattern profile",
            ))
        };
        let mut body = statement;
        let mut binders = 0u32;
        loop {
            self.tick()?;
            match body.node() {
                ExprNode::MData { expr, .. } => body = expr,
                ExprNode::ForallE { body: next, .. } => {
                    binders = binders.checked_add(1).ok_or_else(unsupported)?;
                    body = next;
                }
                _ => break,
            }
        }
        let (_, _, left, right) = equality_target(body).ok_or_else(unsupported)?;
        let pattern = if reverse { right } else { left };
        let mut head = &pattern;
        let mut variables = HashSet::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr,
                ExprNode::App { f, a } => {
                    let ExprNode::BVar { idx } = a.node() else {
                        return Err(unsupported());
                    };
                    if *idx >= binders || !variables.insert(*idx) {
                        return Err(unsupported());
                    }
                    head = f;
                }
                ExprNode::Const { .. } if variables.len() == binders as usize => return Ok(()),
                _ => return Err(unsupported()),
            }
        }
    }

    /// Match a simp rule at `target`'s root only, returning its instantiation with its
    /// propositional premises open (`RewriteMatch::premises`) and without the no-change test:
    /// the caller discharges them as the pin's simplifier does and judges the result itself.
    pub(super) fn instantiate_simp_rule_at_root(
        &mut self,
        rule: Typed,
        target: &Expr,
        reverse: bool,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        if let Some(conjuncts) = self.split_simp_conjunction(&rule)? {
            for conjunct in conjuncts {
                self.tick()?;
                let mut trial = self.rewrite_trial();
                if let Some(matched) = trial.instantiate_rewrite_rule_with_scope(
                    conjunct,
                    target,
                    reverse,
                    true,
                    &[],
                    Occurrences::RootDeferred,
                    &RewriteOccs::All,
                    None,
                    None,
                )? {
                    *self = trial;
                    return Ok(Some(matched));
                }
                self.charge_rewrite_trial(&trial);
            }
            return Ok(None);
        }
        self.instantiate_rewrite_rule_with_scope(
            rule,
            target,
            reverse,
            true,
            &[],
            Occurrences::RootDeferred,
            &RewriteOccs::All,
            None,
            None,
        )
    }

    /// Match a post-order simp rule at `node`'s root only, discharging its
    /// premises against `selected_rules` and checking no-change / level scope
    /// identically to `instantiate_simp_rule`, without re-traversing `node`'s
    /// children. Used by the node-first post-order dispatch in `simplify.rs`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instantiate_simp_rule_at_node(
        &mut self,
        rule: Typed,
        node: &Expr,
        reverse: bool,
        selected_rules: &[SimpRule<'_>],
        post_index: Option<&super::simplify::PostRuleIndex>,
        mut failed_discharges: Option<super::simplify::FailedDischargeCache<'_>>,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        if let Some(conjuncts) = self.split_simp_conjunction(&rule)? {
            for conjunct in conjuncts {
                self.tick()?;
                let mut trial = self.rewrite_trial();
                let found = trial.instantiate_rewrite_rule_with_scope(
                    conjunct,
                    node,
                    reverse,
                    true,
                    selected_rules,
                    Occurrences::Root,
                    &RewriteOccs::All,
                    post_index,
                    failed_discharges
                        .as_mut()
                        .map(super::simplify::FailedDischargeCache::reborrow),
                )?;
                self.charge_rewrite_trial(&trial);
                if let Some(matched) = found {
                    let spent = self.txn.budget.heartbeats_consumed;
                    *self = trial;
                    self.txn.budget.heartbeats_consumed = spent;
                    return Ok(Some(matched));
                }
            }
            return Ok(None);
        }
        self.instantiate_rewrite_rule_with_scope(
            rule,
            node,
            reverse,
            true,
            selected_rules,
            Occurrences::Root,
            &RewriteOccs::All,
            post_index,
            failed_discharges,
        )
    }

    pub(in crate::source) fn instantiate_dsimp_rule(
        &mut self,
        rule: Typed,
        target: &Expr,
        reverse: bool,
        post: bool,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        self.instantiate_rewrite_rule_with_scope(
            rule,
            target,
            reverse,
            true,
            &[],
            if post {
                Occurrences::Root
            } else {
                Occurrences::PreRoot
            },
            &RewriteOccs::All,
            None,
            None,
        )
    }

    /// Fast syntactic first-order pre-check for permutation rules (`Int.add_comm`,
    /// `Int.add_left_comm`, `Nat.add_comm`, `Nat.mul_comm`, ...) before running full
    /// unification and K1 assignment checks. When `pattern` has a non-reducible
    /// constant head and matches `term` structurally node-for-node (binding every
    /// rule hole appearing in `rhs`), unification can only assign those exact
    /// subterms (or fail). Evaluating `simp_ac_lt(rhs, term)` first rejects
    /// non-decreasing permutations immediately without paying wasted K1 checks.
    /// Returns:
    /// - `Ok(Some((false, None)))`: provably rejected (`noop` or `!acLt`).
    /// - `Ok(Some((true, Some(rhs))))`: provably decreasing for this exact `rhs`.
    /// - `Ok(None)`: pattern did not match syntactically; fall through to full unify.
    fn syntactic_perm_aclt_precheck(
        &mut self,
        pattern: &Expr,
        rule_type: &Expr,
        reverse: bool,
        term: &Expr,
        holes: &[MVarId],
    ) -> Result<Option<(bool, Option<Expr>)>, NatDefinitionElabError> {
        if term.has_expr_mvar() || term.has_level_mvar() {
            return Ok(None);
        }
        let Some((_, _, eq_lhs, eq_rhs)) = equality_target(rule_type) else {
            return Ok(None);
        };
        let replacement_template = if reverse { eq_lhs } else { eq_rhs };
        if replacement_template.has_level_mvar() {
            return Ok(None);
        }
        let mut head = pattern;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
            head = f;
        }
        let ExprNode::Const {
            name: head_name, ..
        } = head.node()
        else {
            return Ok(None);
        };
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut head_is_reducible_proj = false;
        if table.status(head_name) == crate::reducibility::Reducibility::Reducible {
            let is_class_proj = matches!(
                self.txn.env.find(head_name),
                Some(ConstantInfo::Defn(def))
                    if crate::records::projection::generated_projection(
                        &self.txn.env,
                        def,
                        || Ok::<(), NatDefinitionElabError>(()),
                    )
                    .ok()
                    .flatten()
                    .is_some()
            );
            if !is_class_proj {
                return Ok(None);
            }
            head_is_reducible_proj = true;
        }
        // Structural syntactic match of `pattern` against `term`.
        let mut subst: Vec<(&MVarId, &Expr)> = Vec::with_capacity(holes.len());
        let mut stack = vec![(pattern, term)];
        while let Some((mut pat, mut occ)) = stack.pop() {
            self.tick()?;
            while let ExprNode::MData { expr, .. } = pat.node() {
                pat = expr;
            }
            while let ExprNode::MData { expr, .. } = occ.node() {
                occ = expr;
            }
            if pat.allocation_identity() == occ.allocation_identity() {
                continue;
            }
            if let ExprNode::MVar { id } = pat.node() {
                if !holes.contains(id) {
                    return Ok(None);
                }
                if let Some((_, existing)) = subst.iter().find(|(k, _)| *k == id) {
                    if existing.allocation_identity() != occ.allocation_identity() {
                        return Ok(None);
                    }
                } else {
                    subst.push((id, occ));
                }
                continue;
            }
            match (pat.node(), occ.node()) {
                (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
                    stack.push((a1, a2));
                    stack.push((f1, f2));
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
                ) if n1 == n2
                    && l1.len() == l2.len()
                    && l1.iter().zip(l2).all(|(a, b)| !a.has_mvar() && a == b) => {}
                (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) if a == b => {}
                (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) if a == b => {}
                (ExprNode::Sort { level: a }, ExprNode::Sort { level: b })
                    if !a.has_mvar() && a == b => {}
                _ => return Ok(None),
            }
        }
        fn subst_expr(
            expr: &Expr,
            subst: &[(&MVarId, &Expr)],
            memo: &mut HashMap<usize, Expr>,
        ) -> Option<Expr> {
            if !expr.has_expr_mvar() {
                return Some(expr.clone());
            }
            if let Some(cached) = memo.get(&expr.allocation_identity()) {
                return Some(cached.clone());
            }
            let out = match expr.node() {
                ExprNode::MVar { id } => {
                    let (_, val) = subst.iter().find(|(k, _)| *k == id)?;
                    (*val).clone()
                }
                ExprNode::App { f, a } => {
                    Expr::app(subst_expr(f, subst, memo)?, subst_expr(a, subst, memo)?)
                }
                ExprNode::MData { data, expr: inner } => {
                    Expr::mdata(data.clone(), subst_expr(inner, subst, memo)?)
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr: inner,
                } => Expr::proj(struct_name.clone(), *idx, subst_expr(inner, subst, memo)?),
                _ => return None,
            };
            memo.insert(expr.allocation_identity(), out.clone());
            Some(out)
        }
        if head_is_reducible_proj && subst.len() != holes.len() {
            return Ok(None);
        }
        let mut memo = HashMap::new();
        let Some(candidate_rhs) = subst_expr(&replacement_template, &subst, &mut memo) else {
            return Ok(None);
        };
        if !self.simp_allow_root_noop && self.rewrite_same(term, &candidate_rhs)? {
            return Ok(Some((false, None)));
        }
        if !self.simp_ac_lt(&candidate_rhs, term)? {
            return Ok(Some((false, None)));
        }
        Ok(Some((true, Some(candidate_rhs))))
    }

    #[allow(clippy::too_many_arguments)]
    fn instantiate_rewrite_rule_with_scope(
        &mut self,
        mut rule: Typed,
        target: &Expr,
        reverse: bool,
        inside_out: bool,
        selected_rules: &[SimpRule<'_>],
        occurrences: Occurrences<'_>,
        occs: &RewriteOccs,
        post_index: Option<&super::simplify::PostRuleIndex>,
        mut failed_discharges: Option<super::simplify::FailedDischargeCache<'_>>,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        let global_index = inside_out && self.simp_uses_global_index(&rule.value)?;
        // Only a global constant is prepared under the default configuration, and a header
        // parameter's type has no redex at its head at the pin.
        let reduced_type = global_index
            || matches!(rule.value.node(), ExprNode::FVar { id } if self.header_parameters.contains(id));
        let mut retained_redex = false;
        let root_only = matches!(
            occurrences,
            Occurrences::Root | Occurrences::PreRoot | Occurrences::RootDeferred
        );
        let deferred = matches!(occurrences, Occurrences::RootDeferred);
        let preorder = matches!(occurrences, Occurrences::Pre(_));
        let pre_rule = matches!(occurrences, Occurrences::Pre(_) | Occurrences::PreRoot);
        // Read once, so a nested search (a premise's discharge) is never limited by it.
        let reach_limit = self.simp_reach_limit.take();
        self.flush(false)?;
        let mut template = self.rewrite_trial();
        // Preparing a rule is speculative too. Charge its private context on
        // EVERY exit, including interruption while opening its telescope.
        let prepared = (|| {
            let mut implicit_holes = Vec::new();
            // Rule elaboration has already inserted implicit arguments. They are
            // obligations too, even when equality transport later erases the rule.
            if rule.value.has_expr_mvar() {
                rule.value = template.instantiate(&rule.value)?;
                if rule.value.has_expr_mvar() {
                    let mut pending = vec![&rule.value];
                    let mut visited = HashSet::new();
                    while let Some(term) = pending.pop() {
                        template.tick()?;
                        if !visited.insert(term.allocation_identity()) {
                            continue;
                        }
                        if let ExprNode::MVar { id } = term.node()
                            && !template
                                .well_founded
                                .as_ref()
                                .is_some_and(|wf| wf.is_transport(id))
                            && !implicit_holes.contains(id)
                        {
                            implicit_holes.push(id.clone());
                        }
                        pending.extend(children(term).into_iter().rev().flatten());
                    }
                }
            }
            let mut holes = Vec::new();
            let mut rule_instances = Vec::new();
            loop {
                template.tick()?;
                // A `ForallE` or `@Eq` head is already in WHNF at both reducible
                // and default transparency; avoid entering `whnf` on every binder
                // of every candidate simp theorem.
                let already_whnf_forall = matches!(rule.type_.node(), ExprNode::ForallE { .. });
                let already_eq = !already_whnf_forall && equality_target(&rule.type_).is_some();
                if inside_out
                    && !reduced_type
                    && !already_whnf_forall
                    && !already_eq
                    && let Some(redex) = template.simp_retained_redex(&rule.type_)?
                {
                    rule.type_ = redex;
                    retained_redex = true;
                    break;
                }
                if !already_whnf_forall && !already_eq {
                    // The pin prepares simp theorems at reducible transparency without
                    // unfolding local lets. Preserve the final proposition's head too:
                    // unfolding Nat.lt here would hide it from the occurrence matcher.
                    rule.type_ = if inside_out {
                        template.whnf_with_transparency(
                            &rule.type_,
                            UnificationTransparency::Abbreviations,
                            false,
                        )?
                    } else {
                        template.whnf(&rule.type_)?
                    };
                }
                if already_eq {
                    break;
                }
                // A refutation is a rewrite of its proposition to False, not an
                // implication whose antecedent simp must first prove. Stop before
                // consuming that final proof binder; outer parameters still infer
                // normally from the selected occurrence.
                let may_be_negated = match rule.type_.node() {
                    ExprNode::ForallE { body, .. } => matches!(
                        body.node(),
                        ExprNode::Const { name, levels }
                            if name == &Name::from_components(["False"]) && levels.is_empty()
                    ),
                    _ => true,
                };
                if inside_out
                    && may_be_negated
                    && template.simp_negated_proposition(&rule.type_)?.is_some()
                {
                    break;
                }
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = rule.type_.node()
                else {
                    break;
                };
                let binder_name = binder_name.clone();
                let domain = binder_type.clone();
                let body = body.clone();
                // Simp theorem parameters are patterns; ordinary rw retains
                // its existing elaboration-time dictionary synthesis and preserves
                // binder user names in `mvars.user_names` (`forallMetaTelescopeReducing`).
                let argument = if !inside_out && *binder_info == BinderInfo::InstImplicit {
                    template.instance_hole(domain)?
                } else if !inside_out && !binder_name.is_anonymous() {
                    template.hole_named(binder_name, domain)?
                } else {
                    template.hole(domain)?
                };
                if let ExprNode::MVar { id } = argument.node() {
                    holes.push(id.clone());
                    if inside_out && *binder_info == BinderInfo::InstImplicit {
                        rule_instances.push(id.clone());
                        template.pending_synth_holes.insert(id.clone());
                    }
                }
                rule.type_ = template.substitute(&body, &argument)?;
                rule.value = Expr::app(rule.value, argument);
            }
            // Rewrite's newly applied parameters precede the unresolved implicit
            // arguments inserted while elaborating the selected rule expression.
            holes.extend(implicit_holes);
            // Only ordinary rw pre-synthesizes its rule arguments. Simp first
            // matches occurrence dictionaries, then synthesizes missing ones.
            if !inside_out {
                let resolution = template.resolve_instances(false);
                self.charge_rewrite_trial(&template);
                resolution?;
            }
            let rule = if equality_target(&rule.type_).is_some() {
                rule
            } else {
                let compiled = (|| {
                    if retained_redex {
                        let rule = template.simp_proposition_rewrite_rule(rule, reverse)?;
                        return template.equivalence_rewrite_rule(rule);
                    }
                    let rule = template.equivalence_rewrite_rule(rule)?;
                    if inside_out {
                        let rule = template.simp_proposition_rewrite_rule(rule, reverse)?;
                        template.equivalence_rewrite_rule(rule)
                    } else {
                        Ok(rule)
                    }
                })();
                self.charge_rewrite_trial(&template);
                compiled?
            };
            let Some((_, alpha, lhs, rhs)) = equality_target(&rule.type_) else {
                // An explicitly selected proposition proof can discharge another
                // rule's premise without itself being an equality rewrite.
                if inside_out && let Some(universe) = template.known_type(&rule.type_)? {
                    let universe = template.whnf(&universe)?;
                    if matches!(universe.node(), ExprNode::Sort { level } if level.is_always_zero())
                    {
                        self.charge_rewrite_trial(&template);
                        return Ok(None);
                    }
                }
                return Err(error(TacticError::ExpectedEquality));
            };
            let pattern = if reverse { rhs.clone() } else { lhs.clone() };
            if root_only {
                // Dsimp's rule lookup is head-directed. A conversion-based
                // occurrence match must not unfold a named pattern into an
                // unrelated node (e.g. `wrap ?n` into every Nat literal). That
                // both expands the rule's domain and cycles with literal
                // refolding. Parameter-headed patterns still use the solver.
                let mut pattern_head = &pattern;
                let mut target_head = target;
                loop {
                    template.tick()?;
                    match pattern_head.node() {
                        ExprNode::App { f, .. } => pattern_head = f,
                        ExprNode::MData { expr, .. } => pattern_head = expr,
                        _ => break,
                    }
                }
                loop {
                    template.tick()?;
                    match target_head.node() {
                        ExprNode::App { f, .. } => target_head = f,
                        ExprNode::MData { expr, .. } => target_head = expr,
                        _ => break,
                    }
                }
                let mismatch = match (pattern_head.node(), target_head.node()) {
                    (ExprNode::Const { name, .. }, ExprNode::Const { name: actual, .. })
                        if actual == name =>
                    {
                        false
                    }
                    (ExprNode::Const { name, .. }, other) => {
                        let table =
                            crate::reducibility::table(&template.txn.env).map_err(|error| {
                                failure(SourceInferenceError::Unification(Box::new(
                                    UnificationError::Reducibility(error),
                                )))
                            })?;
                        let reducible = |n: &Name| {
                            super::simplify::simp_key_unfolds(&template.txn.env, &table, n)
                        };
                        match other {
                            ExprNode::Const { name: actual, .. } => {
                                !reducible(name) && !reducible(actual)
                            }
                            _ => !reducible(name),
                        }
                    }
                    (ExprNode::FVar { id }, other) => !matches!(
                        other,
                        ExprNode::FVar { id: actual }
                            if actual == id
                                || (template.has_matrix_aliases()
                                    && template.resolve_matrix_alias_fvar(actual)
                                        == template.resolve_matrix_alias_fvar(id))
                    ),
                    _ => false,
                };
                if mismatch {
                    return Ok(None);
                }
            }
            // `mkSimpTheoremKeys` marks the rule `perm` from its prepared sides (vendored
            // `src/Lean/Meta/Tactic/Simp/SimpTheorems.lean:384-404`). Instantiating charges
            // nothing here: every simp rule is prepared at every step.
            let perm = inside_out
                && {
                    let left = template.txn.instantiate_expr(&lhs);
                    let right = template.txn.instantiate_expr(&rhs);
                    matches!((left, right), (Ok(left), Ok(right)) if template.simp_is_perm(&left, &right))
                };
            // The pattern its holes open, as the pin's discrimination tree keys it.
            let key_pattern = if inside_out {
                template.txn.instantiate_expr(&pattern).ok()
            } else {
                None
            };

            self.charge_rewrite_trial(&template);
            if !inside_out {
                let pattern = template.instantiate(&pattern)?;
                self.charge_rewrite_trial(&template);
                let mut head = &pattern;
                loop {
                    template.tick()?;
                    match head.node() {
                        ExprNode::App { f, .. } => head = f,
                        ExprNode::MData { expr, .. } => head = expr,
                        ExprNode::MVar { .. } => {
                            return Err(error(TacticError::RewriteMetavariablePattern));
                        }
                        _ => break,
                    }
                }
            }
            Ok(Some((
                rule,
                alpha,
                pattern,
                holes,
                rule_instances,
                perm,
                key_pattern,
            )))
        })();
        self.charge_rewrite_trial(&template);
        let Some((rule, alpha, pattern, holes, rule_instances, perm, key_pattern)) = prepared?
        else {
            return Ok(None);
        };
        if !inside_out && !occs.is_all() {
            return self.instantiate_rewrite_rule_selected_occs(
                template, rule, alpha, pattern, holes, target, occs,
            );
        }
        // `rw` abstracts like the pin's `kabstract` (vendored Lean/Meta/KAbstract.lean:30-55):
        // a local pattern only at that local, any other only at a subterm with the pattern's
        // head symbol and argument count.
        let key = if inside_out {
            None
        } else {
            let pattern = template.instantiate(&pattern)?;
            self.charge_rewrite_trial(&template);
            Some(match pattern.node() {
                ExprNode::FVar { id } => RewriteKey::Local(self.resolve_matrix_alias_fvar(id)),
                _ => RewriteKey::Head(self.rewrite_head_key(&pattern)?),
            })
        };
        // The pin's simp unifies at reducible transparency (`withReducible`,
        // `Lean/Meta/Tactic/Simp/Types.lean:966`); a selection query here runs at `instances`,
        // which unfolds `Nat.add` and so would close `n + 0 = n`. A pattern relating one
        // variable to itself (`eq_self`'s `?a = ?a`, `iff_self`'s `?p ↔ ?p`) is a reflexivity
        // test, so its occurrence's two sides must also agree at reducible transparency.
        let reflexive = inside_out && reflexive_pattern(&pattern);
        // A function prefix remains a theorem candidate, but its arguments
        // are visited under the complete application's congruence policy.
        // Distinguish that root-only visit from a later ordinary occurrence
        // of the same shared Expr.
        let owned_selections;
        let selections = if preorder {
            if let Some(cached) =
                post_index.and_then(|pi| pi.conditional_selections_for(selected_rules.len()))
            {
                Some(cached)
            } else {
                owned_selections = self.conditional_selections(selected_rules)?;
                Some(&owned_selections)
            }
        } else {
            None
        };
        let mut target_mvars = if inside_out && target.has_expr_mvar() {
            self.txn.mvars.collect_mvars(target)
        } else {
            HashSet::new()
        };
        target_mvars.retain(|id| !self.txn.mvars.is_assigned(id));
        // Mirror Lean 4's `withNewMCtxDepth` in `Simp/Rewrite.lean`: matching a
        // `simp` lemma must never assign an outer universe level metavariable
        // from the target or local context (e.g. `eq_iff_iff` collapsing
        // `{motive : Fin (n + 1) → Sort ?u}` to `Prop`).
        let target_level_mvars = if inside_out {
            let mut levels = if target.has_level_mvar() {
                super::level_mvars(target)
            } else {
                HashSet::new()
            };
            for decl in self.txn.lctx.decls() {
                if decl.type_.has_level_mvar() {
                    levels.extend(super::level_mvars(&decl.type_));
                }
                if let Some(val) = &decl.value
                    && val.has_level_mvar()
                {
                    levels.extend(super::level_mvars(val));
                }
            }
            levels.retain(|id| !self.txn.universes.is_assigned(id));
            levels
        } else {
            HashSet::new()
        };
        // Rule-local level holes remain assignable during `simp` matching so
        // unifying an outer target level mvar `?u_target` with a rule's fresh
        // level mvar `?u_rule` assigns `?u_rule := ?u_target` (matching Lean's
        // `withNewMCtxDepth`) rather than assigning `?u_target` and failing.
        let rule_level_mvars = if !target_level_mvars.is_empty() {
            let mut levels = HashSet::new();
            for expr in [&rule.value, &rule.type_, &pattern, &alpha] {
                if expr.has_level_mvar() {
                    levels.extend(super::level_mvars(expr));
                }
            }
            for id in &holes {
                if let Some(decl) = template.txn.mvars.get_decl(id)
                    && decl.type_.has_level_mvar()
                {
                    levels.extend(super::level_mvars(&decl.type_));
                }
            }
            levels.retain(|id| {
                !target_level_mvars.contains(id)
                    && !template.txn.universes.is_assigned(id)
                    && template.txn.universes.assignment_permitted(id)
            });
            levels
        } else {
            HashSet::new()
        };
        let node_admits_table = if matches!(
            occurrences,
            Occurrences::Admitted(_) | Occurrences::Pre(Some(_))
        ) {
            Some(crate::reducibility::table(&self.txn.env).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?)
        } else {
            None
        };
        let mut template = Some(template);
        let mut pending = vec![(target, false, false)];
        let mut visited = HashSet::new();
        // The phase's ordinal is shared by every rule and its conditional pre-step.
        let mut position = 0usize;
        while let Some((term, exit, prefix_only)) = pending.pop() {
            self.tick()?;
            if exit {
                position += 1;
                // A rewrite already found at an earlier node is the one the pin performs.
                if reach_limit.is_some_and(|limit| position > limit) {
                    break;
                }
            }
            if !exit {
                if !visited.insert((term.allocation_identity(), prefix_only)) {
                    continue;
                }
                if (inside_out || preorder)
                    && self.simp_single_pass
                    && !prefix_only
                    && self.is_simp_single_pass_frozen(term)?
                {
                    continue;
                }
                if preorder {
                    position += 1;
                    if reach_limit.is_some_and(|limit| position > limit) {
                        break;
                    }
                    let exposed = if term.has_loose_bvars() {
                        false
                    } else {
                        self.simp_conditional_head_exposed(
                            term,
                            selections.expect("preorder selections"),
                        )?
                    };
                    if !exposed {
                        pending.extend(
                            self.simp_pre_children(term, prefix_only)
                                .into_iter()
                                .rev()
                                .map(|(child, prefix)| (child, false, prefix)),
                        );
                    }
                } else if inside_out && !root_only {
                    pending.push((term, true, prefix_only));
                    if !prefix_only {
                        if matches!(term.node(), ExprNode::App { .. }) {
                            let mut head = term;
                            let mut spine = Vec::new();
                            while let ExprNode::App { f, a } = head.node() {
                                spine.push((head, a));
                                head = f;
                            }
                            let forward_args: Vec<&Expr> =
                                spine.iter().rev().map(|(_, a)| *a).collect();
                            let visit = self
                                .simp_application_argument_kinds(head, &forward_args)
                                .unwrap_or_else(|| vec![true; spine.len()]);
                            // Preserve head/argument/prefix post-order while
                            // never entering fixed, instance or proof arguments.
                            // In particular, a fact p must not rewrite p inside
                            // a dependent branch's proof of p.
                            for (index, (prefix, argument)) in spine.iter().enumerate() {
                                if index != 0 {
                                    pending.push((prefix, false, true));
                                }
                                if visit[spine.len() - 1 - index] {
                                    pending.push((argument, false, false));
                                }
                            }
                            pending.push((head, false, false));
                        } else {
                            // Mirror Lean's `simpLambda`/`simpForall`: post-order
                            // `simp` only visits propositional subterms (body-only
                            // for `Lam` and dependent `ForallE`), never rewriting
                            // binder domains propositionally.
                            pending.extend(
                                self.simp_visited_children(term)
                                    .into_iter()
                                    .rev()
                                    .map(|child| (child, false, false)),
                            );
                        }
                    }
                    continue;
                }
                if !root_only && !preorder {
                    pending.extend(
                        children(term)
                            .into_iter()
                            .rev()
                            .flatten()
                            .map(|child| (child, false, false)),
                    );
                }
            }
            if term.has_loose_bvars() {
                continue;
            }
            match &key {
                Some(RewriteKey::Local(id))
                    if !matches!(
                        term.node(),
                        ExprNode::FVar { id: local }
                            if local == id
                                || (self.has_matrix_aliases()
                                    && self.resolve_matrix_alias_fvar(local) == *id)
                    ) =>
                {
                    continue;
                }
                Some(RewriteKey::Head(head)) if &self.rewrite_head_key(term)? != head => continue,
                _ => {}
            }
            if let Occurrences::Admitted(key) | Occurrences::Pre(Some(key)) = occurrences
                && !self.simp_node_admits_with_table(
                    key,
                    term,
                    node_admits_table
                        .as_deref()
                        .expect("table pre-fetched for admitted occurrences"),
                )?
            {
                continue;
            }
            let mut trial = if root_only {
                let mut t = template.take().expect("root_only visits one node");
                t.txn.budget = self.txn.budget.clone();
                t
            } else {
                let mut t = template
                    .as_ref()
                    .expect("non-root_only keeps template")
                    .rewrite_trial();
                t.txn.budget = self.txn.budget.clone();
                t
            };
            let saved_level_scope = if !target_level_mvars.is_empty() {
                let saved = trial.txn.universes.save_assignment_scope();
                trial.txn.universes.restrict_assignments_to_new();
                for id in &rule_level_mvars {
                    trial.txn.universes.register_fresh(id.clone());
                }
                Some(saved)
            } else {
                None
            };
            let attempt = (|| {
                if global_index && !trial.simp_global_index_admits(&pattern, term)?
                    || retained_redex && !trial.simp_keyed_other(term)?
                {
                    return Ok(None);
                }
                let mut prechecked_perm_rhs: Option<Expr> = None;
                if perm && inside_out && !deferred && !reflexive {
                    match trial.syntactic_perm_aclt_precheck(
                        &pattern,
                        &rule.type_,
                        reverse,
                        term,
                        &holes,
                    )? {
                        Some((false, _)) => return Ok(None),
                        Some((true, rhs)) => prechecked_perm_rhs = rhs,
                        None => {}
                    }
                }
                let matched = if reflexive {
                    // The pattern selects `l = l` (or `l ↔ l`); whether `r` is `l` is the pin's
                    // reducible test alone, which instances-transparency selection would widen.
                    match reflexive_instance(term) {
                        Some(instance) => {
                            trial.reflexive_sides_agree(term)?
                                && trial
                                    .match_rewrite_occurrence(&pattern, &alpha, &instance, false)?
                        }
                        None => false,
                    }
                } else {
                    // Both `rw` and `simp` match pattern occurrences at reducible transparency
                    // with Nat offset constraints (`Simp/Types.lean:173` `mkMetaConfig`,
                    // `Simp/Rewrite.lean:119` `withSimpMetaConfig <| isDefEq lhs e`); running
                    // explicit pattern matching at `.instances` unfolds `@[implicit_reducible]`
                    // `Nat.add` on `?k + 0` and falsely matches arbitrary sums like `1 + b`.
                    trial.match_rewrite_occurrence(&pattern, &alpha, term, true)?
                };
                if !matched {
                    return Ok(None);
                }
                if !target_mvars.is_empty()
                    && target_mvars
                        .iter()
                        .any(|id| trial.txn.mvars.is_assigned(id))
                {
                    return Ok(None);
                }
                if !target_level_mvars.is_empty()
                    && target_level_mvars
                        .iter()
                        .any(|id| trial.txn.universes.is_assigned(id))
                {
                    return Ok(None);
                }
                // The unconditional profile uses every parameter in its pattern.
                // If unification nevertheless leaves one open (including an
                // assignment containing another metavariable), do not search
                // for evidence in an argument this rule is about to discard.
                if pre_rule {
                    for id in &holes {
                        if trial.instantiate(&Expr::mvar(id.clone()))?.has_expr_mvar() {
                            return Err(error(TacticError::SimpSetUnsupported(
                                "pre-order theorem left unresolved rule parameters",
                            )));
                        }
                    }
                    // Rechecking an already matched dictionary is a search,
                    // too. Preserve this requested option as a capability
                    // boundary instead of silently ignoring it for pre rules.
                    if !rule_instances.is_empty()
                        && !trial.txn.options.get_bool(
                            &Name::from_components(["tactic", "skipAssignedInstances"]),
                            true,
                        )
                    {
                        return Err(error(TacticError::SimpSetUnsupported(
                            "pre-order theorem requires assigned instance rechecking",
                        )));
                    }
                }
                if inside_out && !trial.synthesize_simp_rule_instances(&holes, &rule_instances)? {
                    return Ok(None);
                }
                trial.resolve_instances(false)?;
                if holes
                    .iter()
                    .any(|id| trial.instance_goals.contains(id) && !trial.txn.mvars.is_assigned(id))
                {
                    return Ok(None);
                }
                if inside_out
                    && !deferred
                    && !trial.discharge_rewrite_premises(
                        &holes,
                        selected_rules,
                        post_index,
                        failed_discharges
                            .as_mut()
                            .map(super::simplify::FailedDischargeCache::reborrow),
                    )?
                {
                    return Ok(None);
                }
                let value = trial.instantiate(&rule.value)?;
                let type_ = trial.instantiate(&rule.type_)?;
                // A universe metavariable the target already has may remain (`level_mvars`); one
                // of the rule's own that the match left open is a universe nothing determined.
                if value.has_level_mvar() || type_.has_level_mvar() {
                    let known = super::level_mvars(&trial.instantiate(target)?);
                    if !super::level_mvars(&value).is_subset(&known)
                        || !super::level_mvars(&type_).is_subset(&known)
                    {
                        return Ok(None);
                    }
                }
                if inside_out && !deferred && (value.has_expr_mvar() || type_.has_expr_mvar()) {
                    return Ok(None);
                }
                let occurrence = trial.instantiate(term)?;
                if inside_out && !deferred {
                    let (_, _, from, to) =
                        equality_target(&type_).expect("instantiated equality retains its shape");
                    let replacement = if reverse { from } else { to };
                    if !trial.simp_allow_root_noop
                        && trial.rewrite_same(&occurrence, &replacement)?
                    {
                        return Ok(None);
                    }
                    // Ordered rewriting (`tryTheoremCore`, vendored
                    // `src/Lean/Meta/Tactic/Simp/Rewrite.lean:143-150`): a permutation rule
                    // rewrites only to a term `acLt` puts below this occurrence. The rule may
                    // still apply at a later occurrence.
                    let already_aclt_ok = match prechecked_perm_rhs.as_ref() {
                        Some(rhs) => {
                            occurrence.allocation_identity() == term.allocation_identity()
                                && trial.rewrite_same(&replacement, rhs)?
                        }
                        None => false,
                    };
                    if perm && !already_aclt_ok && !trial.simp_ac_lt(&replacement, &occurrence)? {
                        return Ok(None);
                    }
                }
                let mut premises = Vec::new();
                if deferred {
                    let mut open_data = false;
                    for id in &holes {
                        trial.tick()?;
                        if trial.txn.mvars.is_assigned(id) {
                            continue;
                        }
                        let declaration = trial
                            .txn
                            .mvars
                            .get_decl(id)
                            .expect("rule parameter was declared")
                            .clone();
                        let target = trial.instantiate(&declaration.type_)?;
                        let proposition = match trial.known_type(&target)? {
                            Some(universe) => matches!(trial.whnf(&universe)?.node(),
                                ExprNode::Sort { level } if level.normalize().is_zero()),
                            None => false,
                        };
                        if !proposition {
                            open_data = true;
                            continue;
                        }
                        premises.push(ProofGoal {
                            id: id.clone(),
                            target,
                            lctx: declaration.lctx,
                            introduced: Vec::new(),
                            no_implicit_lambda: false,
                        });
                    }
                    // The pin's `synthesizeArgs` leaves a data argument to unification alone:
                    // one unification did not fix makes the proof `hasAssignableMVar`, and the
                    // rule fails, unless discharging a premise that mentions it assigns it.
                    if premises
                        .iter()
                        .any(|premise| premise.target.has_expr_mvar())
                    {
                        return Err(error(TacticError::SimpSuggestionUnsupported(
                            "a rule whose premise its matching leaves open",
                        )));
                    }
                    if open_data || type_.has_expr_mvar() {
                        return Ok(None);
                    }
                } else if !inside_out {
                    for id in &holes {
                        trial.tick()?;
                        if trial.txn.mvars.is_assigned(id) {
                            continue;
                        }
                        let declaration = trial
                            .txn
                            .mvars
                            .get_decl(id)
                            .expect("rule parameter was declared")
                            .clone();
                        let target = trial.instantiate(&declaration.type_)?;
                        if let Some(universe) = trial.known_type(&target)? {
                            let universe = trial.whnf(&universe)?;
                            if matches!(universe.node(), ExprNode::Sort { level } if level.is_always_zero())
                            {
                                trial
                                    .txn
                                    .mvars
                                    .set_kind(id, MetavarKind::SyntheticOpaque)
                                    .map_err(|e| {
                                        failure(SourceInferenceError::Unification(Box::new(
                                            UnificationError::Metavariable(e),
                                        )))
                                    })?;
                            }
                        }
                        premises.push(ProofGoal {
                            id: id.clone(),
                            target,
                            lctx: declaration.lctx,
                            introduced: Vec::new(),
                            no_implicit_lambda: false,
                        });
                    }
                }
                if !target_mvars.is_empty()
                    && target_mvars
                        .iter()
                        .any(|id| trial.txn.mvars.is_assigned(id))
                {
                    return Ok(None);
                }
                if !target_level_mvars.is_empty()
                    && target_level_mvars
                        .iter()
                        .any(|id| trial.txn.universes.is_assigned(id))
                {
                    return Ok(None);
                }
                Ok(Some(RewriteMatch {
                    rule: Typed { value, type_ },
                    occurrence,
                    premises,
                    perm,
                    position,
                    pattern: key_pattern.clone(),
                    pre_abstracted: None,
                }))
            })();
            self.charge_rewrite_trial(&trial);
            match attempt {
                Ok(Some(mut rule)) => {
                    if let Some(saved) = saved_level_scope {
                        trial.txn.universes.restore_assignment_scope(saved);
                    }
                    trial.pending_synth_holes = self.pending_synth_holes.clone();
                    *self = trial;
                    let lowered = self.instantiate(&rule.rule.value)?;
                    rule.rule.value = self.lower_well_founded_call(&lowered)?;
                    return Ok(Some(rule));
                }
                Ok(None) => {}
                Err(error) if Self::rewrite_nonmatch(&error) => {}
                Err(error) => return Err(error),
            }
        }
        Ok(None)
    }

    /// Single-pass `kabstract`-order matching and abstraction for `rw (occs := ...)` when
    /// `occs != .all` (vendored `Lean/Meta/KAbstract.lean:30-67` and
    /// `Lean/Meta/Tactic/Rewrite.lean:47`). Walks `target` left-to-right without DAG
    /// deduplication, counting 1-based pattern matches, rolling back metavariables on skipped
    /// matches before the first selected occurrence, and committing the instantiated pattern
    /// once the first selected occurrence matches.
    #[allow(clippy::too_many_arguments)]
    fn instantiate_rewrite_rule_selected_occs(
        &mut self,
        mut template: Context,
        rule: Typed,
        alpha: Expr,
        pattern: Expr,
        holes: Vec<MVarId>,
        target: &Expr,
        occs: &RewriteOccs,
    ) -> Result<Option<RewriteMatch>, NatDefinitionElabError> {
        enum Frame<'e> {
            Enter(&'e Expr),
            Exit(&'e Expr, usize),
        }

        template.txn.budget = self.txn.budget.clone();
        let marker = FVarId(template.fresh_name()?);
        let instantiated_pattern = template.instantiate(&pattern)?;
        self.charge_rewrite_trial(&template);
        let head_key = self.rewrite_head_key(&instantiated_pattern)?;

        let mut stack = vec![Frame::Enter(target)];
        let mut results: Vec<(Expr, bool)> = Vec::new();
        let mut occ_index = 0usize;
        let mut matched_state: Option<(Context, Typed, Expr, Vec<ProofGoal>)> = None;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(term) => {
                    self.tick()?;
                    if !term.has_loose_bvars() && self.rewrite_head_key(term)? == head_key {
                        if let Some((winning_trial, _, occurrence, _)) = &mut matched_state {
                            winning_trial.txn.budget = self.txn.budget.clone();
                            let hit = winning_trial.rewrite_instance(term, occurrence)?;
                            self.charge_rewrite_trial(winning_trial);
                            if hit {
                                occ_index += 1;
                                if occs.contains(occ_index) {
                                    results.push((Expr::fvar(marker.clone()), true));
                                    continue;
                                }
                            }
                        } else {
                            let mut trial = template.rewrite_trial();
                            trial.txn.budget = self.txn.budget.clone();
                            let matched = match trial
                                .match_rewrite_occurrence(&pattern, &alpha, term, true)
                            {
                                Ok(hit) => hit,
                                Err(error) if Self::rewrite_nonmatch(&error) => false,
                                Err(error) => {
                                    self.charge_rewrite_trial(&trial);
                                    return Err(error);
                                }
                            };
                            if matched {
                                occ_index += 1;
                                if occs.contains(occ_index) {
                                    let finalized: Result<Option<_>, NatDefinitionElabError> =
                                        (|| {
                                            trial.resolve_instances(false)?;
                                            if holes.iter().any(|id| {
                                                trial.instance_goals.contains(id)
                                                    && !trial.txn.mvars.is_assigned(id)
                                            }) {
                                                return Ok(None);
                                            }
                                            let value = trial.instantiate(&rule.value)?;
                                            let type_ = trial.instantiate(&rule.type_)?;
                                            if value.has_level_mvar() || type_.has_level_mvar() {
                                                let known =
                                                    super::level_mvars(&trial.instantiate(target)?);
                                                if !super::level_mvars(&value).is_subset(&known)
                                                    || !super::level_mvars(&type_).is_subset(&known)
                                                {
                                                    return Ok(None);
                                                }
                                            }
                                            let occurrence = trial.instantiate(term)?;
                                            let mut premises = Vec::new();
                                            for id in &holes {
                                                trial.tick()?;
                                                if trial.txn.mvars.is_assigned(id) {
                                                    continue;
                                                }
                                                let declaration = trial
                                                    .txn
                                                    .mvars
                                                    .get_decl(id)
                                                    .expect("rule parameter was declared")
                                                    .clone();
                                                let premise_target =
                                                    trial.instantiate(&declaration.type_)?;
                                                if let Some(universe) =
                                                    trial.known_type(&premise_target)?
                                                {
                                                    let universe = trial.whnf(&universe)?;
                                                    if matches!(universe.node(), ExprNode::Sort { level } if level.is_always_zero())
                                                    {
                                                        trial
                                                            .txn
                                                            .mvars
                                                            .set_kind(
                                                                id,
                                                                MetavarKind::SyntheticOpaque,
                                                            )
                                                            .map_err(|e| {
                                                                failure(
                                                                    SourceInferenceError::Unification(
                                                                        Box::new(
                                                                            UnificationError::Metavariable(e),
                                                                        ),
                                                                    ),
                                                                )
                                                            })?;
                                                    }
                                                }
                                                premises.push(ProofGoal {
                                                    id: id.clone(),
                                                    target: premise_target,
                                                    lctx: declaration.lctx,
                                                    introduced: Vec::new(),
                                                    no_implicit_lambda: false,
                                                });
                                            }
                                            Ok(Some((Typed { value, type_ }, occurrence, premises)))
                                        })();
                                    self.charge_rewrite_trial(&trial);
                                    match finalized {
                                        Ok(Some((rule_typed, occurrence, premises))) => {
                                            matched_state =
                                                Some((trial, rule_typed, occurrence, premises));
                                            results.push((Expr::fvar(marker.clone()), true));
                                            continue;
                                        }
                                        Ok(None) => {}
                                        Err(error) if Self::rewrite_nonmatch(&error) => {}
                                        Err(error) => return Err(error),
                                    }
                                } else {
                                    self.charge_rewrite_trial(&trial);
                                }
                            } else {
                                self.charge_rewrite_trial(&trial);
                            }
                        }
                    }
                    let kids = children(term);
                    let count = kids.iter().filter(|kid| kid.is_some()).count();
                    if count == 0 {
                        results.push((term.clone(), false));
                    } else {
                        stack.push(Frame::Exit(term, count));
                        stack.extend(kids.into_iter().rev().flatten().map(Frame::Enter));
                    }
                }
                Frame::Exit(term, count) => {
                    let start = results.len() - count;
                    let changed = results[start..].iter().any(|(_, modified)| *modified);
                    if !changed {
                        results.truncate(start);
                        results.push((term.clone(), false));
                    } else {
                        let rebuilt = {
                            let mut kids = results.drain(start..).map(|(expr, _)| expr);
                            rebuild_from_children(term, &mut kids)
                        };
                        results.push((rebuilt, true));
                    }
                }
            }
        }

        let (built_template, matched) = results.pop().expect("finished kabstract root");
        let Some((mut winning_trial, rule, occurrence, premises)) = matched_state else {
            return Ok(None);
        };
        debug_assert!(matched);
        winning_trial.txn.budget = self.txn.budget.clone();
        let built_template = winning_trial.instantiate(&built_template)?;
        self.charge_rewrite_trial(&winning_trial);
        winning_trial.pending_synth_holes = self.pending_synth_holes.clone();
        *self = winning_trial;
        let mut rule = rule;
        let lowered = self.instantiate(&rule.value)?;
        rule.value = self.lower_well_founded_call(&lowered)?;
        Ok(Some(RewriteMatch {
            rule,
            occurrence,
            premises,
            perm: false,
            position: 0,
            pattern: None,
            pre_abstracted: Some((marker, built_template)),
        }))
    }
}

impl Context {
    /// `expression`'s `toHeadIndex` and `headNumArgs` (vendored Lean/HeadIndex.lean:55-112).
    /// A `let` contributes its body; a body headed by its own bound variable takes the
    /// value's head, as `toHeadIndexSlow` does. A source ascription `let _ : T := e; _`
    /// (this elaborator's spelling of `(e : T)`, absent from the pin's term) is read as `e`.
    /// `None` only for a loose bound variable.
    pub(in crate::source) fn rewrite_head_key(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<(HeadIndex, usize)>, NatDefinitionElabError> {
        let mut arguments = 0_usize;
        let mut head = expression;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arguments += 1;
                    head = f;
                }
                ExprNode::LetE { value, .. } if is_ascription(head) => head = value,
                ExprNode::LetE { body, .. } => head = body,
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        let mut head = expression.clone();
        loop {
            self.tick()?;
            let next = match head.node() {
                ExprNode::App { f, .. } => f.clone(),
                ExprNode::MData { expr, .. } => expr.clone(),
                ExprNode::LetE { value, .. } if is_ascription(&head) => value.clone(),
                ExprNode::LetE { value, body, .. } => {
                    let mut quick = body;
                    while let ExprNode::App { f: inner, .. }
                    | ExprNode::MData { expr: inner, .. }
                    | ExprNode::LetE { body: inner, .. } = quick.node()
                    {
                        self.tick()?;
                        quick = inner;
                    }
                    if matches!(quick.node(), ExprNode::BVar { .. }) {
                        self.substitute(body, value)?
                    } else {
                        body.clone()
                    }
                }
                ExprNode::FVar { id } => {
                    return Ok(Some((
                        HeadIndex::Local(self.resolve_matrix_alias_fvar(id)),
                        arguments,
                    )));
                }
                ExprNode::MVar { id } => return Ok(Some((HeadIndex::Hole(id.clone()), arguments))),
                ExprNode::Const { name, .. } => {
                    return Ok(Some((HeadIndex::Constant(name.clone()), arguments)));
                }
                ExprNode::Proj {
                    struct_name, idx, ..
                } => {
                    return Ok(Some((
                        HeadIndex::Projection(struct_name.clone(), *idx),
                        arguments,
                    )));
                }
                ExprNode::Lit { literal } => {
                    return Ok(Some((HeadIndex::Literal(literal.clone()), arguments)));
                }
                ExprNode::Sort { .. } => return Ok(Some((HeadIndex::Sort, arguments))),
                ExprNode::Lam { .. } => return Ok(Some((HeadIndex::Lambda, arguments))),
                ExprNode::ForallE { .. } => return Ok(Some((HeadIndex::Forall, arguments))),
                ExprNode::BVar { .. } => return Ok(None),
            };
            head = next;
        }
    }

    /// Whether the two sides of an `=` or `↔` occurrence agree as the pin's reducible
    /// `isDefEq` decides it, unfolding no local `let`. For `=` that is the automatic closure's
    /// test, which adds the pin's `isDefEqOffset` (Nat offsets and closed literal arithmetic,
    /// `Lean/Meta/Offset.lean`) to reducible conversion.
    fn reflexive_sides_agree(&mut self, occurrence: &Expr) -> Result<bool, NatDefinitionElabError> {
        if equality_target(occurrence).is_some() {
            let mut check = self.rewrite_trial();
            let agreed = (|| {
                let hole = check.hole(occurrence.clone())?;
                let ExprNode::MVar { id } = hole.node() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                let goal = ProofGoal {
                    id: id.clone(),
                    target: occurrence.clone(),
                    lctx: check.txn.lctx.clone(),
                    introduced: Vec::new(),
                    no_implicit_lambda: false,
                };
                check.with_simp_reduction_config(|this| {
                    Ok(this
                        .automatic_reflexivity_candidate(&goal, false)?
                        .is_some())
                })
            })();
            self.charge_rewrite_trial(&check);
            return agreed;
        }
        let Some((left, right)) = reflexive_sides(occurrence) else {
            return Ok(false);
        };
        let mut budget = UnificationBudget::new(self.kernel);
        budget.zeta_delta = self.simp_reductions.is_some_and(|c| c.zeta_delta);
        budget.max_assignments = 0;
        self.proof_types_match_with_budget(&left, &right, budget)
    }

    fn is_unwrapped_lambda(
        &mut self,
        mut expression: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        loop {
            self.tick()?;
            match expression.node() {
                ExprNode::MData { expr, .. } => expression = expr,
                ExprNode::LetE { value, .. } if is_ascription(expression) => expression = value,
                ExprNode::Lam { .. } => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
}

/// `let _ : T := e; _`, the term this elaborator keeps for a source ascription `(e : T)`.
pub(super) fn is_ascription(expression: &Expr) -> bool {
    matches!(expression.node(), ExprNode::LetE { decl_name, body, .. }
        if decl_name.is_anonymous() && matches!(body.node(), ExprNode::BVar { idx: 0 }))
}

/// The two related sides of `@Eq α a b` or `Iff a b`.
fn reflexive_sides(expr: &Expr) -> Option<(Expr, Expr)> {
    if let Some((_, _, left, right)) = equality_target(expr) {
        return Some((left, right));
    }
    let ExprNode::App { f, a: right } = expr.node() else {
        return None;
    };
    let ExprNode::App { f, a: left } = f.node() else {
        return None;
    };
    matches!(f.node(), ExprNode::Const { name, levels }
        if levels.is_empty() && *name == Name::from_components(["Iff"]))
    .then(|| (left.clone(), right.clone()))
}

/// `occurrence` with its right side replaced by its left: `@Eq α l l` or `Iff l l`.
fn reflexive_instance(occurrence: &Expr) -> Option<Expr> {
    if let Some((level, alpha, left, _)) = equality_target(occurrence) {
        return Some(app(
            Expr::const_(Name::from_components(["Eq"]), vec![level]),
            [alpha, left.clone(), left],
        ));
    }
    let (left, _) = reflexive_sides(occurrence)?;
    Some(app(
        Expr::const_(Name::from_components(["Iff"]), Vec::new()),
        [left.clone(), left],
    ))
}

/// A pattern whose two sides are one and the same metavariable.
fn reflexive_pattern(pattern: &Expr) -> bool {
    reflexive_sides(pattern).is_some_and(|(left, right)| {
        matches!((left.node(), right.node()), (ExprNode::MVar { id: a }, ExprNode::MVar { id: b }) if a == b)
    })
}

#[cfg(test)]
mod outcome_tests {
    use super::*;

    pub(super) fn context() -> Context {
        use fln_env::environment::DeclarationBudget;
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let mut env = Environment::new();
        for declaration in [
            crate::seed::nat_inductive_seed_declaration(),
            crate::seed::bool_seed_declaration(),
            crate::seed::eq_seed_declaration(),
        ] {
            let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
                panic!("seed admission did not complete");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("seed was rejected");
            };
            let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            ) else {
                panic!("seed publication did not complete");
            };
            env = publication.environment;
        }
        Context::new(&env, budget)
    }

    #[test]
    fn constant_result_discrimination_uses_the_actual_type_parameter() {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};

        let mut ctx = context();
        for source in [
            "def carrier_first (A B : Type) (a : A) (b : B) : A := a",
            "def carrier_second (A B : Type) (a : A) (b : B) : B := b",
        ] {
            let declaration =
                crate::check_definition_source(source.as_bytes(), &ctx.txn.env, ctx.kernel)
                    .unwrap()
                    .declaration;
            let Outcome::Complete(admitted) = admit(&ctx.txn.env, declaration, ctx.kernel) else {
                panic!("definition admission did not complete");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("definition was rejected");
            };
            let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                publication,
            ))) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
            else {
                panic!("definition publication did not complete");
            };
            ctx.txn.env = publication.environment;
        }
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let bool_ = Expr::const_(Name::from_components(["Bool"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let false_ = Expr::const_(Name::from_components(["Bool", "false"]), vec![]);
        for (name, result) in [("carrier_first", "Nat"), ("carrier_second", "Bool")] {
            let selected = Expr::const_(Name::from_components([name]), vec![]);
            assert_eq!(
                ctx.rigid_rewrite_constant_result(&app(
                    selected.clone(),
                    [nat.clone(), bool_.clone(), zero.clone(), false_.clone()],
                ))
                .unwrap(),
                Some(RigidTypeHead::Inductive(Name::from_components([result])))
            );
            assert_eq!(
                ctx.rigid_rewrite_constant_result(&app(
                    selected,
                    [nat.clone(), bool_.clone(), zero.clone()],
                ))
                .unwrap(),
                Some(RigidTypeHead::Forall)
            );
        }
        let carrier = ctx.hole(Expr::sort(Level::one())).unwrap();
        let before = ctx.txn.mvars.clone();
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&app(
                Expr::const_(Name::from_components(["carrier_first"]), vec![]),
                [carrier, bool_, zero, false_],
            ))
            .unwrap(),
            None
        );
        assert_eq!(ctx.txn.mvars, before);
    }

    #[test]
    fn selection_does_not_retry_an_irrelevant_definition_at_inference_transparency() {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};

        let mut ctx = context();
        let source = format!(
            "def costly (n : Nat) : Nat := {}n{}",
            "Nat.succ (".repeat(128),
            ")".repeat(128)
        );
        let declaration =
            crate::check_definition_source(source.as_bytes(), &ctx.txn.env, ctx.kernel)
                .unwrap()
                .declaration;
        let Outcome::Complete(admitted) = admit(&ctx.txn.env, declaration, ctx.kernel) else {
            panic!("definition admission did not complete");
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("definition was rejected");
        };
        let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(publication))) =
            checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
        else {
            panic!("definition publication did not complete");
        };
        ctx.txn.env = publication.environment;
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let costly = Expr::const_(Name::from_components(["costly"]), vec![]);
        let hole = ctx.hole(nat.clone()).unwrap();
        let pattern = Expr::app(costly.clone(), hole.clone());
        let before = ctx.txn.clone();
        let mut trial = ctx.rewrite_trial();
        trial.txn.budget.max_heartbeats = trial.txn.budget.heartbeats_consumed + 512;
        let problem = trial
            .match_rewrite_occurrence(&pattern, &nat, &zero, false)
            .unwrap_err();
        assert!(Context::rewrite_nonmatch(&problem), "{problem:?}");
        ctx.charge_rewrite_trial(&trial);
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);
        assert_eq!(ctx.txn.env, before.env);

        let mut same_head = ctx.rewrite_trial();
        assert!(
            same_head
                .match_rewrite_occurrence(&pattern, &nat, &Expr::app(costly, zero.clone()), false)
                .unwrap()
        );
        assert_eq!(same_head.instantiate(&hole).unwrap(), zero);

        // Ordinary source conversion still unfolds safe definitions; selection
        // alone must avoid the expensive second attempt on an irrelevant rule.
        let mut expanded = zero.clone();
        let succ = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        for _ in 0..128 {
            expanded = Expr::app(succ.clone(), expanded);
        }
        ctx.constrain(&pattern, &expanded).unwrap();
        // Delta/Nat reduction returns a literal, unlike the same-head match
        // above. The independent control below pins this pre-existing result.
        assert_eq!(
            ctx.instantiate(&hole).unwrap(),
            Expr::lit(fln_core::expr::Literal::Nat(
                fln_core::expr::NatLit::from_u64(0)
            ))
        );
    }

    #[test]
    fn incompatible_type_heads_skip_large_terms_without_spending_the_match_budget() {
        let mut ctx = context();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let id = FVarId(Name::from_components(["function"]));
        ctx.txn.lctx.add_param(
            id.clone(),
            id.0.clone(),
            Expr::forall_e(
                Name::anonymous(),
                nat.clone(),
                nat.clone(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let mut pattern = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let succ = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        for _ in 0..128 {
            pattern = Expr::app(succ.clone(), pattern);
        }
        let before = ctx.txn.clone();
        ctx.txn.budget.max_heartbeats = 64;
        assert!(
            !ctx.match_rewrite_occurrence(&pattern, &nat, &Expr::fvar(id), false)
                .unwrap()
        );
        assert!(ctx.txn.budget.heartbeats_consumed < 64);
        assert!(ctx.txn.budget.heartbeats_consumed > 0);
        assert_eq!(ctx.txn.env, before.env);
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);
        assert_eq!(ctx.txn.lctx, before.lctx);
        assert!(ctx.equations.is_empty());
    }

    #[test]
    fn type_head_discrimination_requires_real_arity_and_leaves_flexible_types_to_inference() {
        let mut ctx = context();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        assert_eq!(
            ctx.rigid_rewrite_type_head(&nat).unwrap(),
            Some(RigidTypeHead::Inductive(Name::from_components(["Nat"])))
        );
        for unknown in [
            Expr::const_(Name::from_components(["Missing"]), vec![]),
            Expr::const_(Name::from_components(["Nat"]), vec![Level::one()]),
            Expr::app(nat.clone(), zero.clone()),
            Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]),
            Expr::let_e(
                Name::anonymous(),
                Expr::sort(Level::one()),
                nat.clone(),
                Expr::bvar(0).unwrap(),
                false,
            ),
        ] {
            assert_eq!(ctx.rigid_rewrite_type_head(&unknown).unwrap(), None);
        }
        let carrier = ctx.hole(Expr::sort(Level::one())).unwrap();
        assert_eq!(ctx.rigid_rewrite_type_head(&carrier).unwrap(), None);
        assert!(
            ctx.match_rewrite_occurrence(&zero, &carrier, &zero, false)
                .unwrap()
        );
        assert_eq!(ctx.instantiate(&carrier).unwrap(), nat);
    }

    #[test]
    fn matching_same_type_heads_still_checks_indices_and_resource_stops() {
        let mut ctx = context();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let one = Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            zero.clone(),
        );
        let eq = Expr::const_(Name::from_components(["Eq"]), vec![Level::one()]);
        let equal = app(eq.clone(), [nat.clone(), zero.clone(), zero.clone()]);
        let unequal = app(eq, [nat.clone(), zero.clone(), one]);
        assert_eq!(
            ctx.rigid_rewrite_type_head(&equal).unwrap(),
            ctx.rigid_rewrite_type_head(&unequal).unwrap()
        );
        let id = FVarId(Name::from_components(["proof"]));
        ctx.txn
            .lctx
            .add_param(id.clone(), id.0.clone(), equal, BinderInfo::Default);
        let term = Expr::fvar(id);
        let problem = ctx
            .match_rewrite_occurrence(&term, &unequal, &term, false)
            .unwrap_err();
        assert!(Context::rewrite_nonmatch(&problem));
        assert!(ctx.txn.mvars.assignments().is_empty());
        ctx.txn.budget.max_heartbeats = ctx.txn.budget.heartbeats_consumed + 1;
        let problem = ctx
            .rigid_rewrite_type_head(&Expr::app(nat, zero))
            .unwrap_err();
        assert!(matches!(
            problem,
            NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)
        ));
        assert!(!Context::rewrite_nonmatch(&problem));
    }

    #[test]
    fn proof_conversion_stops_cannot_be_hidden_by_tactics_rewriting_or_instance_search() {
        use fln_core::outcome::InternalFault;
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        let exhausted = fln_kernel::check_def_eq(
            &Environment::new(),
            &[],
            &Expr::sort(Level::zero()),
            &Expr::sort(Level::zero()),
            budget.narrowed(0, budget.depth),
        );
        assert!(matches!(&exhausted, Outcome::Inconclusive(_)));
        for outcome in [
            exhausted,
            Outcome::InternalFault(InternalFault::new("planted conversion", "test fault")),
        ] {
            let problem = failure(SourceInferenceError::Unification(Box::new(
                UnificationError::ConversionCheck {
                    outcome: Box::new(outcome),
                },
            )));
            assert!(!crate::source::tactics::backtrack::recoverable(&problem));
            assert!(!crate::source::instances::nonmatch(&problem));
            assert!(!Context::rewrite_nonmatch(&problem));
        }
    }

    #[test]
    fn failed_occurrence_does_not_commit_its_carrier_assignment() {
        let mut ctx = context();
        let carrier = ctx.hole(Expr::sort(Level::one())).unwrap();
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let one = Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            zero.clone(),
        );
        let before = ctx.txn.clone();
        let problem = ctx
            .match_rewrite_occurrence(&zero, &carrier, &one, false)
            .unwrap_err();
        assert!(Context::rewrite_nonmatch(&problem), "{problem:?}");
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);
        assert_eq!(ctx.txn.env, before.env);
        assert!(ctx.txn.budget.heartbeats_consumed > before.budget.heartbeats_consumed);
        // A fresh trial from the original context must still match a real occurrence.
        let mut recovery = Context::new(&before.env, ctx.kernel);
        let carrier = recovery.hole(Expr::sort(Level::one())).unwrap();
        assert!(
            recovery
                .match_rewrite_occurrence(&zero, &carrier, &zero, false)
                .unwrap()
        );
        assert_eq!(
            recovery.instantiate(&carrier).unwrap(),
            Expr::const_(Name::from_components(["Nat"]), vec![])
        );
    }

    #[test]
    fn selection_retains_polymorphic_carrier_and_value_obligations() {
        let mut ctx = context();
        let level = ctx.level().unwrap();
        let carrier = ctx.hole(Expr::sort(level)).unwrap();
        let pattern = ctx.hole(carrier.clone()).unwrap();
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        assert!(
            ctx.match_rewrite_occurrence(&pattern, &carrier, &zero, false)
                .unwrap()
        );
        assert_eq!(
            ctx.instantiate(&carrier).unwrap(),
            Expr::const_(Name::from_components(["Nat"]), vec![])
        );
        assert_eq!(ctx.instantiate(&pattern).unwrap(), zero);
        assert!(ctx.equations.is_empty());
    }

    #[test]
    fn ordinary_delta_inference_returns_canonical_nat_zero() {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};

        let mut ctx = context();
        let source = format!(
            "def costly (n : Nat) : Nat := {}n{}",
            "Nat.succ (".repeat(128),
            ")".repeat(128)
        );
        let declaration =
            crate::check_definition_source(source.as_bytes(), &ctx.txn.env, ctx.kernel)
                .unwrap()
                .declaration;
        let Outcome::Complete(admitted) = admit(&ctx.txn.env, declaration, ctx.kernel) else {
            panic!("definition admission did not complete");
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("definition was rejected");
        };
        let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(publication))) =
            checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
        else {
            panic!("definition publication did not complete");
        };
        ctx.txn.env = publication.environment;
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let costly = Expr::const_(Name::from_components(["costly"]), vec![]);
        let hole = ctx.hole(nat.clone()).unwrap();
        let pattern = Expr::app(costly.clone(), hole.clone());

        let mut expanded = zero;
        let succ = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        for _ in 0..128 {
            expanded = Expr::app(succ.clone(), expanded);
        }
        ctx.constrain(&pattern, &expanded).unwrap();
        assert_eq!(
            ctx.instantiate(&hole).unwrap(),
            Expr::lit(fln_core::expr::Literal::Nat(
                fln_core::expr::NatLit::from_u64(0)
            ))
        );
    }

    #[test]
    fn constant_result_discrimination_preserves_partial_function_types() {
        let mut ctx = context();
        let succ = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&succ).unwrap(),
            Some(RigidTypeHead::Forall)
        );
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&Expr::app(succ.clone(), zero.clone()))
                .unwrap(),
            Some(RigidTypeHead::Inductive(Name::from_components(["Nat"])))
        );
        let wrapped = Expr::mdata(KVMap::new(), succ.clone());
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&wrapped).unwrap(),
            Some(RigidTypeHead::Forall)
        );
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&Expr::app(wrapped, zero.clone()))
                .unwrap(),
            Some(RigidTypeHead::Inductive(Name::from_components(["Nat"])))
        );
        for unknown in [
            Expr::app(Expr::app(succ, zero.clone()), zero),
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![Level::one()]),
            Expr::const_(Name::from_components(["absent"]), vec![]),
        ] {
            assert_eq!(ctx.rigid_rewrite_constant_result(&unknown).unwrap(), None);
        }
    }

    #[test]
    fn constant_result_discrimination_leaves_dependent_results_unknown() {
        let mut ctx = context();
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
        let constructor = Expr::const_(Name::from_components(["Eq", "refl"]), vec![Level::one()]);
        // The unsupplied value binder remains a function type, not Eq.
        let partial = Expr::app(constructor, nat.clone());
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&partial).unwrap(),
            Some(RigidTypeHead::Forall)
        );
        assert_eq!(
            ctx.rigid_rewrite_constant_result(&Expr::app(partial, zero))
                .unwrap(),
            Some(RigidTypeHead::Inductive(Name::from_components(["Eq"])))
        );
        // The result of this fully applied recursor is headed by its motive,
        // not the recursor's name or the function type of a partial application.
        let recursor = Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]);
        let mut applied = recursor;
        for _ in 0..4 {
            applied = Expr::app(applied, nat.clone());
        }
        assert_eq!(ctx.rigid_rewrite_constant_result(&applied).unwrap(), None);
    }

    #[test]
    fn constant_result_spine_walk_is_metered_without_semantic_mutation() {
        let mut ctx = context();
        let before = ctx.txn.clone();
        let mut term = Expr::const_(Name::from_components(["Nat", "succ"]), vec![]);
        for _ in 0..128 {
            term = Expr::mdata(KVMap::new(), term);
        }
        ctx.txn.budget.max_heartbeats = ctx.txn.budget.heartbeats_consumed + 32;
        let problem = ctx.rigid_rewrite_constant_result(&term).unwrap_err();
        assert!(matches!(
            problem,
            NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)
        ));
        assert!(!Context::rewrite_nonmatch(&problem));
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);
        assert_eq!(ctx.txn.env, before.env);
        assert_eq!(ctx.txn.lctx, before.lctx);
        assert!(ctx.equations.is_empty());
    }

    #[test]
    fn disjoint_sorts_and_nonfunction_types_skip_lambda_eta_on_applied_holes() {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};

        let mut ctx = context();
        for source in [
            "def rel (x y : Nat) : Prop := x = y",
            "def natAlias : Type := Nat",
        ] {
            let declaration =
                crate::check_definition_source(source.as_bytes(), &ctx.txn.env, ctx.kernel)
                    .unwrap()
                    .declaration;
            let Outcome::Complete(admitted) = admit(&ctx.txn.env, declaration, ctx.kernel) else {
                panic!("definition admission did not complete");
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("definition was rejected");
            };
            let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                publication,
            ))) = checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
            else {
                panic!("definition publication did not complete");
            };
            ctx.txn.env = publication.environment;
        }
        let nat = Expr::const_(Name::from_components(["Nat"]), vec![]);
        let x_id = FVarId(Name::from_components(["x"]));
        let y_id = FVarId(Name::from_components(["y"]));
        ctx.txn.lctx.add_param(
            x_id.clone(),
            x_id.0.clone(),
            nat.clone(),
            BinderInfo::Default,
        );
        ctx.txn.lctx.add_param(
            y_id.clone(),
            y_id.0.clone(),
            nat.clone(),
            BinderInfo::Default,
        );
        let x = Expr::fvar(x_id);
        let y = Expr::fvar(y_id);

        // Defined proposition `rel x y` vs polymorphic Type-level function `A → A`:
        // rejected by sort disjointness in < 64 heartbeats without assigning `?h`.
        let u = ctx.level().unwrap();
        let carrier = ctx.hole(Expr::sort(Level::succ(u).unwrap())).unwrap();
        let alpha = Expr::forall_e(
            Name::anonymous(),
            carrier.clone(),
            carrier.clone(),
            BinderInfo::Default,
        );
        let pattern = Expr::lam(
            Name::from_components(["bs"]),
            carrier,
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        );
        let rel_type = Expr::forall_e(
            Name::from_components(["x"]),
            nat.clone(),
            Expr::forall_e(
                Name::from_components(["y"]),
                nat.clone(),
                app(
                    Expr::const_(Name::from_components(["rel"]), vec![]),
                    [Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()],
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let proof_hole = ctx.hole(rel_type).unwrap();
        let proof_occurrence = app(proof_hole, [x.clone(), y.clone()]);
        let before = ctx.txn.clone();
        let start = ctx.txn.budget.heartbeats_consumed;
        ctx.txn.budget.max_heartbeats = start + 64;
        assert!(
            !ctx.match_rewrite_occurrence(&pattern, &alpha, &proof_occurrence, true)
                .unwrap()
        );
        assert!(ctx.txn.budget.heartbeats_consumed < start + 64);
        assert_eq!(ctx.txn.mvars, before.mvars);
        assert_eq!(ctx.txn.universes, before.universes);

        // Defined non-function Type `natAlias` vs lambda pattern: rejected by `whnfD`
        // domain check without eta-expanding or assigning `?v`.
        ctx.txn.budget = before.budget.clone();
        let val_type = Expr::forall_e(
            Name::anonymous(),
            nat.clone(),
            Expr::forall_e(
                Name::anonymous(),
                nat,
                Expr::const_(Name::from_components(["natAlias"]), vec![]),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let val_hole = ctx.hole(val_type).unwrap();
        let val_occurrence = app(val_hole, [x, y]);
        let before_val = ctx.txn.clone();
        let start_val = ctx.txn.budget.heartbeats_consumed;
        ctx.txn.budget.max_heartbeats = start_val + 96;
        assert!(
            !ctx.match_rewrite_occurrence(&pattern, &alpha, &val_occurrence, true)
                .unwrap()
        );
        assert!(ctx.txn.budget.heartbeats_consumed < start_val + 96);
        assert_eq!(ctx.txn.mvars, before_val.mvars);
        assert_eq!(ctx.txn.universes, before_val.universes);
    }
}
