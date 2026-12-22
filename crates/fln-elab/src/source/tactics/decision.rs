//! Constructive proof control over ordinary admitted Decidable dictionaries.
//! Case branches are checked functions; an evaluated dictionary never permits
//! an unselected source branch or written annotation to disappear.
use super::*;
use std::collections::HashSet;

pub(super) fn constant(name: &str, levels: Vec<Level>) -> Expr {
    Expr::const_(Name::from_components(name.split('.')), levels)
}
pub(super) fn apps(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

pub(super) enum DecideMode {
    Elaboration,
    Kernel,
    Native,
}

pub(super) struct DecideConfig {
    pub(super) mode: DecideMode,
    pub(super) revert: bool,
}

/// The pin's `DeclNameGenerator` (vendored Lean/CoreM.lean:74-141) for the declaration being
/// elaborated: `withDeclNameForAuxNaming` sets the prefix to its name
/// (Lean/Elab/Term/TermElabM.lean:679-683), and a theorem's body runs in the child generator
/// `elabAsync` forks (`mkChild`, Lean/Elab/MutualDef.lean:1237-1243, 1314-1318).
#[derive(Clone, Debug)]
pub(in crate::source) struct AuxNames {
    prefix: Name,
    idx: u64,
    /// `parentIdxs`, the most recent fork first.
    parents: Vec<u64>,
}

impl AuxNames {
    pub(in crate::source) fn prefix(&self) -> &Name {
        &self.prefix
    }

    pub(in crate::source) fn has_parents(&self) -> bool {
        !self.parents.is_empty()
    }

    pub(in crate::source) fn indexed_name(&self, base: &Name, index: usize) -> Name {
        self.parents
            .iter()
            .rev()
            .copied()
            .chain(std::iter::once(index as u64))
            .fold(base.clone(), |name, idx| match name.leaf_view() {
                LeafView::Str(last) => Name::str(name.parent(), format!("{last}_{idx}")),
                _ => Name::str(name, format!("_{idx}")),
            })
    }

    pub(in crate::source) fn new(prefix: Name, child: bool) -> Self {
        Self {
            prefix,
            idx: 1,
            parents: if child { vec![1] } else { Vec::new() },
        }
    }

    pub(in crate::source) fn advance(&mut self, count: u64) -> Result<(), NatDefinitionElabError> {
        self.idx = self
            .idx
            .checked_add(count)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        Ok(())
    }

    /// `curr`: `<prefix>.<infix>`, then each parent index and the current one, outermost first,
    /// each appended to the last component as `_<index>` (`Name.appendIndexAfter`).
    fn current(&self, base: &Name) -> Name {
        self.parents
            .iter()
            .rev()
            .chain(std::iter::once(&self.idx))
            .fold(base.clone(), |name, index| match name.leaf_view() {
                LeafView::Str(last) => Name::str(name.parent(), format!("{last}_{index}")),
                _ => Name::str(name, format!("_{index}")),
            })
    }
}

/// The universe parameters of `expr` in the order the pin's `collectLevelParams` meets them
/// (vendored Lean/Util/CollectLevelParams.lean): function before argument, binder domain before
/// body, a constant's levels left to right; each name once.
pub(super) fn level_params_in_order(
    expr: &Expr,
    mut tick: impl FnMut() -> Result<(), NatDefinitionElabError>,
) -> Result<Vec<Name>, NatDefinitionElabError> {
    use fln_core::level::LevelView;
    use std::collections::HashSet;

    let mut found = Vec::new();
    let mut seen_names = HashSet::new();
    let mut seen_expressions = HashSet::new();
    let mut expressions = vec![expr];
    while let Some(expression) = expressions.pop() {
        tick()?;
        if !expression.has_level_param()
            || !seen_expressions.insert(expression.allocation_identity())
        {
            continue;
        }
        let mut levels: Vec<&Level> = Vec::new();
        match expression.node() {
            ExprNode::Sort { level } => levels.push(level),
            ExprNode::Const {
                levels: arguments, ..
            } => levels.extend(arguments.iter().rev()),
            // Pushed in reverse, so the first child is visited first.
            ExprNode::App { f, a } => expressions.extend([a, f]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => expressions.extend([body, binder_type]),
            ExprNode::LetE {
                type_, value, body, ..
            } => expressions.extend([body, value, type_]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => expressions.push(expr),
            _ => {}
        }
        while let Some(level) = levels.pop() {
            tick()?;
            match level.view() {
                LevelView::Param(name) => {
                    if seen_names.insert(name.clone()) {
                        found.push(name.clone());
                    }
                }
                LevelView::Succ(inner) => levels.push(inner),
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    levels.extend([right, left]);
                }
                _ => {}
            }
        }
    }
    Ok(found)
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(in crate::source) enum LevelSource {
    Param(Name),
    MVar(LMVarId),
}

/// Collect both universe parameters and unassigned universe metavariables in
/// `expr` in deterministic first-occurrence order (`level_params_in_order`).
pub(in crate::source) fn level_sources_in_order(
    expr: &Expr,
    mut tick: impl FnMut() -> Result<(), NatDefinitionElabError>,
) -> Result<Vec<LevelSource>, NatDefinitionElabError> {
    use fln_core::level::LevelView;
    use std::collections::HashSet;

    let mut found = Vec::new();
    let mut seen_sources = HashSet::new();
    let mut seen_expressions = HashSet::new();
    let mut expressions = vec![expr];
    while let Some(expression) = expressions.pop() {
        tick()?;
        if (!expression.has_level_param() && !expression.has_level_mvar())
            || !seen_expressions.insert(expression.allocation_identity())
        {
            continue;
        }
        let mut levels: Vec<&Level> = Vec::new();
        match expression.node() {
            ExprNode::Sort { level } => levels.push(level),
            ExprNode::Const {
                levels: arguments, ..
            } => levels.extend(arguments.iter().rev()),
            // Pushed in reverse, so the first child is visited first.
            ExprNode::App { f, a } => expressions.extend([a, f]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => expressions.extend([body, binder_type]),
            ExprNode::LetE {
                type_, value, body, ..
            } => expressions.extend([body, value, type_]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => expressions.push(expr),
            _ => {}
        }
        while let Some(level) = levels.pop() {
            tick()?;
            match level.view() {
                LevelView::Param(name) => {
                    let source = LevelSource::Param(name.clone());
                    if seen_sources.insert(source.clone()) {
                        found.push(source);
                    }
                }
                LevelView::MVar(id) => {
                    let source = LevelSource::MVar(id.clone());
                    if seen_sources.insert(source.clone()) {
                        found.push(source);
                    }
                }
                LevelView::Succ(inner) => levels.push(inner),
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    levels.extend([right, left]);
                }
                _ => {}
            }
        }
    }
    Ok(found)
}

impl Context {
    pub(super) fn decide_proof_goal(
        &mut self,
        goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        self.decide_goal(goal, false)
    }

    /// Execute `by bv_decide` through the Rank-9 [`crate::solver_ports::BvDecideProvider`]
    /// port (wired at Rank 19 in `fln` to `fln-verdict`: 41/41 BitblastConstruct ops +
    /// owned CDCL + independent streaming LRAT/RUP/Resolution checker, zero CaDiCaL).
    ///
    /// FL-INV-06 law: `fln-verdict` never grants admission authority. A SAT model
    /// immediately rejects the goal; a verified UNSAT proof closes the goal ONLY
    /// through an ordinary Lean `Expr` proof term checked by Crucible K1 and
    /// `fln-checker` (direct `Bool.casesOn`/`Eq.refl`, definitional `Eq.refl`, or
    /// `@of_decide_eq_true`).
    pub(super) fn bv_decide_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        let Some(provider) = self.source_scope.bv_decide else {
            return Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                "Tactic", "bvDecide",
            ]))));
        };
        let goal = self.decide_cleanup_and_revert(proof, goal)?;
        self.txn.lctx = goal.lctx.clone();
        let proposition = self.instantiate(&goal.target)?;
        self.require_resolved(std::slice::from_ref(&proposition))?;
        let proposition = self.zeta_locals(&proposition)?;

        let lctx_entries: Vec<(FVarId, Name, Expr)> = goal
            .lctx
            .decls()
            .iter()
            .map(|d| (d.id.clone(), d.user_name.clone(), d.type_.clone()))
            .collect();
        let mode = if self.source_scope.frontier_recursors {
            fln_core::mode::Mode::Frontier
        } else {
            fln_core::mode::Mode::Sound
        };

        match (provider.0)(&self.txn.env, &lctx_entries, &proposition, mode) {
            crate::solver_ports::BvDecidePortOutcome::Counterexample { .. } => {
                Err(error(TacticError::DecisionNotTrue))
            }
            crate::solver_ports::BvDecidePortOutcome::Proved { direct_proof, .. } => {
                if let Some(proof_expr) = direct_proof {
                    return self.close_proof_goal(goal, proof_expr);
                }
                if let Some(refl) = self.try_definitional_eq_refl(&proposition)? {
                    return self.close_proof_goal(goal, refl);
                }
                self.decide_goal(goal, false)
            }
            crate::solver_ports::BvDecidePortOutcome::Unsupported(_)
            | crate::solver_ports::BvDecidePortOutcome::Inconclusive(_) => {
                Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                    "Tactic", "bvDecide",
                ]))))
            }
        }
    }

    /// Execute `by norm_num` through the Rank-9 [`crate::solver_ports::NormNumProvider`]
    /// port (wired at Rank 19 in `fln` to `fln-anvil::norm_num` with independent
    /// `FLNNORMN` certificate verification).
    ///
    /// FL-INV-06 law: a verified `FLNNORMN` certificate never bypasses Crucible K1;
    /// goals close only via definitional `@Eq.refl` or `@of_decide_eq_true`.
    pub(super) fn norm_num_proof_goal(
        &mut self,
        goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        let Some(provider) = self.source_scope.norm_num else {
            return Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                "Tactic", "normNum",
            ]))));
        };
        self.txn.lctx = goal.lctx.clone();
        let proposition = self.instantiate(&goal.target)?;
        self.require_resolved(std::slice::from_ref(&proposition))?;
        let proposition = self.zeta_locals(&proposition)?;

        match (provider.0)(&proposition) {
            crate::solver_ports::NormNumPortOutcome::PropFalse { .. } => {
                Err(error(TacticError::DecisionNotTrue))
            }
            crate::solver_ports::NormNumPortOutcome::PropTrue { .. } => {
                if let Some(refl) = self.try_definitional_eq_refl(&proposition)? {
                    return self.close_proof_goal(goal, refl);
                }
                self.decide_goal(goal, false)
            }
            crate::solver_ports::NormNumPortOutcome::Normalized { .. }
            | crate::solver_ports::NormNumPortOutcome::Unsupported(_)
            | crate::solver_ports::NormNumPortOutcome::Inconclusive(_) => {
                Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                    "Tactic", "normNum",
                ]))))
            }
        }
    }

    /// If `proposition` is `@Eq.{u} α lhs rhs` and `lhs ≡ rhs` definitionally,
    /// construct `@Eq.refl.{u} α lhs`.
    fn try_definitional_eq_refl(
        &mut self,
        proposition: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut args = Vec::new();
        let mut cur = proposition;
        loop {
            match cur.node() {
                ExprNode::App { f, a } => {
                    args.push(a);
                    cur = f;
                }
                ExprNode::MData { expr: inner, .. } => cur = inner,
                _ => break,
            }
        }
        args.reverse();
        let ExprNode::Const { name, levels } = cur.node() else {
            return Ok(None);
        };
        if name != &Name::from_components(["Eq"]) || args.len() != 3 {
            return Ok(None);
        }
        if self.proof_types_match(args[1], args[2])? {
            let refl = apps(
                constant("Eq.refl", levels.clone()),
                [args[0].clone(), args[1].clone()],
            );
            Ok(Some(refl))
        } else {
            Ok(None)
        }
    }

    pub(super) fn kernel_decide_proof_goal(
        &mut self,
        goal: ProofGoal,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.allow_auxiliary_declarations || self.aux_names.is_none() {
            return Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                "Tactic", "decide",
            ]))));
        }
        self.decide_goal(goal, true)
    }

    fn decide_goal(&mut self, goal: ProofGoal, kernel: bool) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let sort = self
            .known_type(&goal.target)?
            .ok_or_else(|| error(TacticError::ExpectedProposition))?;
        if !self.proof_types_match(&sort, &Expr::sort(Level::zero()))? {
            return Err(error(TacticError::ExpectedProposition));
        }
        let proposition = self.instantiate(&goal.target)?;
        self.require_resolved(std::slice::from_ref(&proposition))?;
        // The pin's `preprocessPropToDecide` (Lean/Elab/Tactic/Decide.lean): let-bound locals are
        // unfolded, and a goal that still mentions a local is refused, even where a local
        // dictionary would decide it.
        let unfolded = self.zeta_locals(&proposition)?;
        if unfolded.has_fvar() {
            return Err(error(TacticError::DecideFreeVariables));
        }
        let proposition = if kernel { unfolded } else { proposition };
        let dictionary = self.decision_dictionary(&proposition)?;
        let computation = apps(
            self.decide_constant(),
            [proposition.clone(), dictionary.clone()],
        );
        if !kernel && !self.decision_computes_true(computation.clone())? {
            return Err(error(TacticError::DecisionNotTrue));
        }
        let reflexive = apps(
            constant("Eq.refl", vec![Level::one()]),
            [constant("Bool", vec![]), constant("Bool.true", vec![])],
        );
        // `mkDecideProof` (vendored `Lean/Meta/AppBuilder.lean:593-598`): the reflexivity proof
        // carries its expected type, `@id (decide p = true) rfl` (`mkExpectedPropHint`); `#print`
        // shows it as `of_decide_eq_true (id (Eq.refl true))`. The seed dialect has no `id`.
        let reflexive = if self.txn.env.contains(&Name::from_components(["id"])) {
            let equation = apps(
                constant("Eq", vec![Level::one()]),
                [
                    constant("Bool", vec![]),
                    computation.clone(),
                    constant("Bool.true", vec![]),
                ],
            );
            apps(constant("id", vec![Level::zero()]), [equation, reflexive])
        } else {
            reflexive
        };
        let value = apps(
            constant("of_decide_eq_true", vec![]),
            [proposition.clone(), dictionary, reflexive],
        );
        let value = if kernel {
            // `doKernel` submits the proof directly to the checker with full kernel
            // conversion. The enclosing declaration cites the checked theorem.
            if value.has_fvar() {
                return Err(error(TacticError::DecisionNotTrue));
            }
            let used = level_params_in_order(&proposition, || self.tick())?;
            let levels: Vec<_> = self
                .level_params
                .iter()
                .filter(|name| used.contains(name))
                .cloned()
                .collect();
            let name =
                match self.checked_auxiliary_lemma(proposition.clone(), value, levels.clone()) {
                    Err(NatDefinitionElabError::Inference(
                        SourceInferenceError::TypeObligation(ref outcome),
                    )) if matches!(
                        outcome.as_ref(),
                        Outcome::Complete(Verdict::Rejected { .. })
                    ) && self.decision_computes_false(computation)? =>
                    {
                        return Err(error(TacticError::KernelDecideFalse {
                            proposition,
                            lean_message: None,
                            offset: None,
                        }));
                    }
                    result => result?,
                };
            Expr::const_(name, levels.into_iter().map(Level::param).collect())
        } else {
            value
        };
        // Both checkers must justify the Boolean conversion independently.
        // In particular the actual dictionary and its arguments are retained;
        // successful tactic conversion is not an admission certificate.
        self.close_proof_goal(goal, value)
    }

    pub(in crate::source) fn auxiliary_declarations_are_private(&self) -> bool {
        self.private_auxiliary_declarations
            || (self.source_scope.private_module.is_some()
                && !self.source_scope.public_declarations)
    }

    /// Strip only this module's exact private prefix. Hygiene and generated
    /// suffixes may contain numeric components, which must remain unchanged.
    pub(in crate::source) fn auxiliary_user_name(
        &mut self,
        name: &Name,
    ) -> Result<Name, NatDefinitionElabError> {
        let Some(module) = self.source_scope.private_identity().cloned() else {
            return Ok(name.clone());
        };
        let prefix = Name::num(Name::from_components(["_private"]).append_core(&module), 0);
        let mut suffix = Vec::new();
        let mut cursor = name.clone();
        while cursor != prefix && !cursor.is_anonymous() {
            self.tick()?;
            suffix.push(cursor.clone());
            cursor = cursor.parent();
        }
        if cursor != prefix {
            return Ok(name.clone());
        }
        let mut user = Name::anonymous();
        for component in suffix.into_iter().rev() {
            self.tick()?;
            user = match component.leaf_view() {
                LeafView::Str(text) => Name::str(user, text),
                LeafView::Num(value) if component.component_overflowed() => {
                    Name::num_overflowing(user, value)
                }
                LeafView::Num(value) => Name::num(user, value),
                LeafView::Anonymous => unreachable!("anonymous was excluded above"),
            };
        }
        Ok(user)
    }

    /// `mkAuxDeclName infix` (vendored Lean/CoreM.lean:149-153): the generator's next name that
    /// no constant has, keeping the index it reached.
    pub(in crate::source) fn aux_decl_name(
        &mut self,
        infix: &Name,
    ) -> Result<Name, NatDefinitionElabError> {
        let mut names = self
            .aux_names
            .clone()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let base = names.prefix.append_core(infix);
        loop {
            self.tick()?;
            let generated = names.current(&base);
            // `DeclNameGenerator.mkUniqueName` names auxiliaries of a hidden
            // public body privately, independently of its public owner name.
            let name = if self.private_auxiliary_declarations {
                self.source_scope.private_name(&generated)
            } else {
                generated
            };
            let counterpart = if self.auxiliary_declarations_are_private() {
                self.auxiliary_user_name(&name)?
            } else {
                self.source_scope.private_name(&name)
            };
            // Freshness ignores privacy. An exposed body's logical world may
            // omit private declarations, so consult that checked predecessor
            // only for name collisions, never for typing or reduction.
            let conflict = [&self.txn.env]
                .into_iter()
                .chain(self.generated_name_environment.as_ref())
                .any(|environment| {
                    environment.contains(&name) || environment.contains(&counterpart)
                });
            if !conflict {
                self.aux_names = Some(names);
                return Ok(name);
            }
            names.idx = names
                .idx
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
    }

    /// `native_decide`, and `decide +native` (`evalDecideCore` with `native`, vendored
    /// Lean/Elab/Tactic/Decide.lean:70-100; `elabNativeDecideCore`, :57-68): the decision
    /// `Decidable.decide p inst` is compiled and run by the engine's evaluator (`nativeEqTrue`,
    /// Lean/Meta/Native.lean). When it returns `true`, the axiom
    /// `<decl>._native.<tactic>.ax_… : @Eq Bool (Decidable.decide p inst) true` is added and
    /// the goal closed by `of_decide_eq_true p inst ax`.
    pub(super) fn native_decide_proof_goal(
        &mut self,
        goal: ProofGoal,
        tactic: &str,
    ) -> Result<(), NatDefinitionElabError> {
        use crate::native::{NativeEvaluation, NativeEvaluationError};
        use fln_env::constants::{
            AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
        };

        let tactic_name = Name::from_components([tactic]);
        self.txn.lctx = goal.lctx.clone();
        let sort = self
            .known_type(&goal.target)?
            .ok_or_else(|| error(TacticError::ExpectedProposition))?;
        if !self.proof_types_match(&sort, &Expr::sort(Level::zero()))? {
            return Err(error(TacticError::ExpectedProposition));
        }
        let proposition = self.instantiate(&goal.target)?;
        self.require_resolved(std::slice::from_ref(&proposition))?;
        // `preprocessPropToDecide`: let-bound locals are unfolded, and the unfolded proposition
        // is the one decided; one that still mentions a local is refused.
        let proposition = self.zeta_locals(&proposition)?;
        if proposition.has_fvar() {
            return Err(error(TacticError::DecideFreeVariables));
        }
        let unavailable = || {
            failure(SourceInferenceError::NativeEvaluation(
                NativeEvaluationError::Unavailable,
            ))
        };
        let provider = self.native.clone().ok_or_else(unavailable)?;
        if self.aux_names.is_none() {
            return Err(unavailable());
        }
        // `mkDecide` (vendored Lean/Meta/AppBuilder.lean:589-590).
        let dictionary = self.decision_dictionary(&proposition)?;
        let dictionary = self.instantiate(&dictionary)?;
        let decision = apps(
            self.decide_constant(),
            [proposition.clone(), dictionary.clone()],
        );
        // `nativeEqTrue` (Lean/Meta/Native.lean:38-41): a dictionary from the local context
        // leaves a local in the decision.
        if decision.has_fvar() || decision.has_expr_mvar() || decision.has_level_mvar() {
            return Err(error(TacticError::NativeDecideOpen {
                tactic: tactic_name,
                metavariables: !decision.has_fvar(),
                decision,
            }));
        }
        let levels = level_params_in_order(&decision, || self.tick())?;
        let native = Name::from_components(["_native", tactic]);
        let definition_name =
            self.aux_decl_name(&native.append_core(&Name::from_components(["decl"])))?;
        let definition = DefinitionVal {
            base: ConstantVal {
                name: definition_name.clone(),
                level_params: levels.clone(),
                type_: constant("Bool", vec![]),
            },
            value: decision.clone(),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![definition_name],
        };
        match provider.0.evaluate_bool(&definition) {
            NativeEvaluation::Value(true) => {}
            NativeEvaluation::NoncomputableDependency(dependency) => {
                return Err(error(TacticError::NativeDecideNoncomputable {
                    tactic: tactic_name,
                    dependency,
                    offset: None,
                }));
            }
            NativeEvaluation::Value(false) => {
                return Err(error(TacticError::NativeDecideFalse {
                    tactic: tactic_name,
                    proposition,
                    lean_message: None,
                    offset: None,
                }));
            }
            NativeEvaluation::Unsupported(reason) => {
                return Err(failure(SourceInferenceError::NativeEvaluation(
                    NativeEvaluationError::Unsupported(reason),
                )));
            }
            NativeEvaluation::Inconclusive(reason) => {
                return Err(failure(SourceInferenceError::NativeEvaluationInconclusive(
                    Box::new(reason),
                )));
            }
            NativeEvaluation::InternalFault(fault) => {
                return Err(failure(SourceInferenceError::NativeEvaluation(
                    NativeEvaluationError::Fault(fault),
                )));
            }
        }
        let axiom_name = self.aux_decl_name(&native.append_core(&Name::from_components(["ax"])))?;
        let axiom = AxiomVal {
            base: ConstantVal {
                name: axiom_name.clone(),
                level_params: levels.clone(),
                type_: apps(
                    constant("Eq", vec![Level::one()]),
                    [
                        constant("Bool", vec![]),
                        decision,
                        constant("Bool.true", vec![]),
                    ],
                ),
            },
            is_unsafe: false,
        };
        // Private elaboration visibility requires K1's capability too. The outer
        // facade still admits the recorded axiom through both checkers before
        // publishing the declaration that cites it.
        self.expose_native_axiom(axiom)?;
        // `addDecl` checks the axiom in a task forked from the generator when `Elab.async`
        // holds (vendored Lean/AddDecl.lean:167-169), which advances its index (`mkChild`).
        if self
            .txn
            .options
            .get_bool(&Name::from_components(["Elab", "async"]), true)
            && let Some(names) = &mut self.aux_names
        {
            names.idx = names
                .idx
                .checked_add(1)
                .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        }
        let evidence = Expr::const_(axiom_name, levels.into_iter().map(Level::param).collect());
        let value = apps(
            constant("of_decide_eq_true", vec![]),
            [proposition, dictionary, evidence],
        );
        self.close_proof_goal(goal, value)
    }

    fn expose_native_axiom(
        &mut self,
        axiom: fln_env::constants::AxiomVal,
    ) -> Result<(), NatDefinitionElabError> {
        self.expose_auxiliary_declaration(Declaration::Axiom(axiom))
    }

    /// Check the candidate before later elaboration may refer to its constant.
    /// Final publication still requires the facade's independent checker seat.
    pub(in crate::source) fn admit_auxiliary_into_env(
        &mut self,
        environment: &Environment,
        declaration: Declaration,
    ) -> Result<Environment, NatDefinitionElabError> {
        use fln_core::outcome::InternalFault;
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Admitted, Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};

        self.tick()?;
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let kernel = self
            .kernel
            .narrowed(self.kernel.steps.min(remaining), self.kernel.depth);
        let nonanswer = |outcome| failure(SourceInferenceError::TypeObligation(Box::new(outcome)));
        let admitted = match admit(environment, declaration, kernel) {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(reason) => return Err(nonanswer(Outcome::Inconclusive(reason))),
            Outcome::InternalFault(fault) => return Err(nonanswer(Outcome::InternalFault(fault))),
        };
        let consumption = match &admitted {
            Admitted::Accepted(accepted) => accepted.consumption(),
            Admitted::Rejected { consumption, .. } => *consumption,
        };
        self.txn.budget.heartbeats_consumed = self
            .txn
            .budget
            .heartbeats_consumed
            .checked_add(consumption.steps_used)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        // This is private tactic state, not final engine publication. The outer
        // facade retains its independent checker and trust-surface reporting.
        let checked = match convene(&Council::nobody_was_asked(), admitted) {
            CouncilOutcome::Agreed(checked) => checked,
            CouncilOutcome::KernelRejected {
                class,
                message,
                consumption,
            } => {
                return Err(nonanswer(Outcome::Complete(Verdict::Rejected {
                    class,
                    message,
                    consumption,
                })));
            }
            CouncilOutcome::Halted(_) => {
                return Err(nonanswer(Outcome::InternalFault(InternalFault::new(
                    "FL-INV-02",
                    "an empty local auxiliary-declaration council halted",
                ))));
            }
        };
        match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                publication,
            ))) => Ok(publication.environment),
            Outcome::Complete(_) => Err(nonanswer(Outcome::InternalFault(InternalFault::new(
                "FL-INV-02",
                "a fresh checked auxiliary declaration did not commit",
            )))),
            Outcome::Inconclusive(reason) => Err(nonanswer(Outcome::Inconclusive(reason))),
            Outcome::InternalFault(fault) => Err(nonanswer(Outcome::InternalFault(fault))),
        }
    }

    pub(in crate::source) fn expose_auxiliary_declaration(
        &mut self,
        declaration: Declaration,
    ) -> Result<(), NatDefinitionElabError> {
        let base = self.txn.env.clone();
        let added = match &declaration {
            Declaration::Axiom(v) => Some(v.base.name.clone()),
            Declaration::Defn(v) => Some(v.base.name.clone()),
            Declaration::Thm(v) => Some(v.base.name.clone()),
            Declaration::Opaque(v) => Some(v.base.name.clone()),
            Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_) => None,
        };
        let next = self.admit_auxiliary_into_env(&base, declaration.clone())?;
        self.registry_cache
            .advance_for_new_declaration(&base, &next);
        self.txn
            .registry_cache
            .advance_for_new_declaration(&base, &next);
        if let Some(added) = &added {
            self.simp_key_cache
                .advance_for_new_declaration(&base, &next, added);
        }
        if base.has_same_extensions(&next)
            && base.has_same_metadata_validation(&next)
            && next.len() > base.len()
            && self
                .synth_instance_cache
                .snapshot
                .as_ref()
                .is_some_and(|(env, ..)| env.has_same_snapshot(&base))
        {
            let cache = std::sync::Arc::make_mut(&mut self.synth_instance_cache);
            if let Some((env, ..)) = cache.snapshot.as_mut() {
                *env = next.clone();
            }
        }
        self.txn.env = next;
        self.auxiliary_declarations.push(declaration);
        Ok(())
    }

    /// Select the proof mode from `Lean.Parser.Tactic.DecideConfig`.
    #[inline(never)]
    pub(super) fn decision_instruction(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        instruction: &Syntax,
        keyword: &Syntax,
        config: &Syntax,
        native_tactic: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let cfg = self.decide_config(config, native_tactic)?;
        let saved_work = proof.work.len();
        let checkpoint = match self.guarded_binding_decision.as_ref() {
            Some(GuardedBindingDecision::Pending(at))
                if deprecated::syntax_span(instruction).is_some_and(|(start, _)| start == at.0) =>
            {
                Some((self.clone(), goal.clone()))
            }
            _ => None,
        };
        if cfg.revert {
            goal = self.decide_cleanup_and_revert(proof, goal)?;
        }
        let Err(mut problem) = (match cfg.mode {
            DecideMode::Elaboration => self.decide_proof_goal(goal),
            DecideMode::Kernel => self.kernel_decide_proof_goal(goal),
            DecideMode::Native => self.native_decide_proof_goal(
                goal,
                if native_tactic {
                    "native_decide"
                } else {
                    "decide"
                },
            ),
        }) else {
            return Ok(());
        };
        let NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
            TacticError::NativeDecideFalse { offset, .. }
            | TacticError::NativeDecideNoncomputable { offset, .. }
            | TacticError::KernelDecideFalse { offset, .. },
        )) = &mut problem
        else {
            return Err(problem);
        };
        *offset = deprecated::syntax_span(keyword).and_then(|(start, _)| {
            let local = BytePos(start);
            let Some(site) = &self.source_scope.source_site else {
                return Some(local);
            };
            // Syntax spans use normalized bytes; the diagnostic adds the raw command start.
            let at = site.view.to_original(site.syntax_offset(local)?);
            at.0.checked_sub(site.offset.0).map(BytePos)
        });
        let Some((snapshot, goal)) = checkpoint else {
            return Err(problem);
        };
        // Restore the proof state before the failed decision and retain its work charge.
        // Close only the hypothesis's goal so its enclosing proof still has to check.
        let spent = self.txn.budget.heartbeats_consumed;
        *self = snapshot;
        self.txn.budget.heartbeats_consumed = spent;
        proof.work.truncate(saved_work);
        self.txn.lctx = goal.lctx.clone();
        let sorry = self.labeled_sorry(instruction, goal.target.clone(), true)?;
        self.close_proof_goal(goal, sorry.value)?;
        self.guarded_binding_decision = Some(GuardedBindingDecision::Recovered(Box::new(problem)));
        Ok(())
    }

    /// Mirror `Lean.Elab.Tactic.evalDecideCore`'s `if cfg.revert` branch
    /// (`Lean/Elab/Tactic/Decide.lean:84-89` + `Lean/Meta/Tactic/Cleanup.lean`):
    /// clean up irrelevant hypotheses (keeping indirect propositions and let-values
    /// mentioning relevant locals), then revert all remaining non-aux locals into
    /// a closed proposition for `decide`.
    fn decide_cleanup_and_revert(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let target = self.instantiate(&goal.target)?;
        let mut used = HashSet::new();
        let mut queue: Vec<FVarId> = self.elimination_reads(&target)?.into_iter().collect();
        let expand_queue = |this: &mut Self,
                            used: &mut HashSet<FVarId>,
                            queue: &mut Vec<FVarId>|
         -> Result<bool, NatDefinitionElabError> {
            let mut grew = false;
            while let Some(id) = queue.pop() {
                this.tick()?;
                if !used.insert(id.clone()) {
                    continue;
                }
                grew = true;
                if let Some(local) = goal.lctx.find(&id).cloned() {
                    let ty = this.instantiate(&local.type_)?;
                    for dep in this.elimination_reads(&ty)? {
                        if !used.contains(&dep) {
                            queue.push(dep);
                        }
                    }
                    if let Some(val) = &local.value {
                        let val = this.instantiate(val)?;
                        for dep in this.elimination_reads(&val)? {
                            if !used.contains(&dep) {
                                queue.push(dep);
                            }
                        }
                    }
                }
            }
            Ok(grew)
        };
        expand_queue(self, &mut used, &mut queue)?;
        // `collectProps` fixed point (`Cleanup.lean:45-61`): include any proposition
        // hypothesis or let-binding whose type/value mentions a relevant local.
        loop {
            let mut added_any = false;
            for local in goal.lctx.decls() {
                self.tick()?;
                if used.contains(&local.id) || self.is_matrix_hypothesis(local) {
                    continue;
                }
                let ty = self.instantiate(&local.type_)?;
                let is_prop = match self.known_type(&ty)? {
                    Some(sort) => matches!(
                        self.whnf(&sort)?.node(),
                        ExprNode::Sort { level } if level.normalize().is_zero()
                    ),
                    None => false,
                };
                let mut include = is_prop && !self.elimination_reads(&ty)?.is_disjoint(&used);
                if !include && let Some(val) = &local.value {
                    let val = self.instantiate(val)?;
                    include = !self.elimination_reads(&val)?.is_disjoint(&used);
                }
                if include {
                    queue.push(local.id.clone());
                    added_any |= expand_queue(self, &mut used, &mut queue)?;
                }
            }
            if !added_any {
                break;
            }
        }
        let to_clear: HashSet<FVarId> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| !used.contains(&local.id))
            .map(|local| local.id.clone())
            .collect();
        if !to_clear.is_empty() && self.clear_blocker(&goal, &to_clear)?.is_none() {
            goal = self.cleared_proof_goal(proof, goal, &to_clear)?;
        }
        let aux_to_clear: Vec<FVarId> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| self.is_matrix_hypothesis(local))
            .map(|local| local.id.clone())
            .collect();
        if !aux_to_clear.is_empty() {
            goal = self.try_clear_proof_locals(proof, goal, &aux_to_clear)?;
        }
        let to_revert: HashSet<FVarId> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| !self.is_matrix_hypothesis(local))
            .map(|local| local.id.clone())
            .collect();
        if !to_revert.is_empty() {
            let (child, _) = self.reverted_proof_goal(proof, goal, to_revert)?;
            goal = child;
        }
        Ok(goal)
    }

    fn decide_config(
        &mut self,
        config: &Syntax,
        native_tactic: bool,
    ) -> Result<DecideConfig, NatDefinitionElabError> {
        let [items] = expect_node(
            config,
            &parser_kind(&["Tactic", "optConfig"]),
            1,
            "decide config",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let native_field = Name::from_components(["native"]);
        let kernel_field = Name::from_components(["kernel"]);
        let revert_field = Name::from_components(["revert"]);
        let mut native = false;
        let mut kernel = false;
        let mut revert = false;
        for item in expect_null_args(items, "decide config items")? {
            self.tick()?;
            let [item] = expect_node(
                item,
                &parser_kind(&["Tactic", "configItem"]),
                1,
                "decide config item",
            )?
            else {
                return Err(error(TacticError::MalformedScript));
            };
            let Syntax::Node { kind, args, .. } = item else {
                return Err(error(TacticError::MalformedScript));
            };
            let (field, enabled) = match args.as_slice() {
                [
                    Syntax::Atom { val: sign, .. },
                    Syntax::Ident { val: field, .. },
                ] if (kind == &parser_kind(&["Tactic", "posConfigItem"]) && sign == "+")
                    || (kind == &parser_kind(&["Tactic", "negConfigItem"]) && sign == "-") =>
                {
                    (field, sign == "+")
                }
                [
                    Syntax::Atom { val: open, .. },
                    Syntax::Ident { val: field, .. },
                    Syntax::Atom { val: assign, .. },
                    Syntax::Ident { val: value, .. },
                    Syntax::Atom { val: close, .. },
                ] if kind == &parser_kind(&["Tactic", "valConfigItem"])
                    && open == "("
                    && assign == ":="
                    && close == ")"
                    && (value == &Name::from_components(["true"])
                        || value == &Name::from_components(["false"])) =>
                {
                    (field, value == &Name::from_components(["true"]))
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            if field == &native_field {
                native = enabled;
            } else if field == &kernel_field {
                kernel = enabled;
            } else if field == &revert_field {
                revert = enabled;
            } else {
                return Err(error(TacticError::MalformedScript));
            }
        }
        let mode = match (native || native_tactic, kernel) {
            (true, true) => {
                return Err(error(TacticError::DecideConflictingModes { native_tactic }));
            }
            (true, false) => DecideMode::Native,
            (false, true) => DecideMode::Kernel,
            (false, false) => DecideMode::Elaboration,
        };
        Ok(DecideConfig { mode, revert })
    }

    /// `expr` with every let-bound local of the current context replaced by its value (the pin's
    /// `zetaReduce`). One pass from the newest local suffices: a value mentions only older ones.
    pub(in crate::source) fn zeta_locals(
        &mut self,
        expr: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut current = expr.clone();
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            let Some(value) = &local.value else {
                continue;
            };
            let abstracted = current
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if abstracted.has_loose_bvar(0) {
                let value = self.instantiate(value)?;
                current = abstracted
                    .subst_loose(0, std::slice::from_ref(&value))
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
            }
        }
        Ok(current)
    }

    /// The Boolean decision the tactic evaluates. The pin builds it with `mkDecide`,
    /// whose head is `Decidable.decide` (vendored Lean/Meta/AppBuilder.lean:589-590); a
    /// plain `decide` exists there only as an `export` alias, which is no
    /// constant at all. The frozen seed dialect has no `Decidable.decide` and
    /// names the same function `decide`, so the seed spelling is used only where
    /// the pin's constant is absent; it goes when the seed is retired
    /// (franken_lean-z8j.1.8).
    pub(in crate::source) fn decide_constant(&self) -> Expr {
        let pinned = Name::from_components(["Decidable", "decide"]);
        if self.txn.env.contains(&pinned) {
            Expr::const_(pinned, vec![])
        } else {
            constant("decide", vec![])
        }
    }

    /// Recover the universe telescope of a closed conversion query, including
    /// levels occurring only in local binder types or let-bound dictionaries.
    /// Expression closure does not close universe parameters. In particular,
    /// passing an empty telescope after closing a polymorphic local context
    /// makes a valid decision query look like an out-of-scope kernel term.
    ///
    /// This is syntax collection, not universe inference or proof admission.
    /// Callers must instantiate and check for unresolved holes first; the final
    /// declaration still has to pass both ordinary checkers at its own telescope.
    fn decision_level_params(
        &mut self,
        terms: &[&Expr],
    ) -> Result<Vec<Name>, NatDefinitionElabError> {
        use fln_core::level::LevelView;
        use std::collections::{BTreeSet, HashSet};

        let mut parameters = BTreeSet::new();
        let mut expressions = terms.to_vec();
        let mut seen_expressions = HashSet::new();
        let mut levels = Vec::new();
        while let Some(expression) = expressions.pop() {
            self.tick()?;
            if !seen_expressions.insert(expression.allocation_identity()) {
                continue;
            }
            match expression.node() {
                ExprNode::Sort { level } => levels.push(level),
                ExprNode::Const {
                    levels: arguments, ..
                } => levels.extend(arguments),
                ExprNode::App { f, a } => expressions.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    expressions.extend([binder_type, body]);
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    expressions.extend([type_, value, body]);
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    expressions.push(expr);
                }
                _ => {}
            }
        }
        let mut seen_levels = HashSet::new();
        while let Some(level) = levels.pop() {
            self.tick()?;
            if !seen_levels.insert(std::ptr::from_ref(level)) {
                continue;
            }
            match level.view() {
                LevelView::Param(name) => {
                    parameters.insert(name.clone());
                }
                LevelView::Succ(inner) => levels.push(inner),
                LevelView::Max(left, right) | LevelView::IMax(left, right) => {
                    levels.extend([left, right]);
                }
                _ => {}
            }
        }
        Ok(parameters.into_iter().collect())
    }

    /// Source WHNF and the pattern unifier intentionally do not implement the
    /// complete kernel evaluator. Close the relevant local telescope and ask
    /// the existing K1 conversion query; this is tactic selection, not admission.
    /// Final admission retains the unmodified dictionary and checks both seats.
    pub(super) fn decision_computes_true(
        &mut self,
        computation: Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.decision_computes(computation, "Bool.true")
    }

    /// The `false` direction of the same evaluation, for the pin's
    /// `contradiction` decide arm (Lean/Meta/Tactic/Contradiction.lean:199):
    /// a closed hypothesis whose decision computes `false` is refutable.
    pub(super) fn decision_computes_false(
        &mut self,
        computation: Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.decision_computes(computation, "Bool.false")
    }

    fn decision_computes(
        &mut self,
        mut computation: Expr,
        constructor: &str,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut truth = constant(constructor, vec![]);
        let mut needed = self.elimination_reads(&computation)?;
        for mut local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            if !needed.remove(&local.id) {
                continue;
            }
            local.type_ = self.instantiate(&local.type_)?;
            needed.extend(self.elimination_reads(&local.type_)?);
            if let Some(value) = &local.value {
                let value = self.instantiate(value)?;
                needed.extend(self.elimination_reads(&value)?);
                local.value = Some(value);
            }
            computation = self.close_equality_binder(&local, computation, true)?;
            truth = self.close_equality_binder(&local, truth, true)?;
        }
        if !needed.is_empty() || computation.has_fvar() || truth.has_fvar() {
            return Err(failure(SourceInferenceError::Scope));
        }
        self.require_resolved(&[computation.clone(), truth.clone()])?;
        let parameters = self.decision_level_params(&[&computation, &truth])?;
        let budget = &self.txn.budget;
        let remaining = if budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            budget
                .max_heartbeats
                .saturating_sub(budget.heartbeats_consumed)
        };
        let kernel = self
            .kernel
            .narrowed(self.kernel.steps.min(remaining), self.kernel.depth);
        // The pin's `decide` / `simpUsingDecide` / `contradiction` evaluate the
        // `Decidable` instance under `withAtLeastTransparency .default`
        // (vendored `Lean/Elab/Tactic/Decide.lean:92`): `@[irreducible]`
        // definitions stay folded unless an enclosing `with_unfolding_all`
        // raised transparency to `.all`.
        let empty_opaque = std::collections::BTreeSet::new();
        let reducibility =
            if self.tactic_transparency == Some(UnificationTransparency::SafeDefinitions) {
                None
            } else {
                Some(crate::reducibility::table(&self.txn.env).map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Reducibility(error),
                    )))
                })?)
            };
        let opaque_definitions = reducibility
            .as_ref()
            .map_or(&empty_opaque, |table| table.opaque_definitions());
        let outcome = fln_kernel::check_def_eq_with_unfolding(
            &self.txn.env,
            &parameters,
            &computation,
            &truth,
            kernel,
            fln_kernel::DefEqUnfolding {
                opaque_definitions,
                unfold_theorems: false,
                allow_unsafe: false,
            },
        );
        if let Outcome::Inconclusive(problem) = &outcome
            && let fln_core::outcome::InconclusiveCause::ResourceExhausted { usage } =
                &problem.cause
            && matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps)
        {
            self.txn.budget.heartbeats_consumed = self
                .txn
                .budget
                .heartbeats_consumed
                .saturating_add(usage.observed);
        }
        match outcome {
            Outcome::Complete(verdict) => {
                let consumed = match &verdict {
                    Verdict::Accepted { consumption } | Verdict::Rejected { consumption, .. } => {
                        consumption.steps_used
                    }
                };
                self.txn.budget.heartbeats_consumed = self
                    .txn
                    .budget
                    .heartbeats_consumed
                    .checked_add(consumed)
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                // Charge successful and failed conversions alike. Backtracking
                // may restore proof state but must not refund evaluation work.
                self.tick()?;
                Ok(verdict.is_accepted())
            }
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    /// Returns the 2-branch (`isFalse`/`isTrue`) eliminator for `Decidable`:
    /// `"Decidable.falseTrueCases"` under Lean v4.36+ (`class Decidable | intro`,
    /// whose `Decidable.rec` takes 1 minor), and `"Decidable.rec"` under the
    /// 2-constructor seed.
    pub(in crate::source) fn decidable_cases_eliminator(&self) -> &'static str {
        if matches!(
            self.txn
                .env
                .find(&Name::from_components(["Decidable", "rec"])),
            Some(fln_env::constants::ConstantInfo::Rec(rec)) if rec.num_minors == 1
        ) && self
            .txn
            .env
            .contains(&Name::from_components(["Decidable", "falseTrueCases"]))
        {
            "Decidable.falseTrueCases"
        } else {
            "Decidable.rec"
        }
    }

    fn lctx_has_decidable_local(&self) -> bool {
        let decidable = Name::from_components(["Decidable"]);
        let known_non_decidable = [
            Name::from_components(["Not"]),
            Name::from_components(["Ne"]),
            Name::from_components(["LE", "le"]),
            Name::from_components(["LT", "lt"]),
            Name::from_components(["GE", "ge"]),
            Name::from_components(["GT", "gt"]),
            Name::from_components(["Dvd", "dvd"]),
            Name::from_components(["Nat", "le"]),
            Name::from_components(["Nat", "lt"]),
            Name::from_components(["Int", "le"]),
            Name::from_components(["Int", "lt"]),
        ];
        self.txn.lctx.decls().iter().any(|local| {
            if matches!(local.binder_info, BinderInfo::InstImplicit) {
                return true;
            }
            let mut cursor = &local.type_;
            let mut depth = 0usize;
            while depth < 64 {
                depth += 1;
                match cursor.node() {
                    ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } => {
                        cursor = body;
                    }
                    _ => break,
                }
            }
            let mut head = cursor;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                head = f;
            }
            match head.node() {
                ExprNode::Sort { .. } => false,
                ExprNode::Const { name, .. } => {
                    if *name == decidable {
                        return true;
                    }
                    match self.txn.env.find(name) {
                        Some(
                            fln_env::constants::ConstantInfo::Induct(_)
                            | fln_env::constants::ConstantInfo::Ctor(_)
                            | fln_env::constants::ConstantInfo::Axiom(_)
                            | fln_env::constants::ConstantInfo::Opaque(_)
                            | fln_env::constants::ConstantInfo::Thm(_)
                            | fln_env::constants::ConstantInfo::Quot(_),
                        ) => false,
                        _ => !known_non_decidable.contains(name),
                    }
                }
                _ => true,
            }
        })
    }

    /// Synthesize the exact canonical `Decidable` instance for ground elementary
    /// propositions (`True`, `False`, `Nat`/`Int` comparisons and divisibility,
    /// `Bool` equality, and propositional connectives) without running full
    /// typeclass search, whenever no local, erased, scoped, or non-canonical
    /// source-defined `Decidable*` instance could override it.
    pub(in crate::source) fn try_canonical_decidable(
        &mut self,
        proposition: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if proposition.has_loose_bvars()
            || proposition.has_expr_mvar()
            || proposition.has_level_mvar()
            || self.lctx_has_decidable_local()
        {
            return Ok(None);
        }
        let registry = self.instance_registry()?;
        let classes = [
            Name::from_components(["Decidable"]),
            Name::from_components(["DecidableEq"]),
            Name::from_components(["DecidableRel"]),
            Name::from_components(["DecidablePred"]),
        ];
        if registry.has_scoped_override_for_classes(&self.source_scope.instance_scopes, &classes) {
            return Ok(None);
        }
        let canonical_names = [
            Name::from_components(["instDecidableTrue"]),
            Name::from_components(["instDecidableFalse"]),
            Name::from_components(["Nat", "decLe"]),
            Name::from_components(["Nat", "decLt"]),
            Name::from_components(["instDecidableEqNat"]),
            Name::from_components(["Nat", "decidable_dvd"]),
            Name::from_components(["Int", "decLe"]),
            Name::from_components(["Int", "decLt"]),
            Name::from_components(["Int", "instDecidableEq"]),
            Name::from_components(["Int", "decidableDvd"]),
            Name::from_components(["instDecidableEqBool"]),
            Name::from_components(["instDecidableNot"]),
            Name::from_components(["instDecidableAnd"]),
            Name::from_components(["instDecidableOr"]),
            Name::from_components(["instDecidableIff"]),
        ];
        for class in &classes {
            if registry.candidates(class).iter().any(|entry| {
                registry
                    .imported_instance_parameters(&entry.declaration)
                    .is_none()
                    && !canonical_names.contains(&entry.declaration)
            }) {
                return Ok(None);
            }
        }
        self.canonical_decidable_expr(proposition, Some(registry.as_ref()), 0)
    }

    pub(in crate::source) fn decision_dictionary(
        &mut self,
        proposition: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        if let Some(dictionary) = self.try_canonical_decidable(proposition)? {
            return Ok(dictionary);
        }
        let domain = Expr::app(constant("Decidable", vec![]), proposition.clone());
        let inst_start = self.instance_goals.len();
        let dictionary = self.instance_hole(domain)?;
        self.resolve_instances_from(inst_start, true, false)?;
        let hole_id = match dictionary.node() {
            ExprNode::MVar { id } => Some(id.clone()),
            _ => None,
        };
        let dictionary = self.instantiate(&dictionary)?;
        // Resolve this tactic's dictionary only. Unrelated outer instance goals
        // may still depend on later fields or explicitly unsolved proof holes.
        if dictionary.has_expr_mvar() || dictionary.has_level_mvar() {
            return Err(match hole_id {
                Some(id) => self.instance_synthesis_failure(&id)?,
                None => failure(SourceInferenceError::InstanceSynthesisRequired(None)),
            });
        }
        Ok(dictionary)
    }

    fn decision_branch(
        &mut self,
        name: &Name,
        domain: Expr,
        target: &Expr,
    ) -> Result<(Expr, ProofGoal), NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let function_type = Expr::forall_e(
            name.clone(),
            domain.clone(),
            target.clone(),
            BinderInfo::Default,
        );
        let (value, mut goal) = self.proof_goal(function_type)?;
        let id = FVarId(self.fresh_name()?);
        self.txn
            .lctx
            .add_param(id.clone(), name.clone(), domain, BinderInfo::Default);
        goal.target = target.clone();
        goal.introduced
            .push(self.txn.lctx.find(&id).expect("case evidence").clone());
        goal.lctx = self.txn.lctx.clone();
        self.txn.lctx = saved;
        Ok((value, goal))
    }

    pub(in crate::source) fn split_decision_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: Name,
        proposition: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        if !self.proof_types_match(&proposition.type_, &Expr::sort(Level::zero()))? {
            return Err(error(TacticError::ExpectedProposition));
        }
        let proposition = self.instantiate(&proposition.value)?;
        // The pin's by_cases macro opens Classical while elaborating the
        // dependent conditional (Init/ByCases.lean). Activate its *registered*
        // scoped instances rather than manufacturing a propDecidable call:
        // ordinary priorities, local dictionaries and erasures still matter.
        // The scope ends before either branch, including after a failed search.
        self.tick()?;
        let mut scopes = self.source_scope.instance_scopes.clone();
        scopes
            .activate(&self.txn.env, &Name::from_components(["Classical"]))
            .map_err(instances::registry_error)?;
        let saved = std::mem::replace(&mut self.source_scope.instance_scopes, scopes);
        let saved_synth_cache = std::sync::Arc::clone(&self.synth_instance_cache);
        let dictionary = self.decision_dictionary(&proposition);
        self.source_scope.instance_scopes = saved;
        self.synth_instance_cache = saved_synth_cache;
        let dictionary = dictionary?;
        let target_type = self
            .known_type(&goal.target)?
            .ok_or_else(|| error(TacticError::ExpectedGoal))?;
        let universe = self.sort_level(&Typed {
            value: goal.target.clone(),
            type_: target_type,
        })?;
        let (yes, yes_goal) = self.decision_branch(&name, proposition.clone(), &goal.target)?;
        let negative = Expr::app(constant("Not", vec![]), proposition.clone());
        let (no, no_goal) = self.decision_branch(&name, negative, &goal.target)?;
        let parent_tag = self
            .goal_tags
            .get(&goal.id)
            .cloned()
            .unwrap_or_else(Name::anonymous);
        // Lean 4's `by_cases h : p` expands to `if h : p then ?pos else ?neg` (`Init/ByCases.lean`).
        self.goal_tags.insert(
            yes_goal.id.clone(),
            super::super::trace::append_tag(&parent_tag, &Name::from_components(["pos"])),
        );
        self.goal_tags.insert(
            no_goal.id.clone(),
            super::super::trace::append_tag(&parent_tag, &Name::from_components(["neg"])),
        );
        let value = apps(
            constant("dite", vec![universe]),
            [goal.target.clone(), proposition, dictionary, yes, no],
        );
        // The parent closes only after both branches, retaining even unused
        // branch obligations. LIFO publication exposes the positive case first.
        proof.work.push(Work::Close(goal, value));
        proof.work.push(Work::Goal(no_goal));
        proof.work.push(Work::Goal(yes_goal));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        Context::new(
            &Environment::new(),
            Budget::for_stack_bytes(2 * 1024 * 1024),
        )
    }

    #[test]
    fn decision_collects_binder_and_constant_universes_from_both_endpoints() {
        let a = Name::from_components(["a"]);
        let z = Name::from_components(["z"]);
        let left = Expr::forall_e(
            Name::anonymous(),
            Expr::sort(Level::param(z.clone())),
            Expr::sort(Level::param(a.clone())),
            BinderInfo::Default,
        );
        let right = constant("polymorphic", vec![Level::param(z.clone())]);
        assert_eq!(
            context().decision_level_params(&[&left, &right]).unwrap(),
            vec![a, z]
        );
    }

    #[test]
    fn decision_collects_universes_used_only_by_a_let_value() {
        let u = Name::from_components(["u"]);
        let term = Expr::let_e(
            Name::anonymous(),
            Expr::sort(Level::one()),
            constant("dictionary", vec![Level::param(u.clone())]),
            Expr::sort(Level::zero()),
            false,
        );
        assert_eq!(context().decision_level_params(&[&term]).unwrap(), vec![u]);
    }

    #[test]
    fn decision_universe_collection_preserves_sharing_and_charges_work() {
        let u = Name::from_components(["u"]);
        let mut term = Expr::sort(Level::param(u.clone()));
        for _ in 0..24 {
            term = Expr::app(term.clone(), term);
        }
        let mut context = context();
        context.txn.budget.max_heartbeats = 200;
        assert_eq!(context.decision_level_params(&[&term]).unwrap(), vec![u]);
        assert!(context.txn.budget.heartbeats_consumed > 0);
        assert!(context.txn.budget.heartbeats_consumed < 200);
    }

    fn n(name: &str) -> Name {
        Name::from_components(name.split('.'))
    }

    /// The pin's names, measured with v4.32.0: `t1._native.native_decide.ax_1_1` for a theorem
    /// elaborated in a forked generator, `d1._native.native_decide.ax_1` for a definition.
    #[test]
    fn aux_names_append_parent_indices_before_their_own() {
        let base = n("t1._native.native_decide.ax");
        let mut child = AuxNames::new(n("t1"), true);
        assert_eq!(child.current(&base), n("t1._native.native_decide.ax_1_1"));
        child.idx = 3;
        assert_eq!(child.current(&base), n("t1._native.native_decide.ax_1_3"));
        let plain = AuxNames::new(n("d1"), false);
        assert_eq!(
            plain.current(&n("d1._native.decide.ax")),
            n("d1._native.decide.ax_1")
        );
    }

    #[test]
    fn aux_decl_name_skips_names_the_environment_has() {
        let taken = n("t._native.native_decide.ax_1");
        let env = Environment::new()
            .add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: taken,
                        level_params: vec![],
                        type_: Expr::sort(Level::zero()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        context.aux_names = Some(AuxNames::new(n("t"), false));
        let infix = n("_native.native_decide.ax");
        assert_eq!(
            context.aux_decl_name(&infix).unwrap(),
            n("t._native.native_decide.ax_2")
        );
        // The generator keeps the index it reached.
        assert_eq!(
            context
                .aux_decl_name(&n("_native.native_decide.decl"))
                .unwrap(),
            n("t._native.native_decide.decl_2")
        );
        // No generator: the declaration's route did not name one.
        context.aux_names = None;
        assert!(context.aux_decl_name(&infix).is_err());
    }

    #[test]
    fn private_auxiliary_freshness_preserves_numeric_hygiene_components() {
        let user = Name::str(Name::num(n("owner._@.Api"), 7), "_hyg");
        let private_prefix = Name::num(n("_private.Api"), 0);
        let taken = Name::str(user.clone(), "_proof_1");
        let env = Environment::new()
            .add_decl(fln_env::constants::ConstantInfo::Axiom(
                fln_env::constants::AxiomVal {
                    base: fln_env::constants::ConstantVal {
                        name: taken,
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::zero()),
                    },
                    is_unsafe: false,
                },
            ))
            .unwrap();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        context.source_scope.private_module = Some(n("Api"));
        context.aux_names = Some(AuxNames::new(private_prefix.append_core(&user), false));
        assert_eq!(
            context.aux_decl_name(&n("_proof")).unwrap(),
            private_prefix.append_core(&Name::str(user, "_proof_2"))
        );
    }

    #[test]
    fn level_params_are_collected_in_the_pins_order_once_each() {
        let (u, v, w) = (n("u"), n("v"), n("w"));
        let head = constant(
            "f",
            vec![
                Level::param(v.clone()),
                Level::max(Level::param(u.clone()), Level::param(v.clone())).unwrap(),
            ],
        );
        let term = Expr::app(
            head,
            Expr::forall_e(
                Name::anonymous(),
                Expr::sort(Level::param(w.clone()).succ().unwrap()),
                Expr::sort(Level::param(u.clone())),
                BinderInfo::Default,
            ),
        );
        let mut ticks = 0;
        let found = level_params_in_order(&term, || {
            ticks += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(found, vec![v, u, w]);
        assert!(ticks > 0);
    }

    #[test]
    fn decision_universe_collection_cannot_bypass_the_source_budget() {
        let mut context = context();
        context.txn.budget.max_heartbeats = 1;
        let term = Expr::sort(Level::param(Name::from_components(["u"])));
        assert!(matches!(
            context.decision_level_params(&[&term]),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
    }

    fn native_axiom(name: &str, type_: Expr) -> fln_env::constants::AxiomVal {
        fln_env::constants::AxiomVal {
            base: fln_env::constants::ConstantVal {
                name: n(name),
                level_params: vec![],
                type_,
            },
            is_unsafe: false,
        }
    }

    #[test]
    fn native_axiom_visibility_requires_kernel_acceptance() {
        let mut context = context();
        let axiom = native_axiom("nativeAccepted", Expr::sort(Level::zero()));
        context.expose_native_axiom(axiom.clone()).unwrap();
        assert!(context.txn.env.contains(&axiom.base.name));
        assert_eq!(context.auxiliary_declarations.len(), 1);
        assert!(context.txn.budget.heartbeats_consumed > 0);

        let before = context.txn.env.clone();
        let before_count = context.auxiliary_declarations.len();
        let invalid = native_axiom("nativeInvalid", Expr::bvar(0).unwrap());
        let error = context.expose_native_axiom(invalid).unwrap_err();
        assert!(matches!(error,
            NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome))
                if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. }))));
        assert_eq!(context.txn.env, before);
        assert_eq!(context.auxiliary_declarations.len(), before_count);
        assert!(!context.txn.env.contains(&n("nativeInvalid")));
    }

    #[test]
    fn native_axiom_kernel_exhaustion_is_not_visibility_or_rejection() {
        let mut context = context();
        let before = context.txn.env.clone();
        context.kernel = context.kernel.narrowed(0, context.kernel.depth);
        let axiom = native_axiom("nativeStopped", Expr::sort(Level::zero()));
        let error = context.expose_native_axiom(axiom.clone()).unwrap_err();
        assert!(matches!(error,
            NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome))
                if matches!(*outcome, Outcome::Inconclusive(_))));
        assert_eq!(context.txn.env, before);
        assert!(context.auxiliary_declarations.is_empty());
        context.kernel = Budget::for_stack_bytes(2 * 1024 * 1024);
        context.expose_native_axiom(axiom.clone()).unwrap();
        assert!(context.txn.env.contains(&axiom.base.name));
        assert_eq!(context.auxiliary_declarations.len(), 1);
    }
}
