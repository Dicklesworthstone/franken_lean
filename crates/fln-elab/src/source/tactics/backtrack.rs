//! Transactional alternatives around the existing term/proof worklists.
//!
//! Checkpoints own semantic state, not work budgets. They are held in a flat
//! driver stack, so cloning a proof never recursively clones its ancestors.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::source) enum Mode {
    First,
    Try,
    Repeat,
    /// `fail_if_success t` (`evalFailIfSuccess`, Lean/Elab/Tactic/BuiltinTactic.lean:273-277):
    /// succeeds, with the state unchanged, exactly when `t` fails.
    FailIfSuccess,
    /// One isolated application of `any_goals`. Failure restores its original goal;
    /// success records that the enclosing controller has at least one successful run.
    AnyGoal,
}
pub(in crate::source) struct Spec<'a> {
    pub mode: Mode,
    pub branches: Vec<Vec<&'a Syntax>>,
}
pub(in crate::source) struct Checkpoint<'a> {
    context: Box<Context>,
    proof: ProofState<'a>,
    spec: Spec<'a>,
    next: usize,
    pub tasks: usize,
    pub values: usize,
}
impl<'a> Checkpoint<'a> {
    pub fn new(
        context: &Context,
        proof: &ProofState<'a>,
        spec: Spec<'a>,
        tasks: usize,
        values: usize,
    ) -> Self {
        Self {
            context: Box::new(context.clone()),
            proof: proof.clone(),
            spec,
            next: 0,
            tasks,
            values,
        }
    }
    pub fn begin(
        &mut self,
        context: &mut Context,
        index: usize,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        context.tick()?;
        context.attempt_depth = self
            .context
            .attempt_depth
            .checked_add(1)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        let body = self
            .spec
            .branches
            .get(self.next)
            .ok_or_else(|| error(TacticError::MalformedScript))?
            .clone();
        self.next += 1;
        let mut proof = self.proof.clone();
        let at = proof
            .work
            .iter()
            .rposition(|work| {
                matches!(
                    work,
                    Work::EndScript(..)
                        | Work::EndControl(_)
                        | Work::EndAttempt(_)
                        | Work::EndOptions(_)
                )
            })
            .map_or(0, |position| position + 1);
        proof.work.insert(at, Work::EndAttempt(index));
        proof.instructions = body;
        proof.cursor = 0;
        Ok(proof)
    }
    pub fn restore(&self, context: &mut Context) {
        let spent = context.txn.budget.heartbeats_consumed;
        // The pin's backtracking restores the environment but keeps the auxiliary-name
        // generator (`Core.SavedState.restore`, vendored Lean/CoreM.lean:407-410), so a name
        // an abandoned branch used is not handed out again.
        let aux_names = context.aux_names.take();
        // A tactic alternative restores its semantic state but retains InfoState
        // (`Tactic.SavedState.restore`, Lean/Elab/Tactic/Basic.lean, defaults to
        // `restoreInfo := false`; Term/TermElabM.lean:393-400). References observed
        // in a failed branch remain editor uses. Keep the collector itself so
        // failed attempts cannot refund its budget or erase an incomplete span.
        // Term/overload checkpoints deliberately keep their own rollback policy.
        let references = context.references.take();
        *context = (*self.context).clone();
        context.txn.budget.heartbeats_consumed = spent;
        context.aux_names = aux_names;
        context.references = references;
    }
    pub fn retry(&self) -> bool {
        self.next < self.spec.branches.len()
    }
    pub fn optional(&self) -> bool {
        matches!(
            self.spec.mode,
            Mode::Try | Mode::Repeat | Mode::FailIfSuccess | Mode::AnyGoal
        )
    }
    /// Whether the body succeeding is this attempt's failure (`fail_if_success`).
    pub fn inverted(&self) -> bool {
        self.spec.mode == Mode::FailIfSuccess
    }
    pub fn finish(
        &self,
        context: &mut Context,
        proof: &mut ProofState<'a>,
    ) -> Result<(), NatDefinitionElabError> {
        context.attempt_depth = self.context.attempt_depth;
        proof.instructions = self.proof.instructions.clone();
        proof.cursor = self.proof.cursor;
        if self.spec.mode == Mode::AnyGoal {
            context.successful_any_goal_attempt(proof)?;
        }
        Ok(())
    }
    pub fn original(self) -> ProofState<'a> {
        self.proof
    }
    /// Commit this iteration, not the entire repetition. The next failure must
    /// restore this successful state, including new goals and local binders.
    /// No progress heuristic can turn `repeat skip` into a successful proof.
    pub fn next_iteration(self, context: &Context, proof: &ProofState<'a>) -> Option<Self> {
        (self.spec.mode == Mode::Repeat)
            .then(|| Self::new(context, proof, self.spec, self.tasks, self.values))
    }
}

/// Only ordinary user-level failures are caught. Unknown/internal scope faults,
/// cancellation and every resource outcome propagate, including nested K1 stops.
pub(in crate::source) fn recoverable(problem: &NatDefinitionElabError) -> bool {
    match problem {
        NatDefinitionElabError::Inference(SourceInferenceError::TacticMacro(reason)) => {
            matches!(reason, crate::tactic_macros::TacticMacroError::Diagnostic { .. })
        }
        NatDefinitionElabError::Inference(SourceInferenceError::OwnedMacroSuspension { .. }) => false,
        NatDefinitionElabError::Inference(SourceInferenceError::Tactic(reason)) => {
            !matches!(
                reason,
                TacticError::MalformedScript
                    | TacticError::UnsupportedTactic(_)
                    | TacticError::ClearNamedPatternEquality
                    | TacticError::AuxLemmaUnsupported(_)
                    | TacticError::ConvUnsupported(_)
                    | TacticError::UnfoldStuckMatch(_)
                    | TacticError::SplitMatchUnsupported
                    | TacticError::SplitBoundDecision
                    | TacticError::SplitDependentCondition
                    | TacticError::ArithmeticUnsupported
                    | TacticError::ArithmeticInvalidCertificate
                    | TacticError::SimpSuggestionUnsupported(_)
                    | TacticError::SimpTraceUnsupported(_)
                    | TacticError::SimpSetUnsupported(_)
                    | TacticError::SimprocUnsupported(_)
            )
        }
        // With a known expected type, these are ordinary elaboration errors.
        // An unknown-type suspension is routed to its owning argument before
        // reaching tactic backtracking; on replay, `first` can try the next
        // branch if the now-known constructor or namespace makes this one fail.
        NatDefinitionElabError::Inference(SourceInferenceError::AnonymousCtor(reason)) => {
            !matches!(
                reason,
                anonymous_ctor::AnonymousCtorError::NestedFieldsUnsupported { .. }
            )
        }
        NatDefinitionElabError::Inference(SourceInferenceError::DottedIdent(reason)) => {
            !matches!(
                reason,
                dotted_ident::DottedIdentError::Overloaded { .. }
            )
        }
        NatDefinitionElabError::Inference(SourceInferenceError::Match(reason)) => {
            !reason.is_capability_gap()
        }
        NatDefinitionElabError::Inference(SourceInferenceError::Recursion(reason)) => {
            // The driver also unwinds through this gate to reach a local
            // function's checkpoint for GeneralizeParameter.
            !reason.is_capability_gap()
        }
        NatDefinitionElabError::Inference(
            SourceInferenceError::UnknownConstant(_)
            | SourceInferenceError::UnknownConstantAt { .. }
            | SourceInferenceError::UnknownMemberConstant(_)
            | SourceInferenceError::UnknownMemberConstantAt { .. }
            // The argument driver handles a blocked callee before it reaches
            // a tactic checkpoint. A rejected label or receiver on a known
            // telescope is an ordinary application failure.
            | SourceInferenceError::InvalidNamedArgument(_)
            | SourceInferenceError::DuplicateNamedArgument(_)
            | SourceInferenceError::InvalidFieldReceiver(_)
            | SourceInferenceError::DanglingDot(_)
            | SourceInferenceError::UnusableFieldParameter(_)
            | SourceInferenceError::InvalidFieldType(_)
            | SourceInferenceError::RecordTerm(
                record_terms::RecordTermError::UnknownField(_)
                | record_terms::RecordTermError::DuplicateField(_)
                | record_terms::RecordTermError::MissingField(_)
                | record_terms::RecordTermError::ProjectionIndex { .. }
                | record_terms::RecordTermError::ProjectionNotStructure
                | record_terms::RecordTermError::ProjectionNonPropFromProp,
            )
            // Multiple successes or a complete set of refuted readings
            // establish an error. An undetermined reading must still escape.
            | SourceInferenceError::AmbiguousTerm { .. }
            | SourceInferenceError::AmbiguousSyntax { .. }
            | SourceInferenceError::AmbiguousEmptyBraces
            | SourceInferenceError::EmptyBraces(..)
            | SourceInferenceError::OverloadFailed { .. }
            | SourceInferenceError::SyntaxChoiceFailed { .. }
            | SourceInferenceError::ExpectedFunction
            | SourceInferenceError::FunctionCoercionAbsent
            | SourceInferenceError::ExpectedType
            | SourceInferenceError::InstanceSynthesisRequired(_)
            | SourceInferenceError::UnresolvedHoles { .. }
            | SourceInferenceError::UnresolvedUniverses
            // The known row's wrong literal type is an ordinary `throwError`
            // in Lean.Elab.SetOption. Missing policy rows and unsupported
            // effects do not establish a pin failure, so remain uncaught.
            | SourceInferenceError::Option(scope::options::OptionRefusal::WrongType { .. })
            // The pin's `throwTypeMismatchError` is an ordinary elaboration error: `first`
            // catches it and tries its next alternative.
            | SourceInferenceError::TypeMismatch { .. }
            // So is each of `elabSubst`'s `▸` refusals (Lean/Elab/BuiltinNotation.lean).
            | SourceInferenceError::Subst(_),
        ) => true,
        NatDefinitionElabError::Inference(SourceInferenceError::Unification(reason)) => {
            match reason.as_ref() {
                UnificationError::NatOffsetMismatch => true,
                UnificationError::Deferred(reason) => !matches!(
                    reason,
                    crate::constraint::unify::UnificationDeferred::InvalidLocalContext
                        | crate::constraint::unify::UnificationDeferred::InvalidTypingContext(_)
                        | crate::constraint::unify::UnificationDeferred::UnknownMetavariable(_)
                ),
                UnificationError::AssignmentCheck { outcome, .. } => matches!(
                    outcome.as_ref(),
                    Outcome::Complete(Verdict::Rejected { .. })
                ),
                UnificationError::Metavariable(crate::mvar::MetavarError::ReadOnly { .. }) => true,
                _ => false,
            }
        }
        NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome)) => {
            matches!(
                outcome.as_ref(),
                Outcome::Complete(Verdict::Rejected { .. })
            )
        }
        NatDefinitionElabError::Inference(SourceInferenceError::ConversionRefused(verdict)) => {
            matches!(
                verdict.as_ref(),
                Verdict::Rejected {
                    class: fln_kernel::verdict::RejectClass::NotDefEq,
                    ..
                }
            )
        }
        _ => false,
    }
}

impl Context {
    pub(in crate::source) fn check_attempt_equation(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if self.attempt_depth == 0 {
            return Ok(());
        }
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::SafeDefinitions;
        self.txn
            .unify(actual, expected, budget)
            .map(|_| ())
            .map_err(|problem| failure(SourceInferenceError::Unification(Box::new(problem))))
    }
    pub(super) fn backtrack_instruction<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Option<Spec<'a>>, NatDefinitionElabError> {
        let Syntax::Node { kind, args, .. } = syntax else {
            return Ok(None);
        };
        if let Some(spec) = self.conv_backtrack_instruction(kind, args)? {
            return Ok(Some(spec));
        }
        let mode = if kind == &parser_kind(&["Tactic", "first"]) {
            Mode::First
        } else if kind == &parser_kind(&["Tactic", "tacticTry_"]) {
            Mode::Try
        } else if kind == &parser_kind(&["Tactic", "tacticRepeat_"]) {
            Mode::Repeat
        } else if kind == &parser_kind(&["Tactic", "failIfSuccess"]) {
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "failIfSuccess"])?;
            Mode::FailIfSuccess
        } else {
            return Ok(None);
        };
        let [keyword, body] = args.as_slice() else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(
            keyword,
            match mode {
                Mode::First => "first",
                Mode::Try => "try",
                Mode::Repeat => "repeat",
                Mode::FailIfSuccess => "fail_if_success",
                Mode::AnyGoal => return Err(error(TacticError::MalformedScript)),
            },
            "alternative keyword",
        )?;
        let mut branches = Vec::new();
        if mode == Mode::First {
            let rows = expect_null_args(body, "tactic alternatives")?;
            if rows.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            // Each alternative is a `group` of its `|` and its sequence.
            for row in rows {
                self.tick()?;
                let pair = expect_node(
                    row,
                    &Name::str(Name::anonymous(), "group"),
                    2,
                    "alternative",
                )?;
                expect_atom(&pair[0], "|", "alternative separator")?;
                branches.push(self.proof_instructions(&pair[1])?);
            }
        } else {
            branches.push(self.proof_instructions(body)?);
        }
        if branches.iter().any(Vec::is_empty) {
            return Err(error(TacticError::MalformedScript));
        }
        Ok(Some(Spec { mode, branches }))
    }

    /// The conv alternatives (`Init/Conv.lean`): `first | … | …` (`Conv.first`, which the pin
    /// evaluates as the tactic's `evalFirst`), `try s` (`first | s | skip`), `repeat s`
    /// (`first | (s); repeat s | skip`) and `fail_if_success s`, each over a conv sequence.
    fn conv_backtrack_instruction<'a>(
        &mut self,
        kind: &Name,
        args: &'a [Syntax],
    ) -> Result<Option<Spec<'a>>, NatDefinitionElabError> {
        let conv = |name: &str| parser_kind(&["Tactic", "Conv", name]);
        let (mode, keyword) = if kind == &conv("first") {
            (Mode::First, "first")
        } else if kind == &conv("convTry_") {
            (Mode::Try, "try")
        } else if kind == &conv("convRepeat_") {
            (Mode::Repeat, "repeat")
        } else if kind == &conv("failIfSuccess") {
            (Mode::FailIfSuccess, "fail_if_success")
        } else {
            return Ok(None);
        };
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "Conv", "conv"])?;
        let [atom, body] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(atom, keyword, "conv alternative keyword")?;
        let mut branches = Vec::new();
        if mode == Mode::First {
            let rows = expect_null_args(body, "conv alternatives")?;
            if rows.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            for row in rows {
                self.tick()?;
                let pair = expect_node(
                    row,
                    &Name::str(Name::anonymous(), "group"),
                    2,
                    "conv alternative",
                )?;
                expect_atom(&pair[0], "|", "conv alternative separator")?;
                branches.push(self.conv_instructions(&pair[1])?);
            }
        } else {
            branches.push(self.conv_instructions(body)?);
        }
        Ok(Some(Spec { mode, branches }))
    }

    pub(super) fn suspend_attempt(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: &ProofGoal,
    ) -> Result<Option<usize>, NatDefinitionElabError> {
        for position in (0..proof.work.len()).rev() {
            self.tick()?;
            match proof.work[position] {
                Work::EndScript(..) | Work::EndControl(_) | Work::EndOptions(_) => return Ok(None),
                Work::EndAttempt(index) => {
                    proof.work.remove(position);
                    proof.work.push(Work::Goal(goal.clone()));
                    return Ok(Some(index));
                }
                _ => {}
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn choice_catches_user_failures_but_never_resource_or_scope_faults() {
        assert!(recoverable(&error(TacticError::ExplicitFailure)));
        assert!(recoverable(&error(TacticError::ApplyMismatch)));
        assert!(recoverable(&failure(SourceInferenceError::Match(
            MatchError::MissingConstructor
        ))));
        assert!(recoverable(&failure(SourceInferenceError::Recursion(
            RecursionError::NotDecreasing
        ))));
        assert!(recoverable(&failure(SourceInferenceError::TypeMismatch {
            actual: "String".to_owned(),
            expected: "Nat".to_owned(),
        })));
        for failure_kind in [
            UnificationError::Cancelled,
            UnificationError::HeartbeatLimit,
            UnificationError::StepLimit { limit: 0 },
            UnificationError::NodeLimit { limit: 0 },
            UnificationError::AssignmentLimit { limit: 0 },
            UnificationError::LooseBoundVariable,
            UnificationError::ExpressionScope,
            UnificationError::Deferred(
                crate::constraint::unify::UnificationDeferred::InvalidLocalContext,
            ),
            UnificationError::Deferred(
                crate::constraint::unify::UnificationDeferred::InvalidTypingContext(
                    crate::constraint::ConstraintId(7),
                ),
            ),
        ] {
            assert!(!recoverable(&failure(SourceInferenceError::Unification(
                Box::new(failure_kind)
            ))));
        }
        for failure_kind in [
            SourceInferenceError::ResourceLimit,
            SourceInferenceError::Scope,
            SourceInferenceError::Recursion(RecursionError::WellFoundedMeasureSearchFailed),
            SourceInferenceError::Match(MatchError::UnsupportedExplicitMotive),
            SourceInferenceError::RecordTerm(record_terms::RecordTermError::ExpectedRecordType),
            SourceInferenceError::SyntaxChoiceUndetermined { alternative: 1 },
        ] {
            assert!(!recoverable(&failure(failure_kind)));
        }
        assert!(!recoverable(&error(TacticError::MalformedScript)));
    }

    #[test]
    fn nonprogressing_repetitions_and_backtracking_cannot_refund_work() {
        for body in [
            "repeat skip",
            "repeat try fail",
            "try repeat skip",
            "first | repeat skip | skip",
            "repeat (first | fail | skip)",
            "any_goals repeat skip",
            "first | any_goals repeat skip | skip",
        ] {
            let source = format!("theorem t : Prop := by {body}");
            let parsed = fln_parse::parse_definition(source.as_bytes()).unwrap();
            let mut pending = vec![parsed.syntax()];
            let syntax = loop {
                let node = pending.pop().expect("proof node");
                if node.kind() == Some(&parser_kind(&["Term", "byTactic"])) {
                    break node;
                }
                if let Syntax::Node { args, .. } = node {
                    pending.extend(args.iter());
                }
            };
            let mut context =
                Context::new(&Environment::new(), Budget::for_stack_bytes(128 * 1024));
            context.txn.budget.max_heartbeats = 400;
            let result = context.term(syntax, Some(Expr::sort(Level::zero())));
            assert!(
                matches!(
                    result,
                    Err(NatDefinitionElabError::Inference(
                        SourceInferenceError::ResourceLimit
                    ))
                ),
                "{body}"
            );
            assert!(context.txn.budget.heartbeats_consumed > 400);
        }
    }
}
