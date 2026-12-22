//! Scoped goal control over the existing proof worklist.
//!
//! A frame suspends sibling goals and continuations, not their metavariable
//! assignments. All-goals maps over the original frontier, never over goals
//! created by the mapped tactic. Deferred close actions retain dependent terms.
use super::*;

/// Matches `Lean.Meta.repeat'Core`'s default `maxIters := 100000`
/// (vendored src/Lean/Meta/Tactic/Repeat.lean:27).
const REPEAT_PRIME_MAX_ITERS: usize = 100_000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Solve,
    Focus,
    All,
    Any,
    RepeatPrime,
    Repeat1Prime,
}
impl Mode {
    pub(super) fn keyword(self) -> &'static str {
        match self {
            Self::Solve => "·",
            Self::Focus => "focus",
            Self::All => "all_goals",
            Self::Any => "any_goals",
            Self::RepeatPrime => "repeat'",
            Self::Repeat1Prime => "repeat1'",
        }
    }

    fn is_attempt(self) -> bool {
        matches!(self, Self::Any | Self::RepeatPrime | Self::Repeat1Prime)
    }

    fn is_repeat_prime(self) -> bool {
        matches!(self, Self::RepeatPrime | Self::Repeat1Prime)
    }
}
/// The pin's `syntax (name := cdot) cdotTk tacticSeqIndentGt : tactic` (`Init/NotationExtra.lean`).
pub(super) fn is_cdot(kind: &Name) -> bool {
    kind == &Name::from_components(["Lean", "cdot"])
}
pub(super) fn mode(kind: &Name) -> Option<Mode> {
    if is_cdot(kind) {
        Some(Mode::Solve)
    } else if kind == &parser_kind(&["Tactic", "focus"]) {
        Some(Mode::Focus)
    } else if kind == &parser_kind(&["Tactic", "allGoals"]) {
        Some(Mode::All)
    } else if kind == &parser_kind(&["Tactic", "anyGoals"]) {
        Some(Mode::Any)
    } else if kind == &parser_kind(&["Tactic", "repeat'"]) {
        Some(Mode::RepeatPrime)
    } else if kind == &parser_kind(&["Tactic", "repeat1'"]) {
        Some(Mode::Repeat1Prime)
    } else {
        None
    }
}
pub(super) fn is_scope(kind: &Name) -> bool {
    kind == &parser_kind(&["Tactic", "set_option"])
        || kind == &parser_kind(&["Tactic", "classical"])
        || kind == &parser_kind(&["Tactic", "open"])
        || transparency_scope(kind).is_some()
}

/// `syntax (name := withReducible) "with_reducible " tacticSeq : tactic` and its siblings
/// (vendored src/Init/Tactics.lean:358-376): the keyword, its kind's last component, and the
/// transparency its body runs at (`evalWithReducible` &c., vendored
/// src/Lean/Elab/Tactic/BuiltinTactic.lean). The body runs on every goal, unfocused.
fn transparency_scope(
    kind: &Name,
) -> Option<(&'static str, &'static str, UnificationTransparency)> {
    [
        (
            "with_reducible",
            "withReducible",
            UnificationTransparency::Abbreviations,
        ),
        (
            "with_reducible_and_instances",
            "withReducibleAndInstances",
            UnificationTransparency::Instances,
        ),
        (
            "with_unfolding_all",
            "withUnfoldingAll",
            UnificationTransparency::SafeDefinitions,
        ),
        (
            "with_unfolding_none",
            "withUnfoldingNone",
            UnificationTransparency::None,
        ),
    ]
    .into_iter()
    .find(|(_, component, _)| kind == &parser_kind(&["Tactic", component]))
}

/// A name's components, root first, each as a one-component name.
fn components(name: &Name) -> Vec<Name> {
    let mut parts = Vec::new();
    let mut current = name.clone();
    while !current.is_anonymous() {
        parts.push(match current.leaf_view() {
            LeafView::Str(s) => Name::str(Name::anonymous(), s),
            LeafView::Num(n) => Name::num(Name::anonymous(), n),
            LeafView::Anonymous => break,
        });
        current = current.parent();
    }
    parts.reverse();
    parts
}

#[derive(Clone)]
struct Case<'a> {
    tag: &'a Syntax,
    names: &'a [Syntax],
}

#[derive(Clone)]
pub(super) struct Frame<'a> {
    mode: Mode,
    body: Vec<&'a Syntax>,
    instructions: Vec<&'a Syntax>,
    cursor: usize,
    waiting: Vec<Work<'a>>,
    // Execution order, reversed exactly once when restoring the outer worklist.
    deferred: Vec<Work<'a>>,
    // A sequencing frame first isolates its left operand, then maps this
    // continuation only over the resulting frontier, not over old siblings.
    after: Option<Vec<&'a Syntax>>,
    // A conversion-mode frame: what its sequence's end does with the goals it leaves.
    conv: Option<Box<super::conv::Finish<'a>>>,
    // The optional `cases`/`induction ... with tac` runs before each branch body. Its
    // completion checks coverage and gives each new goal its own strict script.
    elimination: Option<super::eliminate::PreTactic<'a>>,
    // An all-goals frame over only the first goals of its frontier: how many more it runs on.
    limit: Option<usize>,
    // A `case'` frame: the tag of the goal its current run started on, which a run leaving
    // exactly one goal gives that goal (`evalCase'`'s `g'.setTag mvarTag`).
    retag: Option<Option<Name>>,
    // A case body runs once per selector. Select from the remaining original frontier
    // after the previous body finishes: it may have assigned another goal indirectly.
    cases: Option<std::collections::VecDeque<Case<'a>>>,
    // `any_goals` / `repeat'` / `repeat1'` check each goal in its own transactional attempt.
    // A successful no-op counts; a failed run restores that goal and all its effects.
    attempt_pending: bool,
    attempt_succeeded: bool,
    any_succeeded: bool,
    remaining_iters: usize,
}
impl Context {
    /// The index in `goals` of the goal `case tag` would select among them (`findTag?`): the
    /// first whose tag, macro scopes erased, is `tag`, else ends with it, else starts with it;
    /// `_` is the first goal.
    pub(super) fn case_tag_position(
        &mut self,
        goals: &[ProofGoal],
        tag: &Syntax,
    ) -> Result<usize, NatDefinitionElabError> {
        let [tag] = expect_node(
            tag,
            &Name::from_components(["Lean", "binderIdent"]),
            1,
            "case tag",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let tag = match tag {
            Syntax::Ident { val, .. } => val.erase_macro_scopes(),
            hole if hole.kind() == Some(&parser_kind(&["Term", "hole"])) => {
                return if goals.is_empty() {
                    Err(no_goals(Some(hole)))
                } else {
                    Ok(0)
                };
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        let tags: Vec<Vec<Name>> = goals
            .iter()
            .map(|goal| {
                components(
                    &self
                        .goal_tags
                        .get(&goal.id)
                        .map(Name::erase_macro_scopes)
                        .unwrap_or_else(Name::anonymous),
                )
            })
            .collect();
        let wanted = components(&tag);
        tags.iter()
            .position(|tags| *tags == wanted)
            .or_else(|| tags.iter().position(|tags| tags.ends_with(&wanted)))
            .or_else(|| tags.iter().position(|tags| tags.starts_with(&wanted)))
            .ok_or_else(|| error(TacticError::CaseTagNotFound(tag)))
    }

    /// The goal `case tag` selects (`getCaseGoals` and `findTag?`, vendored
    /// src/Lean/Elab/Tactic/BuiltinTactic.lean): among the visible goals in order, the first
    /// whose tag, macro scopes erased, is `tag`, else ends with it, else starts with it. `_`
    /// selects the main goal. The other goals keep their order.
    pub(super) fn case_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        tag: &Syntax,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        proof.work.push(Work::Goal(goal));
        self.take_case_goal(proof, tag)
    }

    fn take_case_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        tag: &Syntax,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let [tag] = expect_node(
            tag,
            &Name::from_components(["Lean", "binderIdent"]),
            1,
            "case tag",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let wanted = match tag {
            Syntax::Ident { val, .. } => Some(val.erase_macro_scopes()),
            hole if hole.kind() == Some(&parser_kind(&["Term", "hole"])) => None,
            _ => return Err(error(TacticError::MalformedScript)),
        };
        let tag_of = |this: &Self, id: &MVarId| {
            components(
                &this
                    .goal_tags
                    .get(id)
                    .map(Name::erase_macro_scopes)
                    .unwrap_or_else(Name::anonymous),
            )
        };
        // The original frontier down to the first barrier. Unfinished goals from earlier
        // case' runs stay in the frame's deferred list, so cannot be selected again here.
        let mut visible = Vec::new();
        for (index, work) in proof.work.iter().enumerate().rev() {
            self.tick()?;
            match work {
                Work::EndScript(..)
                | Work::EndControl(_)
                | Work::EndAttempt(_)
                | Work::EndOptions(_) => break,
                Work::Goal(other) if !self.txn.mvars.is_assigned(&other.id) => {
                    if wanted.is_none() {
                        visible.push((index, Vec::new()));
                        break;
                    }
                    visible.push((index, tag_of(self, &other.id)));
                }
                _ => {}
            }
        }
        let found = if let Some(tag) = wanted {
            let wanted = components(&tag);
            visible
                .iter()
                .position(|(_, tags)| *tags == wanted)
                .or_else(|| visible.iter().position(|(_, tags)| tags.ends_with(&wanted)))
                .or_else(|| {
                    visible
                        .iter()
                        .position(|(_, tags)| tags.starts_with(&wanted))
                })
                .ok_or_else(|| error(TacticError::CaseTagNotFound(tag)))?
        } else if visible.is_empty() {
            return Err(no_goals(Some(tag)));
        } else {
            0
        };
        let Work::Goal(selected) = proof.work.remove(visible[found].0) else {
            return Err(error(TacticError::MalformedScript));
        };
        Ok(selected)
    }

    /// `case` and `case'` share sequential tag selection and per-goal renaming. Keep
    /// earlier case' results outside the selectable frontier until every selector has run.
    pub(super) fn start_case_control<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        syntax: &'a Syntax,
        body: &'a Syntax,
        prime: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let arguments = expect_null_args(syntax, "case arguments")?;
        if arguments.is_empty() || arguments.len().is_multiple_of(2) {
            return Err(error(TacticError::MalformedScript));
        }
        let mut cases = std::collections::VecDeque::new();
        for (index, case) in arguments.iter().enumerate() {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(case, "|", "case separator")?;
                continue;
            }
            let [tag, names] = expect_node(
                case,
                &parser_kind(&["Tactic", "caseArg"]),
                2,
                "case argument",
            )?
            else {
                return Err(error(TacticError::MalformedScript));
            };
            cases.push_back(Case {
                tag,
                names: expect_null_args(names, "case names")?,
            });
        }
        let first = cases.pop_front().expect("nonempty case arguments");
        let goal = self.case_goal(proof, goal, first.tag)?;
        let mode = if prime { Mode::Focus } else { Mode::Solve };
        self.start_goal_control(proof, goal, body, mode)?;
        proof.controls.last_mut().expect("new case frame").cases = Some(cases);
        self.prepare_case_goal(proof, first.names)
    }

    fn prepare_case_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        names: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let Some(Work::Goal(goal)) = proof.work.pop() else {
            return Err(error(TacticError::MalformedScript));
        };
        // Renaming's close belongs to this run, so a solved body assigns the original
        // goal before the next selector observes the remaining metavariables.
        let goal = self.renamed_proof_goal(proof, goal, names)?;
        let frame = proof
            .controls
            .last_mut()
            .ok_or_else(|| error(TacticError::MalformedScript))?;
        if frame.mode == Mode::Solve {
            self.goal_tags.remove(&goal.id);
        } else {
            frame.retag = Some(self.goal_tags.get(&goal.id).cloned());
        }
        proof.work.push(Work::Goal(goal));
        Ok(())
    }

    /// Lexical scopes wrap the whole visible frontier, not just its main goal.
    /// In particular an enclosed all_goals still sees the caller's siblings,
    /// and an unfinished body returns its goals to the outer sequence.
    pub(super) fn start_tactic_scope<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        kind: &Name,
        args: &'a [Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let instance_scopes = self.source_scope.instance_scopes.clone();
        let mut saved_source_scope = None;
        let transparency = self.tactic_transparency;
        let (body, options) = if let Some((word, component, ambient)) = transparency_scope(kind) {
            let [keyword, sequence] = args else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, word, "transparency tactic")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", component])?;
            let body = self.proof_instructions(sequence)?;
            // The pin's `withTransparency` sets the mode, so an inner scope replaces an outer one.
            self.tactic_transparency = Some(ambient);
            (body, self.txn.options.clone())
        } else if kind == &parser_kind(&["Tactic", "classical"]) {
            let [keyword, sequence] = args else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "classical", "classical tactic")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "classical"])?;
            let body = self.proof_instructions(sequence)?;
            let provider = Name::from_components(["Classical", "propDecidable"]);
            if !self.txn.env.contains(&provider) {
                // An ordinary elaboration failure, not corrupted registry data:
                // `first` may try its next alternative when imports omit this.
                return Err(failure(SourceInferenceError::UnknownConstant(provider)));
            }
            // Lean/Elab/Tactic/Classical.lean adds this already admitted
            // declaration as a LOCAL instance at priority 10. Opening the
            // namespace would activate unrelated instances at other priorities.
            // No persistent registration or new proof authority is installed.
            self.tick()?;
            self.source_scope
                .instance_scopes
                .register_local(&self.txn.env, &provider, 10)
                .map_err(instances::registry_error)?;
            (body, self.txn.options.clone())
        } else if kind == &parser_kind(&["Tactic", "open"]) {
            let instance_start = self.instance_goals.len();
            let (syntax, saved) = self.enter_source_open(args)?;
            let body = match self.proof_instructions(syntax) {
                Ok(body) => body,
                Err(error) => {
                    self.source_scope = saved;
                    return Err(error);
                }
            };
            saved_source_scope = Some((saved, instance_start));
            (body, self.txn.options.clone())
        } else {
            let (syntax, options) = self.enter_source_options(args)?;
            (self.proof_instructions(syntax)?, options)
        };
        let boundary = proof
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
        let scope = OptionScope {
            options,
            instance_scopes,
            source_scope: saved_source_scope,
            transparency,
            instructions: std::mem::replace(&mut proof.instructions, body),
            cursor: proof.cursor + 1,
        };
        proof.cursor = 0;
        proof
            .work
            .insert(boundary, Work::EndOptions(Box::new(scope)));
        Ok(())
    }

    /// Run `body` in place of the instruction just read, as the pin runs a macro's expansion
    /// (`expandEval`, vendored src/Lean/Elab/Tactic/Basic.lean): on every visible goal, the goals
    /// it leaves passed on to the instructions after it. The barrier restores nothing but the
    /// instruction stream.
    pub(super) fn start_macro_scope<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        body: Vec<&'a Syntax>,
    ) -> Result<(), NatDefinitionElabError> {
        if body.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        let boundary = proof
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
        let scope = OptionScope {
            options: self.txn.options.clone(),
            instance_scopes: self.source_scope.instance_scopes.clone(),
            source_scope: None,
            transparency: self.tactic_transparency,
            instructions: std::mem::replace(&mut proof.instructions, body),
            cursor: proof.cursor,
        };
        proof.cursor = 0;
        proof
            .work
            .insert(boundary, Work::EndOptions(Box::new(scope)));
        Ok(())
    }

    pub(super) fn finish_tactic_options<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        scope: OptionScope<'a>,
    ) -> Result<(), NatDefinitionElabError> {
        if proof.cursor != proof.instructions.len() {
            return Err(no_goals(proof.instructions.get(proof.cursor).copied()));
        }
        self.txn.options = scope.options;
        if let Some((source_scope, instance_start)) = scope.source_scope {
            let result = self.resolve_instances_from(instance_start, true, false);
            self.source_scope = source_scope;
            result?;
        } else {
            self.source_scope.instance_scopes = scope.instance_scopes;
        }
        self.tactic_transparency = scope.transparency;
        proof.instructions = scope.instructions;
        proof.cursor = scope.cursor;
        Ok(())
    }

    pub(super) fn suspend_tactic_options(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: &ProofGoal,
    ) -> Result<bool, NatDefinitionElabError> {
        for position in (0..proof.work.len()).rev() {
            self.tick()?;
            match &proof.work[position] {
                Work::EndScript(..) | Work::EndControl(_) | Work::EndAttempt(_) => {
                    return Ok(false);
                }
                Work::EndOptions(_) => {
                    let Work::EndOptions(scope) = proof.work.remove(position) else {
                        unreachable!("option boundary");
                    };
                    self.finish_tactic_options(proof, *scope)?;
                    proof.work.push(Work::Goal(goal.clone()));
                    return Ok(true);
                }
                _ => {}
            }
        }
        Ok(false)
    }

    pub(super) fn start_goal_control<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        syntax: &'a Syntax,
        mode: Mode,
    ) -> Result<(), NatDefinitionElabError> {
        let body = self.proof_instructions(syntax)?;
        self.start_goal_control_body(proof, goal, body, mode, None)
    }

    pub(super) fn start_goal_sequence<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        left: &'a Syntax,
        right: &'a Syntax,
    ) -> Result<(), NatDefinitionElabError> {
        // The pin's operands are single tactics (or a parenthesized sequence); a sequence is
        // what this elaborator's own syntax may still hold.
        let operand = |this: &mut Self, syntax: &'a Syntax| {
            if syntax.kind() == Some(&parser_kind(&["Tactic", "tacticSeq"])) {
                return this.proof_instructions(syntax);
            }
            if let Syntax::Node { kind, args, .. } = syntax
                && kind == &parser_kind(&["Tactic", "paren"])
            {
                let [open, body, close] = args.as_slice() else {
                    return Err(error(TacticError::MalformedScript));
                };
                expect_atom(open, "(", "tactic sequence opening")?;
                expect_atom(close, ")", "tactic sequence closing")?;
                return this.proof_instructions(body);
            }
            Ok(vec![syntax])
        };
        let left = operand(self, left)?;
        let right = operand(self, right)?;
        if right.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        self.start_goal_control_body(proof, goal, left, Mode::Focus, Some(right))
    }

    pub(super) fn start_goal_control_body<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        body: Vec<&'a Syntax>,
        mode: Mode,
        after: Option<Vec<&'a Syntax>>,
    ) -> Result<(), NatDefinitionElabError> {
        if body.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        let frame = Frame {
            mode,
            body: body.clone(),
            instructions: std::mem::replace(&mut proof.instructions, body),
            cursor: std::mem::replace(&mut proof.cursor, 0),
            waiting: std::mem::take(&mut proof.work),
            deferred: Vec::new(),
            after,
            conv: None,
            elimination: None,
            limit: None,
            retag: None,
            cases: None,
            attempt_pending: mode.is_attempt(),
            attempt_succeeded: false,
            any_succeeded: false,
            remaining_iters: REPEAT_PRIME_MAX_ITERS - 1,
        };
        let index = proof.controls.len();
        proof.controls.push(frame);
        proof.work.push(Work::EndControl(index));
        proof.work.push(Work::Goal(goal));
        Ok(())
    }

    pub(super) fn start_elimination_pre_tactic<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        pre_tactic: super::eliminate::PreTactic<'a>,
    ) -> Result<(), NatDefinitionElabError> {
        self.start_goal_control_body(proof, goal, vec![pre_tactic.syntax], Mode::Focus, None)?;
        proof
            .controls
            .last_mut()
            .expect("new elimination pre-tactic frame")
            .elimination = Some(pre_tactic);
        Ok(())
    }

    /// Start one `any_goals` application after its goal has been isolated. The empty
    /// continuation lets either success or rollback return to this same controller.
    pub(super) fn next_any_goal_attempt<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
    ) -> Result<Option<backtrack::Spec<'a>>, NatDefinitionElabError> {
        let Some(frame) = proof.controls.last_mut() else {
            return Ok(None);
        };
        if !frame.attempt_pending {
            return Ok(None);
        }
        if !frame.mode.is_attempt() || proof.cursor != 0 {
            return Err(error(TacticError::MalformedScript));
        }
        frame.attempt_pending = false;
        frame.attempt_succeeded = false;
        proof.instructions.clear();
        Ok(Some(backtrack::Spec {
            mode: backtrack::Mode::AnyGoal,
            branches: vec![frame.body.clone()],
        }))
    }

    pub(super) fn successful_any_goal_attempt(
        &mut self,
        proof: &mut ProofState<'_>,
    ) -> Result<(), NatDefinitionElabError> {
        let Some(frame) = proof.controls.last_mut() else {
            return Err(error(TacticError::MalformedScript));
        };
        if !frame.mode.is_attempt() || frame.attempt_pending {
            return Err(error(TacticError::MalformedScript));
        }
        frame.any_succeeded = true;
        frame.attempt_succeeded = true;
        Ok(())
    }

    /// `body` run, in turn, on the main goal and the `count - 1` visible goals
    /// after it, each with every other goal suspended, as `all_goals` runs its body; the goals
    /// each run leaves come first, in order, then the goals after those `count`.
    pub(super) fn start_limited_all_goals_body<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        body: Vec<&'a Syntax>,
        count: usize,
    ) -> Result<(), NatDefinitionElabError> {
        let tag = self.goal_tags.get(&goal.id).cloned();
        self.start_goal_control_body(proof, goal, body, Mode::All, None)?;
        let frame = proof
            .controls
            .last_mut()
            .ok_or_else(|| error(TacticError::MalformedScript))?;
        frame.limit = Some(count.saturating_sub(1));
        frame.retag = Some(tag);
        Ok(())
    }

    /// `case'`'s run of `body` on `goal` alone, every other goal suspended as `focus` does:
    /// a run leaving exactly one goal gives it `goal`'s tag.
    pub(super) fn start_case_prime_focus_body<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        body: Vec<&'a Syntax>,
    ) -> Result<(), NatDefinitionElabError> {
        let tag = self.goal_tags.get(&goal.id).cloned();
        self.start_goal_control_body(proof, goal, body, Mode::Focus, None)?;
        let frame = proof
            .controls
            .last_mut()
            .ok_or_else(|| error(TacticError::MalformedScript))?;
        frame.retag = Some(tag);
        Ok(())
    }

    /// Put the visible goals (the main goal `main`, then each unassigned goal from the top of
    /// the worklist down to the first barrier) in the order `order` gives them, the first as
    /// the returned main goal. Each goal takes the slot the goal at its new position held, so
    /// every other worklist entry keeps its place. A placement this engine cannot run is
    /// refused as `kind`: a goal run after the close of a goal whose term reads it, a goal
    /// moved across the close of a goal its target mentions, or a visible entry other than a
    /// goal or a close.
    pub(super) fn reorder_visible_goals(
        &mut self,
        proof: &mut ProofState<'_>,
        main: ProofGoal,
        kind: &Name,
        order: impl FnOnce(&mut Self, Vec<ProofGoal>) -> Result<Vec<ProofGoal>, NatDefinitionElabError>,
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        let refused = || error(TacticError::UnsupportedTactic(kind.clone()));
        let boundary = proof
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
        // Slot positions, the main goal's above every entry; goals in visible order.
        let top = proof.work.len();
        let mut slots = vec![top];
        let mut goals = vec![main];
        let mut closes = Vec::new();
        for index in (boundary..proof.work.len()).rev() {
            self.tick()?;
            match &proof.work[index] {
                Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id) => {
                    slots.push(index);
                    goals.push(goal.clone());
                }
                Work::Goal(_) => {}
                Work::Close(goal, value) => {
                    let value = self.instantiate(value)?;
                    closes.push((index, goal.id.clone(), value));
                }
                _ => return Err(refused()),
            }
        }
        let original: std::collections::HashMap<MVarId, usize> = goals
            .iter()
            .zip(&slots)
            .map(|(goal, &slot)| (goal.id.clone(), slot))
            .collect();
        let ordered = order(self, goals)?;
        if ordered.len() != slots.len() {
            return Err(error(TacticError::MalformedScript));
        }
        for (goal, &slot) in ordered.iter().zip(&slots) {
            let target = self.instantiate(&goal.target)?;
            let mentioned = self.txn.mvars.collect_mvars(&target);
            let before = original
                .get(&goal.id)
                .copied()
                .ok_or_else(|| error(TacticError::MalformedScript))?;
            for (index, closed, value) in &closes {
                self.tick()?;
                let reads = self.txn.mvars.collect_mvars(value).contains(&goal.id);
                if reads && slot < *index {
                    return Err(refused());
                }
                if mentioned.contains(closed) && ((before > *index) != (slot > *index)) {
                    return Err(refused());
                }
            }
        }
        let mut ordered = ordered.into_iter();
        let main = ordered
            .next()
            .ok_or_else(|| error(TacticError::MalformedScript))?;
        for (goal, &slot) in ordered.zip(&slots[1..]) {
            proof.work[slot] = Work::Goal(goal);
        }
        Ok(main)
    }

    /// A conversion-mode frame over `goals` (the main one first), whose sequence `body` runs
    /// with every other goal suspended, as `focus` runs it. When the sequence ends, `finish`
    /// receives the goals it leaves ([`Self::finish_conv`]).
    pub(super) fn start_conv_frame<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goals: Vec<Work<'a>>,
        body: Vec<&'a Syntax>,
        finish: super::conv::Finish<'a>,
    ) -> Result<(), NatDefinitionElabError> {
        let frame = Frame {
            mode: Mode::Focus,
            body: body.clone(),
            instructions: std::mem::replace(&mut proof.instructions, body),
            cursor: std::mem::replace(&mut proof.cursor, 0),
            waiting: std::mem::take(&mut proof.work),
            deferred: Vec::new(),
            after: None,
            conv: Some(Box::new(finish)),
            elimination: None,
            limit: None,
            retag: None,
            cases: None,
            attempt_pending: false,
            attempt_succeeded: false,
            any_succeeded: false,
            remaining_iters: 0,
        };
        let index = proof.controls.len();
        proof.controls.push(frame);
        proof.work.push(Work::EndControl(index));
        proof.work.extend(goals.into_iter().rev());
        Ok(())
    }

    /// A strict constructor alternative is an intervening barrier. A focus
    /// outside it cannot turn that alternative's unfinished proof into success.
    pub(super) fn suspend_goal_control(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: &ProofGoal,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut boundary = None;
        for work in proof.work.iter().rev() {
            self.tick()?;
            match work {
                Work::EndScript(..) | Work::EndAttempt(_) | Work::EndOptions(_) => {
                    return Ok(false);
                }
                Work::EndControl(index) => {
                    boundary = Some(*index);
                    break;
                }
                _ => {}
            }
        }
        let Some(index) = boundary else {
            return Ok(false);
        };
        let mut pending = std::mem::take(&mut proof.work);
        if !matches!(pending.first(), Some(Work::EndControl(found)) if *found == index) {
            return Err(error(TacticError::MalformedScript));
        }
        pending.remove(0);
        pending.push(Work::Goal(goal.clone()));
        self.finish_goal_control(proof, index, pending)?;
        Ok(true)
    }

    pub(super) fn finish_goal_control<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        index: usize,
        pending: Vec<Work<'a>>,
    ) -> Result<(), NatDefinitionElabError> {
        if index + 1 != proof.controls.len() || !proof.work.is_empty() {
            return Err(error(TacticError::MalformedScript));
        }
        self.skip_empty_goal_controls(proof)?;
        if proof.cursor != proof.instructions.len() {
            return Err(no_goals(proof.instructions.get(proof.cursor).copied()));
        }
        let mut frame = proof.controls.pop().expect("validated control depth");
        if let Some(tag) = frame.retag.clone() {
            let mut open = pending.iter().filter_map(|work| match work {
                Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id) => Some(goal.id.clone()),
                _ => None,
            });
            if let (Some(only), None) = (open.next(), open.next()) {
                match tag {
                    Some(tag) => {
                        self.goal_tags.insert(only, tag);
                    }
                    None => {
                        self.goal_tags.remove(&only);
                    }
                }
            }
        }
        if let Some(finish) = frame.conv.take() {
            proof.instructions = frame.instructions;
            proof.cursor = frame.cursor;
            proof.work = frame.waiting;
            return self.finish_conv(proof, *finish, pending);
        }
        if let Some(finish) = frame.elimination.take() {
            proof.instructions = frame.instructions;
            proof.cursor = frame.cursor;
            proof.work = frame.waiting;
            return self.finish_elimination_pre_tactic(proof, finish, pending);
        }
        if let Some(body) = frame.after.take()
            && !pending.is_empty()
        {
            let mut pending = pending;
            let Some(Work::Goal(goal)) = pending.pop() else {
                return Err(error(TacticError::MalformedScript));
            };
            // Keep the original scope as an outer barrier. The all-goals frame
            // sees exactly the newly produced frontier and its close actions.
            proof.instructions = Vec::new();
            proof.cursor = 0;
            proof.controls.push(frame);
            proof.work.push(Work::EndControl(index));
            proof.work.extend(pending);
            return self.start_goal_control_body(proof, goal, body, Mode::All, None);
        }
        if frame.mode == Mode::Solve && !pending.is_empty() {
            let mut count = 0;
            for work in &pending {
                self.tick()?;
                if let Work::Goal(goal) = work
                    && !self.txn.mvars.is_assigned(&goal.id)
                {
                    count += 1;
                }
            }
            return Err(error(TacticError::UnsolvedGoals { count }));
        }
        if frame.mode.is_repeat_prime() && frame.attempt_succeeded {
            // `repeat'Core`: push newly produced subgoals (and any deferred close actions)
            // back onto the DFS stack ahead of older siblings.
            frame.waiting.extend(pending);
        } else {
            for work in pending.into_iter().rev() {
                self.tick()?;
                frame.deferred.push(work);
            }
        }
        frame.attempt_succeeded = false;
        if let Some(case) = frame.cases.as_mut().and_then(|cases| cases.pop_front()) {
            proof.work = std::mem::take(&mut frame.waiting);
            let goal = self.take_case_goal(proof, case.tag)?;
            frame.waiting = std::mem::take(&mut proof.work);
            proof.instructions = frame.body.clone();
            proof.cursor = 0;
            proof.controls.push(frame);
            proof.work.push(Work::EndControl(index));
            proof.work.push(Work::Goal(goal));
            return self.prepare_case_goal(proof, case.names);
        }
        if matches!(
            frame.mode,
            Mode::All | Mode::Any | Mode::RepeatPrime | Mode::Repeat1Prime
        ) {
            loop {
                self.tick()?;
                match frame.waiting.last() {
                    Some(Work::Close(..)) => {
                        frame
                            .deferred
                            .push(frame.waiting.pop().expect("last exists"));
                    }
                    Some(Work::Goal(_)) => {
                        if frame.limit == Some(0) {
                            break;
                        }
                        let Some(Work::Goal(goal)) = frame.waiting.pop() else {
                            unreachable!()
                        };
                        if let Some(limit) = &mut frame.limit {
                            *limit -= 1;
                        }
                        if self.txn.mvars.is_assigned(&goal.id) {
                            continue;
                        }
                        if frame.mode.is_repeat_prime() {
                            if frame.remaining_iters == 0 {
                                frame.deferred.push(Work::Goal(goal));
                                while matches!(
                                    frame.waiting.last(),
                                    Some(Work::Goal(_) | Work::Close(..))
                                ) {
                                    self.tick()?;
                                    let item = frame.waiting.pop().expect("last exists");
                                    if !matches!(
                                        &item,
                                        Work::Goal(other) if self.txn.mvars.is_assigned(&other.id)
                                    ) {
                                        frame.deferred.push(item);
                                    }
                                }
                                break;
                            }
                            frame.remaining_iters -= 1;
                        }
                        if frame.retag.is_some() {
                            frame.retag = Some(self.goal_tags.get(&goal.id).cloned());
                        }
                        proof.instructions = frame.body.clone();
                        proof.cursor = 0;
                        frame.attempt_pending = frame.mode.is_attempt();
                        proof.controls.push(frame);
                        proof.work.push(Work::EndControl(index));
                        proof.work.push(Work::Goal(goal));
                        return Ok(());
                    }
                    // Do not cross a scoped branch or an enclosing controller.
                    _ => break,
                }
            }
        }
        if frame.mode == Mode::Any && !frame.any_succeeded {
            return Err(error(TacticError::AnyGoalsFailed));
        }
        if frame.mode == Mode::Repeat1Prime && !frame.any_succeeded {
            return Err(error(TacticError::Repeat1PrimeFailed));
        }
        proof.instructions = frame.instructions;
        proof.cursor = frame.cursor;
        proof.work = frame.waiting;
        proof.work.extend(frame.deferred.into_iter().rev());
        Ok(())
    }

    /// Like mapping over an empty list, `all_goals` and `repeat'` on no goals succeed
    /// without executing their body (`any_goals` and `repeat1'` fail). The parser still
    /// validates every token of that body.
    pub(super) fn skip_empty_goal_controls(
        &mut self,
        proof: &mut ProofState<'_>,
    ) -> Result<(), NatDefinitionElabError> {
        while let Some(Syntax::Node { kind, args, .. }) = proof.instructions.get(proof.cursor) {
            self.tick()?;
            let conv_all = kind == &super::conv::conv_kind("allGoals");
            let conv_any = kind == &super::conv::conv_kind("anyGoals");
            let conv = conv_all || conv_any;
            let control_mode = mode(kind);
            if !matches!(
                control_mode,
                Some(Mode::All | Mode::Any | Mode::RepeatPrime | Mode::Repeat1Prime)
            ) && !conv
            {
                break;
            }
            let [keyword, sequence] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            let expected_keyword = if conv_any {
                "any_goals"
            } else if conv_all {
                "all_goals"
            } else {
                control_mode.expect("checked mode").keyword()
            };
            expect_atom(keyword, expected_keyword, "goal-mapping keyword")?;
            match control_mode {
                Some(Mode::RepeatPrime) => {
                    self.require_declared_tactic(&["Lean", "Parser", "Tactic", "repeat'"])?;
                }
                Some(Mode::Repeat1Prime) => {
                    self.require_declared_tactic(&["Lean", "Parser", "Tactic", "repeat1'"])?;
                }
                _ => {}
            }
            if conv {
                self.conv_instructions(sequence)?;
            } else {
                self.proof_instructions(sequence)?;
            }
            if conv_any || control_mode == Some(Mode::Any) {
                return Err(error(TacticError::AnyGoalsFailed));
            }
            if control_mode == Some(Mode::Repeat1Prime) {
                return Err(error(TacticError::Repeat1PrimeFailed));
            }
            proof.cursor += 1;
        }
        Ok(())
    }
}

/// Native syntax for the expansions of the macro tactics this engine runs as written: atoms,
/// root-anchored identifiers and tactic sequences, built once.
/// The error `fail` or `fail "message"` stops with.
pub(super) fn explicit_failure(
    args: &[Syntax],
) -> Result<NatDefinitionElabError, NatDefinitionElabError> {
    let [keyword, message] = args else {
        return Err(error(TacticError::MalformedScript));
    };
    expect_atom(keyword, "fail", "fail")?;
    Ok(error(match expect_null_args(message, "failure message")? {
        [] => TacticError::ExplicitFailure,
        [message] => TacticError::FailedWith(crate::source::deprecated::string_literal(message)?),
        _ => return Err(error(TacticError::MalformedScript)),
    }))
}

pub(super) mod expansions {
    use super::*;

    /// Parse a macro body from its Lean text, which may use only built-in syntax: `‹_›` is
    /// written `(by assumption)`, what it stands for. The result carries no source positions, so
    /// nothing in it can be read as a place in the user's file.
    fn tactics(text: &str) -> Syntax {
        fn unplaced(syntax: &Syntax) -> Syntax {
            let info = fln_syntax::source::SourceInfo::None;
            match syntax {
                Syntax::Missing => Syntax::Missing,
                Syntax::Node { kind, args, .. } => {
                    Syntax::node(kind.clone(), args.iter().map(unplaced).collect())
                }
                Syntax::Atom { val, .. } => Syntax::atom(info, val.as_str()),
                Syntax::Ident {
                    val, preresolved, ..
                } => Syntax::Ident {
                    info,
                    raw_val: fln_syntax::source::ByteSpan::default().into(),
                    val: val.clone(),
                    preresolved: preresolved.clone(),
                },
            }
        }
        fn body(syntax: &Syntax) -> Option<&Syntax> {
            let Syntax::Node { kind, args, .. } = syntax else {
                return None;
            };
            if kind == &parser_kind(&["Term", "byTactic"]) {
                return args.get(1);
            }
            args.iter().find_map(body)
        }
        let source = format!("theorem expansion : True := by\n{text}");
        let parsed = fln_parse::extensions::without_grammar(|| {
            fln_parse::parse_definition(source.as_bytes())
        })
        .expect("a built-in tactic expansion parses");
        unplaced(body(parsed.syntax()).expect("a built-in tactic expansion is a tactic block"))
    }

    /// `get_elem_tactic` (vendored src/Init/Tactics.lean).
    pub(in crate::source) fn get_elem_tactic() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            tactics(
                r#"  first
    | done
    | assumption
    | get_elem_tactic_extensible
    | fail "failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid"
"#,
            )
        })
    }

    /// Init's seven `macro_rules` for `get_elem_tactic_extensible`, the most recent first, as the
    /// pin tries them: `Init/Data/Range/Polymorphic/GetElemTactic.lean`,
    /// `Init/Data/Range/Polymorphic/Basic.lean`, `Init/Data/Range/Basic.lean`,
    /// `Init/GetElem.lean`, then the three in `Init/Tactics.lean` (`trivial`, `simp +arith`,
    /// `omega`). A lemma whose module is not imported fails its alternative, as the absence of
    /// that module's rule does.
    ///
    /// `omega` comes first here. The most recent rule is `omega` after rewriting range
    /// membership, `Vector.size` and slice sizes, so on a goal with none of those it is the proof
    /// the pin finds, and the pin's own last rule is `omega` alone, so nothing more is accepted.
    pub(in crate::source::tactics) fn get_elem_tactic_extensible() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            tactics(
                r#"  first
    | omega
    | try rw [_root_.Std.Rcc.mem_iff] at *
      try rw [_root_.Std.Rco.mem_iff] at *
      try rw [_root_.Std.Rci.mem_iff] at *
      try rw [_root_.Std.Roc.mem_iff] at *
      try rw [_root_.Std.Roo.mem_iff] at *
      try rw [_root_.Std.Roi.mem_iff] at *
      try rw [_root_.Std.Ric.mem_iff] at *
      try rw [_root_.Std.Rio.mem_iff] at *
      try rw [_root_.Std.Rii.mem_iff] at *
      try dsimp +zetaDelta only [_root_.Vector.size] at *
      try simp only [
        _root_.Array.size_mkSlice_rco, _root_.Array.size_mkSlice_rcc, _root_.Array.size_mkSlice_rci,
        _root_.Array.size_mkSlice_roo, _root_.Array.size_mkSlice_roc, _root_.Array.size_mkSlice_roi,
        _root_.Array.size_mkSlice_rio, _root_.Array.size_mkSlice_ric, _root_.Array.size_mkSlice_rii]
      omega
    | apply _root_.Std.Rco.Internal.get_elem_helper_upper_open (by assumption) (by trivial)
    | apply _root_.Std.Roo.Internal.get_elem_helper_upper_open (by assumption) (by trivial)
    | apply _root_.Std.Rio.Internal.get_elem_helper_upper_open (by assumption) (by trivial)
    | apply _root_.Membership.get_elem_helper; assumption; rfl
    | (with_reducible apply _root_.Fin.val_lt_of_le); get_elem_tactic_extensible; done
    | trivial
    | simp +arith; done
"#,
            )
        })
    }

    fn null(args: Vec<Syntax>) -> Syntax {
        Syntax::node(Name::from_components(["null"]), args)
    }

    fn atom(value: &str) -> Syntax {
        Syntax::atom(fln_syntax::source::SourceInfo::None, value)
    }

    fn ident(components: &[&str]) -> Syntax {
        Syntax::Ident {
            info: fln_syntax::source::SourceInfo::None,
            raw_val: fln_syntax::source::ByteSpan::default().into(),
            val: Name::from_components(std::iter::once("_root_").chain(components.iter().copied())),
            preresolved: Vec::new(),
        }
    }

    fn sequence(tactics: Vec<Syntax>) -> Syntax {
        let mut rows = Vec::new();
        for tactic in tactics {
            if !rows.is_empty() {
                rows.push(null(Vec::new()));
            }
            rows.push(tactic);
        }
        Syntax::node(
            parser_kind(&["Tactic", "tacticSeq"]),
            vec![Syntax::node(
                parser_kind(&["Tactic", "tacticSeq1Indented"]),
                vec![null(rows)],
            )],
        )
    }

    fn apply(components: &[&str]) -> Syntax {
        Syntax::node(
            parser_kind(&["Tactic", "apply"]),
            vec![atom("apply"), ident(components)],
        )
    }

    fn assumption() -> Syntax {
        Syntax::node(
            parser_kind(&["Tactic", "assumption"]),
            vec![atom("assumption")],
        )
    }

    /// `simp_wf`'s `try simp …` (vendored src/Init/WFTactics.lean:21-22) where its
    /// configuration and its unfold set cannot act: `try simp`.
    pub(in crate::source::tactics) fn try_simp() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            let simp = Syntax::node(
                parser_kind(&["Tactic", "simp"]),
                vec![
                    atom("simp"),
                    null(Vec::new()),
                    null(Vec::new()),
                    null(Vec::new()),
                    null(Vec::new()),
                    null(Vec::new()),
                ],
            );
            sequence(vec![Syntax::node(
                parser_kind(&["Tactic", "tacticTry_"]),
                vec![atom("try"), sequence(vec![simp])],
            )])
        })
    }

    /// `bv_omega` (`Init/Tactics.lean:1579`):
    /// `(try simp only [bitvec_to_nat] at *) <;> omega`.
    pub(in crate::source::tactics) fn bv_omega() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            let bitvec_to_nat = Syntax::Ident {
                info: fln_syntax::source::SourceInfo::None,
                raw_val: fln_syntax::source::ByteSpan::default().into(),
                val: Name::from_components(["bitvec_to_nat"]),
                preresolved: Vec::new(),
            };
            let lemma = Syntax::node(
                parser_kind(&["Tactic", "simpLemma"]),
                vec![null(Vec::new()), null(Vec::new()), bitvec_to_nat],
            );
            let location = null(vec![Syntax::node(
                parser_kind(&["Tactic", "location"]),
                vec![
                    atom("at"),
                    Syntax::node(
                        parser_kind(&["Tactic", "locationWildcard"]),
                        vec![atom("*")],
                    ),
                ],
            )]);
            let simp = Syntax::node(
                parser_kind(&["Tactic", "simp"]),
                vec![
                    atom("simp"),
                    null(Vec::new()),
                    null(Vec::new()),
                    null(vec![atom("only")]),
                    null(vec![atom("["), null(vec![lemma]), atom("]")]),
                    location,
                ],
            );
            let try_simp = Syntax::node(
                parser_kind(&["Tactic", "tacticTry_"]),
                vec![atom("try"), sequence(vec![simp])],
            );
            let omega = Syntax::node(
                parser_kind(&["Tactic", "omega"]),
                vec![atom("omega"), null(Vec::new())],
            );
            sequence(vec![Syntax::node(
                parser_kind(&["Tactic", "tactic_<;>_"]),
                vec![try_simp, atom("<;>"), omega],
            )])
        })
    }

    /// The `macro_rules` of `decreasing_trivial` (vendored src/Init/WFTactics.lean:42-44,
    /// Data/List/BasicAux.lean:238-246 and Data/Array/Mem.lean:33-59), the most recent tried
    /// first, as the pin does. Those for iterators and string positions are not here.
    pub(in crate::source) fn decreasing_trivial() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            tactics(
                r#"  first
    | with_reducible apply Array.sizeOf_lt_of_mem; assumption; done
    | (with_reducible
         apply Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem ?h)
         case' h => assumption); simp +arith
    | (with_reducible apply Nat.lt_of_lt_of_le (Array.sizeOf_get ..)); simp +arith
    | (with_reducible apply Nat.lt_of_lt_of_le (Array.sizeOf_getElem ..)); simp +arith
    | with_reducible apply List.sizeOf_lt_of_mem; assumption; done
    | (with_reducible
         apply Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem ?h)
         case' h => assumption); simp +arith
    | assumption
    | omega
    | (simp +arith -failIfUnchanged) <;> done
"#,
            )
        })
    }

    /// `decreasing_trivial_pre_omega`'s three `macro_rules` (vendored
    /// src/Init/WFTactics.lean:48-50), the most recent tried first, as `first` tries them.
    pub(in crate::source::tactics) fn decreasing_trivial_pre_omega() -> &'static Syntax {
        static EXPANSION: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
        EXPANSION.get_or_init(|| {
            let alternatives = [
                ["Nat", "pred_lt"].as_slice(),
                &["Nat", "pred_lt_of_lt"],
                &["Nat", "sub_succ_lt_self"],
            ]
            .into_iter()
            .map(|lemma| {
                Syntax::node(
                    Name::from_components(["group"]),
                    vec![atom("|"), sequence(vec![apply(lemma), assumption()])],
                )
            })
            .collect();
            sequence(vec![Syntax::node(
                parser_kind(&["Tactic", "first"]),
                vec![atom("first"), null(alternatives)],
            )])
        })
    }
}
