//! Introduction and obtained witnesses share the checked recursive-case planner.
use super::*;
use fln_syntax::source::SourceInfo;

fn null(args: Vec<Syntax>) -> Syntax {
    Syntax::node(Name::from_components(["null"]), args)
}
fn atom(text: &str) -> Syntax {
    Syntax::atom(SourceInfo::None, text)
}
fn annotation(syntax: &Syntax) -> Result<Option<&Syntax>, NatDefinitionElabError> {
    match expect_null_args(syntax, "recursive introduction annotation")? {
        [] => Ok(None),
        [colon, type_] => {
            expect_atom(colon, ":", "recursive introduction annotation")?;
            Ok(Some(type_))
        }
        _ => Err(malformed()),
    }
}

enum IntroStep<'a> {
    Introduce(ProofGoal, usize, Vec<TrackedLocal>),
    Emit(Work<'a>),
}

enum ExtStep<'a> {
    Apply(ProofGoal, usize, usize, bool),
    TryIntros(ProofGoal, usize, usize),
    Emit(Work<'a>),
}

fn parse_ext_depth(depth: &Syntax) -> Result<usize, NatDefinitionElabError> {
    match expect_null_args(depth, "ext depth")? {
        [] => Ok(100),
        [colon, num] => {
            expect_atom(colon, ":", "ext depth colon")?;
            let [Syntax::Atom { val, .. }] =
                expect_node(num, &Name::from_components(["num"]), 1, "ext depth number")?
            else {
                return Err(malformed());
            };
            val.parse::<usize>().map_err(|_| malformed())
        }
        _ => Err(malformed()),
    }
}

impl Context {
    fn parse_rintro_patterns<'a>(
        &mut self,
        patterns: &'a Syntax,
        inherited: Option<&'a Syntax>,
    ) -> Result<(Vec<Pattern<'a>>, Vec<usize>), NatDefinitionElabError> {
        let mut input = expect_null_args(patterns, "rintro patterns")?
            .iter()
            .rev()
            .map(|s| (s, inherited))
            .collect::<Vec<_>>();
        let mut arena = vec![Pattern::One(None)];
        let mut parsed = Vec::new();
        while let Some((syntax, inherited)) = input.pop() {
            self.tick()?;
            let Syntax::Node {
                kind: node, args, ..
            } = syntax
            else {
                return Err(malformed());
            };
            if node == &kind(&["rintroPat", "one"]) {
                let [pattern] = args.as_slice() else {
                    return Err(malformed());
                };
                let mut pattern = self.parse_rcases_pattern(pattern, &mut arena)?;
                if let Some(type_) = inherited {
                    let next = arena.len();
                    arena.push(Pattern::Typed(pattern, type_));
                    pattern = next;
                }
                parsed.push(pattern);
            } else if node == &kind(&["rintroPat", "binder"]) {
                let [open, patterns, type_, close] = args.as_slice() else {
                    return Err(malformed());
                };
                expect_atom(open, "(", "rintro group")?;
                expect_atom(close, ")", "rintro group")?;
                let inherited = annotation(type_)?.or(inherited);
                input.extend(
                    expect_null_args(patterns, "rintro group patterns")?
                        .iter()
                        .rev()
                        .map(|s| (s, inherited)),
                );
            } else {
                return Err(error(TacticError::UnsupportedTactic(node.clone())));
            }
        }
        Ok((arena, parsed))
    }

    pub(in crate::source::tactics) fn rintro_proof_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, patterns, type_] = args else {
            return Err(malformed());
        };
        expect_atom(keyword, "rintro", "recursive introduction")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "rintro"])?;
        let inherited = annotation(type_)?;
        let (arena, patterns) = self.parse_rintro_patterns(patterns, inherited)?;
        if patterns.is_empty() {
            return Err(malformed());
        }
        let mut pending = vec![IntroStep::Introduce(goal, 0, Vec::new())];
        let mut output = Vec::new();
        while let Some(step) = pending.pop() {
            self.tick()?;
            let (mut goal, index, clears) = match step {
                IntroStep::Emit(work) => {
                    output.push(work);
                    continue;
                }
                IntroStep::Introduce(goal, index, clears) => (goal, index, clears),
            };
            let Some(&pattern) = patterns.get(index) else {
                let start = proof.work.len();
                let goal = self.finish_rcases_clears(proof, goal, &clears)?;
                output.push(Work::Goal(goal));
                output.extend(proof.work.split_off(start).into_iter().rev());
                continue;
            };
            self.txn.lctx = goal.lctx.clone();
            let name = self.fresh_name()?;
            self.introduce_proof_binder(&mut goal, name.clone())?;
            goal.lctx = self.txn.lctx.clone();
            let id = goal
                .lctx
                .find_by_user_name(&name)
                .ok_or_else(malformed)?
                .id
                .clone();
            let start = proof.work.len();
            let mut deferred = self.run_rcases_patterns(
                proof,
                goal,
                arena.clone(),
                vec![Subject {
                    local: TrackedLocal {
                        value: Expr::fvar(id),
                    },
                    pattern,
                    rename: true,
                    expected: None,
                }],
                clears,
                false,
            )?;
            for work in proof.work.split_off(start) {
                pending.push(match work {
                    Work::Goal(child) => {
                        let clears = deferred.remove(&child.id).ok_or_else(malformed)?;
                        IntroStep::Introduce(child, index + 1, clears)
                    }
                    work @ Work::Close(..) => IntroStep::Emit(work),
                    _ => return Err(malformed()),
                });
            }
        }
        proof.work.extend(output.into_iter().rev());
        Ok(())
    }

    /// `ext pat* (: depth)?` and `ext1 pat*` (vendored `Lean/Elab/Tactic/Ext.lean:252-317`).
    /// Applies registered `Init.Ext` extensionality theorems recursively (or once for `ext1`),
    /// introducing binders after each step via `rintro` patterns (or anonymous `intros` once
    /// patterns are exhausted).
    pub(in crate::source::tactics) fn ext_proof_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        tactic_kind: &Name,
        args: &'a [Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let one_step = tactic_kind
            == &Name::from_components(["Lean", "Elab", "Tactic", "Ext", "tacticExt1___"]);
        let (patterns_syntax, max_depth) = if one_step {
            let [keyword, patterns] = args else {
                return Err(malformed());
            };
            expect_atom(keyword, "ext1", "single-step extensionality")?;
            self.require_declared_tactic(&["Lean", "Elab", "Tactic", "Ext", "tacticExt1___"])?;
            (patterns, 1usize)
        } else {
            let [keyword, patterns, depth] = args else {
                return Err(malformed());
            };
            expect_atom(keyword, "ext", "extensionality")?;
            self.require_declared_tactic(&["Lean", "Elab", "Tactic", "Ext", "ext"])?;
            (patterns, parse_ext_depth(depth)?)
        };
        let (arena, patterns) = self.parse_rintro_patterns(patterns_syntax, None)?;
        let before = Box::new(self.clone());
        let saved_work_len = proof.work.len();
        let outcome: Result<Vec<Work<'a>>, NatDefinitionElabError> = (|| {
            let mut pending = vec![ExtStep::Apply(goal, 0, max_depth, true)];
            let mut output = Vec::new();
            while let Some(step) = pending.pop() {
                self.tick()?;
                match step {
                    ExtStep::Emit(work) => output.push(work),
                    ExtStep::Apply(goal, pat_index, remaining_depth, fail_if_unchanged) => {
                        if remaining_depth == 0 {
                            output.push(Work::Goal(goal));
                            continue;
                        }
                        let step_before = Box::new(self.clone());
                        match self.ext_theorem_step(proof, goal.clone(), fail_if_unchanged) {
                            Ok(works) => {
                                for work in works {
                                    match work {
                                        Work::Goal(child) => pending.push(ExtStep::TryIntros(
                                            child,
                                            pat_index,
                                            remaining_depth - 1,
                                        )),
                                        work @ Work::Close(..) => {
                                            pending.push(ExtStep::Emit(work));
                                        }
                                        _ => return Err(malformed()),
                                    }
                                }
                            }
                            Err(problem)
                                if !fail_if_unchanged && backtrack::recoverable(&problem) =>
                            {
                                extensionality::restore(self, &step_before);
                                output.push(Work::Goal(goal));
                            }
                            Err(problem) => {
                                extensionality::restore(self, &step_before);
                                return Err(problem);
                            }
                        }
                    }
                    ExtStep::TryIntros(mut goal, pat_index, remaining_depth) => {
                        self.txn.lctx = goal.lctx.clone();
                        if pat_index >= patterns.len() {
                            // `g.intros`: introduce leading syntactic `∀`/`let` binders anonymously.
                            let mut target = self.instantiate(&goal.target)?;
                            let mut count = 0usize;
                            loop {
                                self.tick()?;
                                target = match target.node() {
                                    ExprNode::ForallE { body, .. }
                                    | ExprNode::LetE { body, .. } => {
                                        count += 1;
                                        body.clone()
                                    }
                                    ExprNode::MData { expr, .. } => expr.clone(),
                                    _ => break,
                                };
                            }
                            for _ in 0..count {
                                self.tick()?;
                                let name = self.fresh_name()?;
                                self.introduce_proof_binder(&mut goal, name)?;
                            }
                            goal.lctx = self.txn.lctx.clone();
                            pending.push(ExtStep::Apply(goal, pat_index, remaining_depth, false));
                            continue;
                        }
                        let head_target = self.whnf(&goal.target)?;
                        if !matches!(head_target.node(), ExprNode::ForallE { .. }) {
                            pending.push(ExtStep::Apply(goal, pat_index, remaining_depth, false));
                            continue;
                        }
                        let name = self.fresh_name()?;
                        self.introduce_proof_binder(&mut goal, name.clone())?;
                        goal.lctx = self.txn.lctx.clone();
                        let id = goal
                            .lctx
                            .find_by_user_name(&name)
                            .ok_or_else(malformed)?
                            .id
                            .clone();
                        let start = proof.work.len();
                        let mut deferred = self.run_rcases_patterns(
                            proof,
                            goal,
                            arena.clone(),
                            vec![Subject {
                                local: TrackedLocal {
                                    value: Expr::fvar(id),
                                },
                                pattern: patterns[pat_index],
                                rename: true,
                                expected: None,
                            }],
                            Vec::new(),
                            false,
                        )?;
                        for work in proof.work.split_off(start) {
                            match work {
                                Work::Goal(child) => {
                                    let clears =
                                        deferred.remove(&child.id).ok_or_else(malformed)?;
                                    let clear_start = proof.work.len();
                                    let child = self.finish_rcases_clears(proof, child, &clears)?;
                                    for close in proof.work.split_off(clear_start) {
                                        pending.push(ExtStep::Emit(close));
                                    }
                                    pending.push(ExtStep::TryIntros(
                                        child,
                                        pat_index + 1,
                                        remaining_depth,
                                    ));
                                }
                                work @ Work::Close(..) => pending.push(ExtStep::Emit(work)),
                                _ => return Err(malformed()),
                            }
                        }
                    }
                }
            }
            Ok(output)
        })();
        match outcome {
            Ok(output) => {
                proof.work.extend(output.into_iter().rev());
                Ok(())
            }
            Err(problem) => {
                proof.work.truncate(saved_work_len);
                extensionality::restore(self, &before);
                Err(problem)
            }
        }
    }

    pub(in crate::source::tactics) fn obtain_proof_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        mut goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, pattern, type_, values] = args else {
            return Err(malformed());
        };
        expect_atom(keyword, "obtain", "obtained witness")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "obtain"])?;
        let pattern = match expect_null_args(pattern, "obtain pattern")? {
            [] => None,
            [pattern] => Some(pattern),
            _ => return Err(malformed()),
        };
        let type_syntax = annotation(type_)?;
        match expect_null_args(values, "obtain values")? {
            [assignment, values] => {
                expect_atom(assignment, ":=", "obtain assignment")?;
                let targets = separated(values, ",")?;
                if targets.is_empty() {
                    return Err(malformed());
                }
                let pattern = pattern.cloned().unwrap_or_else(|| {
                    Syntax::node(kind(&["rcasesPat", "ignore"]), vec![atom("_")])
                });
                let pattern = Syntax::node(
                    kind(&["rcasesPatLo"]),
                    vec![
                        if pattern.kind() == Some(&kind(&["rcasesPatMed"])) {
                            pattern
                        } else {
                            Syntax::node(kind(&["rcasesPatMed"]), vec![null(vec![pattern])])
                        },
                        type_.clone(),
                    ],
                );
                let mut arguments = Vec::new();
                for target in targets {
                    self.tick()?;
                    if !arguments.is_empty() {
                        arguments.push(atom(","));
                    }
                    arguments.push(Syntax::node(
                        kind(&["elimTarget"]),
                        vec![null(vec![]), target.clone()],
                    ));
                }
                let args = vec![
                    atom("rcases"),
                    null(arguments),
                    null(vec![atom("with"), pattern]),
                ];
                self.rcases_proof_goal(proof, goal, &args)
            }
            [] => {
                let type_syntax = type_syntax.ok_or_else(malformed)?;
                let mut arena = vec![Pattern::One(None)];
                let pattern = match pattern {
                    Some(pattern) => self.parse_rcases_pattern(pattern, &mut arena)?,
                    None => {
                        arena.push(Pattern::One(Some(Name::from_components(["this"]))));
                        1
                    }
                };
                self.txn.lctx = goal.lctx.clone();
                let type_ = self.type_term(type_syntax)?;
                let (value, witness) = self.proof_goal(type_.clone())?;
                let name = self.fresh_name()?;
                let id = FVarId(self.fresh_name()?);
                // The witness is opaque while its continuation is elaborated.
                // Its ordinary let retains the separately checked proof, and the
                // witness goal's old context cannot see this new assumption.
                let local = LocalDecl {
                    id: id.clone(),
                    user_name: name.clone(),
                    type_: type_.clone(),
                    value: Some(value),
                    binder_info: BinderInfo::Default,
                    index: self.txn.lctx.len(),
                };
                self.txn
                    .lctx
                    .add_param(id.clone(), name, type_, BinderInfo::Default);
                goal.introduced.push(local);
                goal.lctx = self.txn.lctx.clone();
                // The pin's assert/intro1 leaves the whole witness inaccessible.
                // Named tuple/alternative fields become visible only after cases.
                self.run_rcases_patterns(
                    proof,
                    goal,
                    arena,
                    vec![Subject {
                        local: TrackedLocal {
                            value: Expr::fvar(id),
                        },
                        pattern,
                        rename: false,
                        expected: None,
                    }],
                    Vec::new(),
                    true,
                )?;
                // LIFO: prove the witness before any branch can use it.
                proof.work.push(Work::Goal(witness));
                Ok(())
            }
            _ => Err(malformed()),
        }
    }
}
