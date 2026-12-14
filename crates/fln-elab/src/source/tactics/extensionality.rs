//! Function extensionality is derived from the already admitted quotient
//! primitives and Quot.sound, not introduced as a new axiom. The pointwise
//! goal remains open until the existing proof driver has real evidence.
use super::*;
#[cfg(test)]
mod tests;

struct FunctionEquation {
    function_type: Expr,
    universe: Level,
    left: Expr,
    right: Expr,
}

pub(super) fn is_empty(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &Name::from_components(["tacticFunext___"])
        && matches!(args.as_slice(), [Syntax::Atom { val, .. }, Syntax::Node { kind, args, .. }]
            if val == "funext" && kind == &Name::from_components(["null"]) && args.is_empty()))
}

pub(super) fn restore(context: &mut Context, before: &Context) {
    let spent = context.txn.budget.heartbeats_consumed;
    *context = before.clone();
    context.txn.budget.heartbeats_consumed = spent;
}
fn apps(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}
fn constant(name: &[&str], levels: Vec<Level>) -> Expr {
    Expr::const_(Name::from_components(name.iter().copied()), levels)
}

impl Context {
    pub(super) fn funext_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        self.require_declared_tactic(&["tacticFunext___"])?;
        let [keyword, names] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "funext", "function extensionality")?;
        let names = expect_null_args(names, "function extensionality introductions")?;
        let before = Box::new(self.clone());
        match self.funext_frontier(goal, names) {
            Ok(work) => {
                proof.work.extend(work);
                Ok(())
            }
            Err(problem) => {
                restore(self, &before);
                Err(problem)
            }
        }
    }

    fn funext_frontier(
        &mut self,
        mut goal: ProofGoal,
        names: &[Syntax],
    ) -> Result<Vec<Work<'static>>, NatDefinitionElabError> {
        if !names.is_empty() {
            let mut pending = vec![(Work::Goal(goal), 0)];
            let mut output = Vec::new();
            while let Some((work, index)) = pending.pop() {
                self.tick()?;
                match work {
                    Work::Goal(parent) if index < names.len() => {
                        let (value, child) = self.funext_step(&parent)?;
                        pending.push((Work::Close(parent, value), index + 1));
                        for work in self.introduce_proof_pattern(child, Some(&names[index]))? {
                            pending.push((work, index + 1));
                        }
                    }
                    work @ (Work::Goal(_) | Work::Close(..)) => output.push(work),
                    _ => return Err(error(TacticError::MalformedScript)),
                }
            }
            output.reverse();
            return Ok(output);
        }
        let mut work = Vec::new();
        loop {
            self.tick()?;
            // Bare funext is repeat (apply funext; intro): only the failed
            // iteration rolls back. Resource stops are never normal failure.
            let before = Box::new(self.clone());
            match self.funext_step(&goal) {
                Ok((value, mut child)) => {
                    let name = self.fresh_name()?;
                    self.introduce_proof_binder(&mut child, name)?;
                    child.lctx = self.txn.lctx.clone();
                    work.push(Work::Close(goal, value));
                    goal = child;
                }
                Err(problem) if backtrack::recoverable(&problem) => {
                    restore(self, &before);
                    break;
                }
                Err(problem) => return Err(problem),
            }
        }
        self.txn.lctx = goal.lctx.clone();
        work.push(Work::Goal(goal));
        Ok(work)
    }

    pub(super) fn funext_step(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<(Expr, ProofGoal), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let target = self.whnf(&goal.target)?;
        let (universe, function_type, left, right) =
            equality_target(&target).ok_or_else(|| error(TacticError::ExpectedEquality))?;
        let function_type = self.whnf(&function_type)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } = function_type.node()
        else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        // Do not instantiate an unknown equality carrier into a function.
        // Repetition must decrease an existing telescope, not invent one.
        let mut argument = self.equality_local(binder_type.clone())?;
        argument.user_name = binder_name.clone();
        let x = Expr::fvar(argument.id.clone());
        eliminate::add_local(&mut self.txn.lctx, &argument);
        let codomain = self.substitute(body, &x)?;
        let sort = self
            .known_type(&codomain)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let result_level = self.sort_level(&Typed {
            value: codomain.clone(),
            type_: sort,
        })?;
        self.txn.lctx = goal.lctx.clone();
        // The pin's `apply funext` assigns `?f := fun …` and its `instantiateMVars` reduces
        // `?f x` at the head, so the new goal reads `y + x + 0`, not `(fun y x => …) x`: `rw`
        // abstracts occurrences of that literal term (`kabstract`).
        let pointwise_left = self.head_beta(Expr::app(left.clone(), x.clone()))?;
        let pointwise_right = self.head_beta(Expr::app(right.clone(), x))?;
        let pointwise = equality::equation(
            result_level.clone(),
            codomain.clone(),
            pointwise_left,
            pointwise_right,
        );
        let pointwise = self.close_equality_binder(&argument, pointwise, false)?;
        let (witness, child) = self.proof_goal(pointwise)?;
        let equation = FunctionEquation {
            function_type,
            universe,
            left,
            right,
        };
        let value =
            self.quotient_funext(&equation, &argument, &codomain, &result_level, witness)?;
        Ok((value, child))
    }

    /// Close a proved pointwise equality under a dependent telescope. Each
    /// inner equality is the witness at the next outer binder, so the
    /// resulting proof has no tactic goals or assumed extensionality axiom.
    pub(in crate::source) fn abstract_pointwise_equality(
        &mut self,
        locals: &[FVarId],
        mut codomain: Expr,
        mut left: Expr,
        mut right: Expr,
        mut witness: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut result_level = self.sort_level_of(&codomain)?;
        for id in locals.iter().rev() {
            let argument = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let function_type = self.close_equality_binder(&argument, codomain.clone(), false)?;
            let universe = self.sort_level_of(&function_type)?;
            left = self.close_equality_binder(&argument, left, true)?;
            right = self.close_equality_binder(&argument, right, true)?;
            witness = self.close_equality_binder(&argument, witness, true)?;
            let equation = FunctionEquation {
                function_type: function_type.clone(),
                universe: universe.clone(),
                left: left.clone(),
                right: right.clone(),
            };
            witness =
                self.quotient_funext(&equation, &argument, &codomain, &result_level, witness)?;
            codomain = function_type;
            result_level = universe;
        }
        Ok(witness)
    }

    fn quotient_funext(
        &mut self,
        equation: &FunctionEquation,
        argument: &LocalDecl,
        codomain: &Expr,
        result_level: &Level,
        witness: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let FunctionEquation {
            function_type,
            universe,
            left,
            right,
        } = equation;
        for name in ["Quot", "Quot.mk", "Quot.lift", "Quot.sound"] {
            self.tick()?;
            let name = Name::from_components(name.split('.'));
            if !self.txn.env.contains(&name) {
                return Err(failure(SourceInferenceError::UnknownConstant(name)));
            }
        }
        // eqv := fun f g => forall x, f x = g x
        let f = self.equality_local(function_type.clone())?;
        let g = self.equality_local(function_type.clone())?;
        let fv = Expr::fvar(f.id.clone());
        let gv = Expr::fvar(g.id.clone());
        let x = Expr::fvar(argument.id.clone());
        let pointwise = equality::equation(
            result_level.clone(),
            codomain.clone(),
            Expr::app(fv.clone(), x.clone()),
            Expr::app(gv.clone(), x.clone()),
        );
        let pointwise = self.close_equality_binder(argument, pointwise, false)?;
        let mut relation = self.close_equality_binder(&g, pointwise.clone(), true)?;
        relation = self.close_equality_binder(&f, relation, true)?;
        let quotient = apps(
            constant(&["Quot"], vec![universe.clone()]),
            [function_type.clone(), relation.clone()],
        );
        let q = self.equality_local(quotient.clone())?;
        // extfunApp q x := Quot.lift (fun f => f x) (fun f g h => h x) q
        // The lift's result is constant in f, but may depend on x.
        let evaluate = self.close_equality_binder(&f, Expr::app(fv, x.clone()), true)?;
        let h = self.equality_local(pointwise)?;
        let mut respects = Expr::app(Expr::fvar(h.id.clone()), x);
        for local in [&h, &g, &f] {
            respects = self.close_equality_binder(local, respects, true)?;
        }
        let mut selector = apps(
            constant(
                &["Quot", "lift"],
                vec![universe.clone(), result_level.clone()],
            ),
            [
                function_type.clone(),
                relation.clone(),
                codomain.clone(),
                evaluate,
                respects,
                Expr::fvar(q.id.clone()),
            ],
        );
        selector = self.close_equality_binder(argument, selector, true)?;
        selector = self.close_equality_binder(&q, selector, true)?;
        let mk = |value| {
            apps(
                constant(&["Quot", "mk"], vec![universe.clone()]),
                [function_type.clone(), relation.clone(), value],
            )
        };
        let equality = Typed {
            type_: equality::equation(
                universe.clone(),
                quotient,
                mk(left.clone()),
                mk(right.clone()),
            ),
            value: apps(
                constant(&["Quot", "sound"], vec![universe.clone()]),
                [
                    function_type.clone(),
                    relation,
                    left.clone(),
                    right.clone(),
                    witness,
                ],
            ),
        };
        // Quot.lift computation and function eta identify these endpoints
        // with f and g. Both checkers independently check the full transport.
        Ok(self
            .selector_congruence(&equality, function_type, universe, &selector)?
            .value)
    }

    /// Apply one registered `@[ext]` extensionality theorem (`applyExtTheoremAt`,
    /// vendored `Lean/Elab/Tactic/Ext.lean:220-243`) to `goal`, returning the LIFO
    /// work items (`Work::Close` followed by open `Work::Goal`s in reverse telescope
    /// order so pushing onto a LIFO stack processes subgoals in telescope order).
    pub(super) fn ext_theorem_step<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        fail_unknown_ext: bool,
    ) -> Result<Vec<Work<'a>>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.flush(false)?;
        let target = self.whnf(&goal.target)?;
        let Some((_, raw_carrier, _, _)) = equality_target(&target) else {
            return Err(error(TacticError::ExpectedEquality));
        };
        let raw_carrier = self.instantiate(&raw_carrier)?;
        let registered = crate::ext::read_with_scopes(&self.txn.env, &self.source_scope.ext_scopes)
            .map_err(|problem| match problem {
                crate::ext::ExtRegistryError::Limit => failure(SourceInferenceError::ResourceLimit),
                problem => failure(SourceInferenceError::Ext(problem)),
            })?;
        if !registered.is_empty() {
            return self.apply_registered_ext(proof, goal, &raw_carrier, registered);
        }
        // Minimal headerless source-seed fallback when no imported `extExtension`
        // journal exists yet (`Engine::with_source_seed()`).
        let carrier = self.whnf(&raw_carrier)?;
        let mut head = &carrier;
        while let ExprNode::MData { expr, .. } = head.node() {
            self.tick()?;
            head = expr;
        }
        if matches!(head.node(), ExprNode::ForallE { .. }) {
            let (value, child) = self.funext_step(&goal)?;
            return Ok(vec![Work::Close(goal, value), Work::Goal(child)]);
        }
        if matches!(head.node(), ExprNode::Sort { level } if level.is_always_zero()) {
            return self.apply_ext_constant(proof, goal, &Name::from_components(["propext"]));
        }
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
            self.tick()?;
            head = f;
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(error(TacticError::ApplyMismatch));
        };
        if let Some(theorem) = init_ext_theorem(name) {
            let theorem = Name::from_components(theorem.iter().copied());
            return self.apply_ext_constant(proof, goal, &theorem);
        }
        if fail_unknown_ext && self.txn.env.contains(&Name::str(name.clone(), "ext")) {
            return Err(error(TacticError::UnsupportedTactic(
                Name::from_components(["Lean", "Elab", "Tactic", "Ext", "ext"]),
            )));
        }
        Err(error(TacticError::ApplyMismatch))
    }

    fn apply_registered_ext<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        raw_carrier: &Expr,
        registered: Vec<crate::ext::ExtLemma>,
    ) -> Result<Vec<Work<'a>>, NatDefinitionElabError> {
        let reduced_carrier =
            self.whnf_with_transparency(raw_carrier, UnificationTransparency::Abbreviations, true)?;
        let mut carrier_head = &reduced_carrier;
        while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = carrier_head.node() {
            self.tick()?;
            carrier_head = f;
        }
        if matches!(carrier_head.node(), ExprNode::MVar { .. }) {
            // Never instantiate an unknown equality carrier via an extensionality
            // theorem (`Lean/Elab/Tactic/Ext.lean:228-236`).
            return Err(error(TacticError::ApplyMismatch));
        }
        let carrier_mvars = self.collect_unassigned_expr_mvars(raw_carrier)?;
        let query = self.symm_path(raw_carrier, false)?;
        let mut candidates = Vec::new();
        for entry in registered {
            self.tick()?;
            if self.symm_path_matches(&entry.keys, &query)? {
                candidates.push(entry);
            }
        }
        // Exact `Lean.Meta.Ext.getExtTheorems` order (`Lean/Meta/Tactic/Ext.lean:51-55`):
        // wildcard-first DiscrTree order -> stable ascending priority -> reverse
        // (highest priority first, ties broken by key specificity then recency).
        candidates.sort_by(|left, right| relations::index::match_order(&left.keys, &right.keys));
        candidates.sort_by_key(|entry| entry.priority);
        candidates.reverse();

        let funext_name = Name::from_components(["funext"]);
        for candidate in candidates {
            self.tick()?;
            let before = Box::new(self.clone());
            let work_len = proof.work.len();
            let attempt = if candidate.declaration == funext_name {
                self.funext_step(&goal)
                    .map(|(value, child)| vec![Work::Close(goal.clone(), value), Work::Goal(child)])
            } else {
                self.apply_ext_constant(proof, goal.clone(), &candidate.declaration)
            };
            match attempt {
                Ok(work) => {
                    if carrier_mvars
                        .iter()
                        .any(|id| self.txn.mvars.is_assigned(id))
                    {
                        restore(self, &before);
                        proof.work.truncate(work_len);
                        continue;
                    }
                    return Ok(work);
                }
                Err(problem) if backtrack::recoverable(&problem) => {
                    restore(self, &before);
                    proof.work.truncate(work_len);
                }
                Err(problem) => {
                    restore(self, &before);
                    proof.work.truncate(work_len);
                    return Err(problem);
                }
            }
        }
        Err(error(TacticError::ApplyMismatch))
    }

    fn collect_unassigned_expr_mvars(
        &mut self,
        root: &Expr,
    ) -> Result<Vec<MVarId>, NatDefinitionElabError> {
        if !root.has_expr_mvar() {
            return Ok(Vec::new());
        }
        let mut result = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![root];
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::MVar { id } => {
                    if !self.txn.mvars.is_assigned(id) && !result.contains(id) {
                        result.push(id.clone());
                    }
                }
                ExprNode::App { f, a } => pending.extend([f, a]),
                ExprNode::ForallE {
                    binder_type, body, ..
                }
                | ExprNode::Lam {
                    binder_type, body, ..
                } => pending.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        Ok(result)
    }

    fn apply_ext_constant<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        name: &Name,
    ) -> Result<Vec<Work<'a>>, NatDefinitionElabError> {
        if !self.txn.env.contains(name) {
            return Err(error(TacticError::ApplyMismatch));
        }
        let term = self.constant(name)?;
        let instance_start = self.instance_goals.len();
        let start = proof.work.len();
        self.apply_proof_term_ordered(
            proof,
            goal,
            term,
            instance_start,
            ApplyGoalOrder::Telescope,
        )?;
        let mut filtered = Vec::new();
        for work in proof.work.split_off(start) {
            match work {
                Work::Goal(mut subgoal) => {
                    if self.txn.mvars.is_assigned(&subgoal.id) {
                        continue;
                    }
                    subgoal.target = self.instantiate(&subgoal.target)?;
                    filtered.push(Work::Goal(subgoal));
                }
                other => filtered.push(other),
            }
        }
        Ok(filtered)
    }
}

/// Extensionality theorems registered by `Init/Ext.lean:82-90` (`attribute [ext]` and `@[ext]`).
fn init_ext_theorem(carrier: &Name) -> Option<&'static [&'static str]> {
    const TABLE: &[(&str, &[&str])] = &[
        ("Prod", &["Prod", "ext"]),
        ("PProd", &["PProd", "ext"]),
        ("MProd", &["MProd", "ext"]),
        ("Sigma", &["Sigma", "ext"]),
        ("PSigma", &["PSigma", "ext"]),
        ("PLift", &["PLift", "ext"]),
        ("ULift", &["ULift", "ext"]),
        ("PULift", &["PULift", "ext"]),
        ("Subtype", &["Subtype", "ext"]),
        ("Array", &["Array", "ext"]),
        ("Char", &["Char", "ext"]),
        ("PUnit", &["PUnit", "ext"]),
        ("Unit", &["Unit", "ext"]),
        ("Thunk", &["Thunk", "ext"]),
    ];
    TABLE
        .iter()
        .find(|(ty, _)| carrier == &Name::from_components([*ty]))
        .map(|(_, thm)| *thm)
}
