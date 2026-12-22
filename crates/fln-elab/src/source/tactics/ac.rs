//! Generic associative normalization for `ac_rfl`.
//!
//! The laws come from the ordinary instance registry, never from the spelling of
//! an operator. `reflection` builds the pin's `Lean.Data.AC.Context.eq_of_norm`
//! certificate; the normalizer is only a candidate producer. Congruence and the
//! final `Eq.refl` remain ordinary terms checked with the complete declaration.
//! The fast application pass shares this proof backend with the scoped AC
//! traversal, which handles binders and permitted dependent-application slots.
//! Genuinely unsupported transports retain a typed capability stop.

mod reflection;

use super::*;
use std::collections::HashMap;

const MAX_AC_NODES: usize = 4096;

#[derive(Clone)]
struct Laws {
    operator: Expr,
    alpha: Expr,
    level: Level,
    associative: Expr,
    commutative: Option<Expr>,
    idempotent: Option<Expr>,
    /// Pre-synthesized `Std.LawfulIdentity α op ?e` when `lctx` has no local
    /// instance declarations: `Some(Some((e, inst)))` if the operator has a
    /// unique identity element, `Some(None)` if none exists, `None` to fall
    /// back to per-atom instance search.
    identity: Option<Option<(Expr, Expr)>>,
}

#[derive(Clone)]
struct Normalized {
    value: Expr,
    proof: Option<Expr>,
    incomplete: bool,
}

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn apply(head: Expr, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(head, Expr::app)
}

fn unsupported() -> NatDefinitionElabError {
    error(TacticError::UnsupportedTactic(parser_kind(&[
        "Tactic", "acRfl",
    ])))
}

fn binary(term: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    let ExprNode::App { f, a: right } = term.node() else {
        return None;
    };
    let ExprNode::App {
        f: operator,
        a: left,
    } = f.node()
    else {
        return None;
    };
    Some((operator, left, right))
}

impl Context {
    pub(super) fn ac_reflexivity(&mut self, goal: ProofGoal) -> Result<(), NatDefinitionElabError> {
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "acRfl"])?;
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let target = self.instantiate(&goal.target)?;
        if target.has_expr_mvar() || target.has_loose_bvars() {
            return Err(unsupported());
        }
        let exposed = self.whnf(&target)?;
        if equality_target(&exposed).is_none() {
            // AC normalization can expose an Eq target, for example by removing
            // an identity in a propositional operation. Closure is still Eq-only.
            return self.ac_rfl_proof_goal(goal);
        }
        let mut normalized = self.ac_normalize(&target)?;
        if normalized.incomplete {
            let previous = normalized.value.clone();
            match self.ac_normalize_expression(&previous) {
                Ok((next, step)) => {
                    if let Some(step) = step {
                        normalized.proof = Some(self.ac_join(
                            &target,
                            &previous,
                            &next,
                            normalized.proof,
                            step,
                        )?);
                    }
                    normalized.value = next;
                    // The scoped pass deliberately leaves neutralConfig's
                    // opaque lets and fixed dependent arguments unchanged.
                    // Once it completes, failure to close is an ordinary
                    // mismatch rather than the fast pass's binder boundary.
                    normalized.incomplete = false;
                }
                Err(problem) if backtrack::recoverable(&problem) => {
                    return Err(unsupported());
                }
                Err(problem) => return Err(problem),
            }
        }
        let (witness, child) = self.proof_goal(normalized.value.clone())?;
        if let Err(problem) = self.eq_refl_proof_goal(child, false) {
            return if normalized.incomplete && backtrack::recoverable(&problem) {
                Err(unsupported())
            } else {
                Err(problem)
            };
        }
        let value = match normalized.proof {
            None => witness,
            Some(proof) => apply(
                Expr::const_(name("Eq.mpr"), vec![Level::zero()]),
                [target, normalized.value, proof, witness],
            ),
        };
        self.close_proof_goal(goal, value)
    }

    /// Shared proof-producing operator normalization for scoped AC traversal and
    /// the location tactics. The reflected certificate remains the single law
    /// engine; callers only choose and transport the exact occurrence.
    pub(in crate::source::tactics) fn ac_operator_evidence(
        &mut self,
        term: &Expr,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let Some((operator, left, _)) = binary(term) else {
            return Ok(None);
        };
        let Some(laws) = self.ac_laws(operator, left)? else {
            return Ok(None);
        };
        let (next, proof) = self.ac_normalize_operator(term, &laws)?;
        let Some(value) = proof else {
            return Ok(None);
        };
        Ok(Some(Typed {
            value,
            type_: self.ac_equation(term, &next)?,
        }))
    }

    fn ac_instance(&mut self, target: Expr) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut trial = self.clone();
        let locals = trial.txn.lctx.clone();
        let result = (|| {
            let hole = trial.instance_hole(target)?;
            let ExprNode::MVar { id } = hole.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let registry = trial
                .registry_cache
                .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
                .map_err(|problem| failure(SourceInferenceError::InstanceRegistry(problem)))?;
            match trial.search_instance(id.clone(), &registry)? {
                super::super::instances::SearchResult::Solved => {
                    let value = trial.instantiate(&hole)?;
                    if value.has_expr_mvar() {
                        return Err(unsupported());
                    }
                    Ok(Some(value))
                }
                super::super::instances::SearchResult::Failed => Ok(None),
                super::super::instances::SearchResult::Stuck => Err(unsupported()),
            }
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.synth_instance_cache = trial.synth_instance_cache.clone();
        if matches!(&result, Ok(Some(_))) {
            trial.txn.lctx = locals;
            *self = trial;
        }
        result
    }

    fn ac_identity_for_operator(
        &mut self,
        alpha: &Expr,
        operator: &Expr,
        level: &Level,
    ) -> Result<Option<Option<(Expr, Expr)>>, NatDefinitionElabError> {
        let class_name = name("Std.LawfulIdentity");
        if !self.txn.env.contains(&class_name) {
            return Ok(Some(None));
        }
        let left_id = name("Std.LawfulLeftIdentity");
        let right_id = name("Std.LawfulRightIdentity");
        if self.txn.lctx.decls().iter().any(|local| {
            if local.binder_info == BinderInfo::InstImplicit {
                return true;
            }
            let mut cursor = &local.type_;
            while let ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } =
                cursor.node()
            {
                cursor = body;
            }
            let mut head = cursor;
            while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                head = f;
            }
            matches!(
                head.node(),
                ExprNode::Const { name, .. }
                    if *name == class_name || *name == left_id || *name == right_id
            )
        }) {
            return Ok(None);
        }
        let mut trial = self.clone();
        let locals = trial.txn.lctx.clone();
        let result = (|| {
            let elem_hole = trial.hole(alpha.clone())?;
            let target = apply(
                Expr::const_(class_name, vec![level.clone()]),
                [alpha.clone(), operator.clone(), elem_hole.clone()],
            );
            let hole = trial.instance_hole(target)?;
            let ExprNode::MVar { id } = hole.node() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let registry = trial
                .registry_cache
                .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
                .map_err(|problem| failure(SourceInferenceError::InstanceRegistry(problem)))?;
            match trial.search_instance(id.clone(), &registry)? {
                super::super::instances::SearchResult::Solved => {
                    let elem = trial.instantiate(&elem_hole)?;
                    let inst = trial.instantiate(&hole)?;
                    if elem.has_expr_mvar() || inst.has_expr_mvar() {
                        Ok(None)
                    } else {
                        Ok(Some(Some((elem, inst))))
                    }
                }
                super::super::instances::SearchResult::Failed => Ok(Some(None)),
                super::super::instances::SearchResult::Stuck => Ok(None),
            }
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        self.synth_instance_cache = trial.synth_instance_cache.clone();
        if matches!(&result, Ok(Some(Some(_)))) {
            trial.txn.lctx = locals;
            *self = trial;
        }
        result
    }

    fn ac_laws(
        &mut self,
        operator: &Expr,
        left: &Expr,
    ) -> Result<Option<Laws>, NatDefinitionElabError> {
        if !self.txn.env.contains(&name("Std.Associative")) {
            return Ok(None);
        }
        let alpha = self
            .known_type(left)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self
            .known_type(&alpha)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let level = self.sort_level(&Typed {
            value: alpha.clone(),
            type_: sort,
        })?;
        // Most application prefixes are not homogeneous binary operations.
        // Do not submit ill-typed class applications to instance search.
        let function_type = self
            .known_type(operator)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let operation_type = Expr::forall_e(
            Name::anonymous(),
            alpha.clone(),
            Expr::forall_e(
                Name::anonymous(),
                alpha.clone(),
                alpha.clone(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let mut budget = self.ambient_budget(UnificationTransparency::Default);
        budget.max_assignments = 0;
        if !self.proof_types_match_with_budget(&function_type, &operation_type, budget)? {
            return Ok(None);
        }
        let class = |class| {
            apply(
                Expr::const_(name(class), vec![level.clone()]),
                [alpha.clone(), operator.clone()],
            )
        };
        let Some(associative) = self.ac_instance(class("Std.Associative"))? else {
            return Ok(None);
        };
        let commutative = self.ac_instance(class("Std.Commutative"))?;
        let idempotent = self.ac_instance(class("Std.IdempotentOp"))?;
        let identity = self.ac_identity_for_operator(&alpha, operator, &level)?;
        Ok(Some(Laws {
            operator: operator.clone(),
            alpha,
            level,
            associative,
            commutative,
            idempotent,
            identity,
        }))
    }

    fn ac_equation(&mut self, left: &Expr, right: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let alpha = self
            .known_type(left)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self
            .known_type(&alpha)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let level = self.sort_level(&Typed {
            value: alpha.clone(),
            type_: sort,
        })?;
        Ok(equality::equation(
            level,
            alpha,
            left.clone(),
            right.clone(),
        ))
    }

    fn ac_join(
        &mut self,
        original: &Expr,
        previous: &Expr,
        next: &Expr,
        first: Option<Expr>,
        second: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let Some(first) = first else {
            return Ok(second);
        };
        let equation = self.ac_equation(original, next)?;
        let (level, alpha, ..) =
            equality_target(&equation).ok_or_else(|| failure(SourceInferenceError::Scope))?;
        Ok(apply(
            Expr::const_(name("Eq.trans"), vec![level]),
            [
                alpha,
                original.clone(),
                previous.clone(),
                next.clone(),
                first,
                second,
            ],
        ))
    }

    /// Congruence changes exactly one immediate child. A whole-expression
    /// rewrite would also change identical copies inside a sibling, invalidating
    /// the sibling's already-computed normalization or entering a dependent
    /// argument that the traversal intentionally left opaque.
    fn ac_congruence(
        &mut self,
        current: &Expr,
        slot: usize,
        child: &Expr,
        normalized: &Expr,
        proof: Expr,
    ) -> Result<(Expr, Expr), NatDefinitionElabError> {
        let equation = self.ac_equation(child, normalized)?;
        let (u, alpha, ..) =
            equality_target(&equation).ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let marker = self.equality_local(alpha.clone())?;
        let rebuild = |replacement| match (current.node(), slot) {
            (ExprNode::App { a, .. }, 0) => Some(Expr::app(replacement, a.clone())),
            (ExprNode::App { f, .. }, 1) => Some(Expr::app(f.clone(), replacement)),
            (ExprNode::MData { data, .. }, 0) => Some(Expr::mdata(data.clone(), replacement)),
            _ => None,
        };
        let body = rebuild(Expr::fvar(marker.id.clone()))
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let next =
            rebuild(normalized.clone()).ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let target_type = self
            .known_type(current)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self
            .known_type(&target_type)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let v = self.sort_level(&Typed {
            value: target_type.clone(),
            type_: sort,
        })?;
        let motive = Expr::lam(
            marker.user_name,
            alpha.clone(),
            body.abstract_fvar(&marker.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        let evidence = apply(
            Expr::const_(name("congrArg"), vec![u, v]),
            [
                alpha,
                target_type,
                child.clone(),
                normalized.clone(),
                motive,
                proof,
            ],
        );
        Ok((next, evidence))
    }

    fn ac_normalize(&mut self, root: &Expr) -> Result<Normalized, NatDefinitionElabError> {
        // A curried binary application visits its function prefix before its
        // right argument. Carry occurrence context through that prefix so both
        // operands can defer normalization to their maximal same-operator tree.
        // This is not an Expr cache: a shared term visited elsewhere is still
        // normalized independently. Restrict the optimization to atomic heads,
        // whose own normalization cannot change the operation during traversal.
        enum Position {
            Root,
            Operand(Expr),
            Partial(Expr),
        }
        enum Task {
            Visit {
                original: Expr,
                position: Position,
            },
            Build {
                original: Expr,
                children: Vec<Expr>,
                start: usize,
                incomplete: bool,
                deferred_operator: Option<Expr>,
                cache_as_root: bool,
            },
        }
        let mut pending = vec![Task::Visit {
            original: root.clone(),
            position: Position::Root,
        }];
        let mut values: Vec<Normalized> = Vec::new();
        let mut laws: HashMap<Expr, Option<Laws>> = HashMap::new();
        let mut root_cache: HashMap<Expr, Normalized> = HashMap::new();
        let mut visited = 0usize;
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Visit { original, position } => {
                    visited += 1;
                    if visited > MAX_AC_NODES {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    let is_root = matches!(position, Position::Root);
                    if is_root && let Some(cached) = root_cache.get(&original) {
                        values.push(cached.clone());
                        continue;
                    }
                    let operator = binary(&original).map(|(operator, _, _)| operator).cloned();
                    let deferred_operator = match (&position, &operator) {
                        (Position::Operand(parent), Some(op)) if parent == op => Some(op.clone()),
                        _ => None,
                    };
                    let mut incomplete = false;
                    let children = match original.node() {
                        ExprNode::App { f, a } => {
                            let function_type = self
                                .known_type(f)?
                                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                            let function_type = self.whnf(&function_type)?;
                            let ExprNode::ForallE { body, .. } = function_type.node() else {
                                return Err(unsupported());
                            };
                            if body.has_loose_bvar(0) {
                                incomplete = matches!(
                                    a.node(),
                                    ExprNode::App { .. }
                                        | ExprNode::Lam { .. }
                                        | ExprNode::ForallE { .. }
                                        | ExprNode::LetE { .. }
                                        | ExprNode::MData { .. }
                                        | ExprNode::Proj { .. }
                                );
                                vec![f.clone()]
                            } else {
                                vec![f.clone(), a.clone()]
                            }
                        }
                        ExprNode::MData { expr, .. } => {
                            vec![expr.clone()]
                        }
                        ExprNode::Lam { .. }
                        | ExprNode::ForallE { .. }
                        | ExprNode::LetE { .. }
                        | ExprNode::Proj { .. } => {
                            incomplete = true;
                            Vec::new()
                        }
                        _ => Vec::new(),
                    };
                    pending.push(Task::Build {
                        original,
                        children: children.clone(),
                        start: values.len(),
                        incomplete,
                        deferred_operator,
                        cache_as_root: is_root,
                    });
                    for (slot, child) in children.into_iter().enumerate().rev() {
                        let position = match (&position, &operator, slot) {
                            (Position::Partial(parent), _, 1) => Position::Operand(parent.clone()),
                            (Position::Partial(_), _, _) => Position::Root,
                            (_, Some(operator), 0) => Position::Partial(operator.clone()),
                            (_, Some(operator), 1) => Position::Operand(operator.clone()),
                            _ => Position::Root,
                        };
                        pending.push(Task::Visit {
                            original: child,
                            position,
                        });
                    }
                }
                Task::Build {
                    original,
                    children,
                    start,
                    mut incomplete,
                    deferred_operator,
                    cache_as_root,
                } => {
                    let descendants = values.split_off(start);
                    let mut current = original.clone();
                    let mut proof = None;
                    for (slot, (child, normalized)) in
                        children.into_iter().zip(descendants).enumerate()
                    {
                        incomplete |= normalized.incomplete;
                        let Some(value) = normalized.proof else {
                            continue;
                        };
                        let (next, step) =
                            self.ac_congruence(&current, slot, &child, &normalized.value, value)?;
                        proof = Some(self.ac_join(&original, &current, &next, proof, step)?);
                        current = next;
                    }
                    let deferred = deferred_operator.as_ref().is_some_and(|orig_op| {
                        binary(&current).is_some_and(|(cur_op, _, _)| cur_op == orig_op)
                    });
                    if !deferred && let Some((operator, left, _)) = binary(&current) {
                        let operator = operator.clone();
                        if !laws.contains_key(&operator) {
                            let found = self.ac_laws(&operator, left)?;
                            laws.insert(operator.clone(), found);
                        }
                        if let Some(Some(laws)) = laws.get(&operator) {
                            let (next, step) = self.ac_normalize_operator(&current, laws)?;
                            if let Some(step) = step {
                                proof =
                                    Some(self.ac_join(&original, &current, &next, proof, step)?);
                                current = next;
                            }
                        }
                    }
                    let result = Normalized {
                        value: current,
                        proof,
                        incomplete,
                    };
                    if cache_as_root {
                        root_cache.insert(original, result.clone());
                    }
                    values.push(result);
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }
}
