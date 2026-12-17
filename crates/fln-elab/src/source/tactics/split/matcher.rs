//! Splitting declared `f.match_<n>` matcher applications (`Lean/Meta/Tactic/Split.lean`).
//!
//! A matcher declared by `source::matcher` carries its exact shape in
//! `FrankenLean.matcherInfo.v1` and its checked `casesOn` case tree in its own value.
//! Splitting a goal or hypothesis on such an application:
//! 1. generalizes any computed or repeated discriminant inside matching occurrences (retaining
//!    checked `heq` equations) and reverts locals depending on the discriminants;
//! 2. opens each alternative's patterns from the matcher's type and builds overlap hypotheses
//!    via `Match.simpH?` (`equation_theorems::matched::simp_hypothesis`);
//! 3. reduces each branch's target definitionally (`reduceMatcher?`) and, when an overlapping
//!    alternative carries exclusion hypotheses, propositionally via
//!    `equation_theorems::matched::prove_match_equation` + `Eq.rec`;
//! 4. synthesizes a kernel-checked proof closing the original goal by walking the matcher's
//!    own `casesOn` tree and discharging every leaf's overlap hypotheses with checked
//!    constructor-disjointness / injection proofs (`tactics::constructors`).
use super::*;
use crate::source::matcher::journal::{self, Row};
use fln_env::constants::DefinitionVal;

const MAX_REFUTE_DEPTH: usize = 32;

pub(super) enum DeclaredMatcherPlanResult {
    Plan(Box<DeclaredMatcherPlan>),
    /// The pin's `split` itself fails to split this site (e.g. `let`-bound discriminant or
    /// `let`-bound hypothesis), so `split` should report `Could not split ...` rather than a
    /// capability refusal.
    CannotSplit,
    /// Outside the declared-matcher fragment modeled here; report `SplitMatchUnsupported`.
    Unsupported,
}

pub(super) struct DeclaredMatcherPlan {
    matcher: DefinitionVal,
    row: Row,
    levels: Vec<Level>,
    params: Vec<Expr>,
    /// `matcher params motive`, used to locate matching applications when generalizing a
    /// computed or repeated discriminant.
    prefix: Expr,
    discriminants: Vec<Typed>,
    motive_names: Vec<Name>,
    alt_binder_names: Vec<Vec<Name>>,
}

struct DiscrVar {
    local: LocalDecl,
    from_local: bool,
}

struct OpenedAlt {
    fields: Vec<LocalDecl>,
    patterns: Vec<Expr>,
    overlap_props: Vec<Expr>,
    has_unit_thunk: bool,
    discr_eq_types: Vec<Expr>,
}

struct OpenedAltParts {
    fields: Vec<LocalDecl>,
    patterns: Vec<Expr>,
    has_unit_thunk: bool,
    discr_eq_types: Vec<Expr>,
}

fn unsupported() -> NatDefinitionElabError {
    error(TacticError::SplitMatchUnsupported)
}

fn replace_fvar(expr: &Expr, id: &FVarId, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
    expr.abstract_fvar(id, 0)
        .map_err(|_| unsupported())?
        .subst_loose(0, std::slice::from_ref(value))
        .map_err(|_| unsupported())
}

fn beta_alt(
    alternative: &Expr,
    fields: &[Expr],
    field_count: usize,
) -> Result<Expr, NatDefinitionElabError> {
    let args: Vec<Expr> = if field_count == 0 {
        vec![constant("Unit.unit", Vec::new())]
    } else {
        fields.to_vec()
    };
    let mut result = alternative.clone();
    for arg in args {
        result = match result.node() {
            ExprNode::Lam { body, .. } => body
                .subst_loose(0, std::slice::from_ref(&arg))
                .map_err(|_| unsupported())?,
            _ => Expr::app(result, arg),
        };
    }
    Ok(result)
}

/// Extract the leading `count` lambda binder names from `expr`, falling back to `fallback`.
fn alt_lambda_names(expr: &Expr, fallback: &[Name], count: usize) -> Vec<Name> {
    let mut names = Vec::with_capacity(count);
    let mut cursor = expr;
    while names.len() < count {
        if let ExprNode::Lam {
            binder_name, body, ..
        } = cursor.node()
        {
            names.push(binder_name.clone());
            cursor = body;
        } else {
            break;
        }
    }
    for name in fallback.iter().skip(names.len()) {
        if names.len() >= count {
            break;
        }
        names.push(name.clone());
    }
    names
}

impl Context {
    pub(super) fn is_declared_matcher_candidate(
        &self,
        expr: &Expr,
    ) -> Result<Option<bool>, NatDefinitionElabError> {
        let (head, args) = spine(expr);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if !journal::matcher_shaped(name) {
            return Ok(None);
        }
        let Some(row) = journal::find(&self.txn.env, name)? else {
            return Ok(None);
        };
        if args.len() < row.arity() {
            return Ok(Some(false));
        }
        let closed_discrs = args[row.num_params + 1..row.prefix()]
            .iter()
            .all(|discr| !discr.has_loose_bvars());
        Ok(Some(closed_discrs))
    }

    pub(super) fn split_declared_matcher_plan(
        &mut self,
        goal: &ProofGoal,
        subject: &Subject,
        selected: &Expr,
    ) -> Result<DeclaredMatcherPlanResult, NatDefinitionElabError> {
        use DeclaredMatcherPlanResult::{CannotSplit, Plan, Unsupported};
        let (head, arguments) = spine(selected);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(Unsupported);
        };
        let Some(row) = journal::find(&self.txn.env, name)? else {
            return Ok(Unsupported);
        };
        let Some(ConstantInfo::Defn(matcher)) = self.txn.env.find(name).cloned() else {
            return Ok(Unsupported);
        };
        if matcher.safety != DefinitionSafety::Safe
            || levels.len() != matcher.base.level_params.len()
            || arguments.len() < row.arity()
            || row.num_discrs == 0
            || row.alt_fields.is_empty()
        {
            return Ok(Unsupported);
        }
        for required in [
            &["Eq"][..],
            &["Eq", "refl"],
            &["Eq", "rec"],
            &["False"],
            &["False", "elim"],
            &["Unit", "unit"],
        ] {
            if !self.txn.env.contains(&super::name(required)) {
                return Ok(Unsupported);
            }
        }
        let goal_level = self.split_sort_level(&goal.target)?;
        if row.u_elim_pos.is_none() && !goal_level.is_always_zero() {
            return Ok(Unsupported);
        }
        let params = arguments[..row.num_params].to_vec();
        let prefix = arguments[..row.num_params + 1]
            .iter()
            .cloned()
            .fold(head.clone(), Expr::app);
        let mut discriminants = Vec::with_capacity(row.num_discrs);
        let mut seen_fvars = HashSet::new();
        let mut has_computed = false;
        for r in 0..row.num_discrs {
            self.tick()?;
            let discr = self.instantiate(&arguments[row.num_params + 1 + r])?;
            if discr.has_loose_bvars() {
                return Ok(CannotSplit);
            }
            match discr.node() {
                ExprNode::FVar { id } => {
                    let Some(local) = goal.lctx.find(id) else {
                        return Ok(Unsupported);
                    };
                    if local.value.is_some() {
                        // A `let`-bound local cannot be generalized as a match discriminant
                        // (`Lean/Meta/Tactic/Split.lean:337-343`); the pin reports `Could not split`.
                        return Ok(CannotSplit);
                    }
                    if !seen_fvars.insert(id.clone()) {
                        has_computed = true;
                    }
                }
                _ => has_computed = true,
            }
            let Some(type_) = self.known_type(&discr)? else {
                return Ok(Unsupported);
            };
            discriminants.push(Typed {
                value: discr,
                type_,
            });
        }
        if let Subject::Hypothesis(local) = subject {
            if local.value.is_some() {
                return Ok(CannotSplit);
            }
            if has_computed {
                if self.elimination_reads(&goal.target)?.contains(&local.id) {
                    return Ok(Unsupported);
                }
                for other in goal.lctx.decls() {
                    if other.id == local.id {
                        continue;
                    }
                    if self.elimination_reads(&other.type_)?.contains(&local.id)
                        || other
                            .value
                            .as_ref()
                            .map(|value| self.elimination_reads(value))
                            .transpose()?
                            .is_some_and(|reads| reads.contains(&local.id))
                    {
                        return Ok(Unsupported);
                    }
                }
            }
        }
        // Extract motive discriminant binder names and fallback alternative binder names from
        // the matcher's type.
        let mut type_ =
            self.instantiate_params(&matcher.base.type_, &matcher.base.level_params, levels)?;
        for arg in &arguments[..row.num_params + 1] {
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(Unsupported);
            };
            type_ = self.substitute(body, arg)?;
        }
        let mut motive_names = Vec::with_capacity(row.num_discrs);
        for discr in discriminants.iter().take(row.num_discrs) {
            let ExprNode::ForallE {
                binder_name, body, ..
            } = type_.node()
            else {
                return Ok(Unsupported);
            };
            let binder_name = binder_name.clone();
            let body = body.clone();
            motive_names.push(if binder_name.is_anonymous() {
                super::name(&["x"])
            } else {
                binder_name
            });
            type_ = self.substitute(&body, &discr.value)?;
        }
        let mut alt_binder_names = Vec::with_capacity(row.alt_fields.len());
        let alt_offset = row.prefix();
        for (index, &field_count) in row.alt_fields.iter().enumerate() {
            let (mut alt_type, body) = match type_.node() {
                ExprNode::ForallE {
                    binder_type, body, ..
                } => (binder_type.clone(), body.clone()),
                _ => return Ok(Unsupported),
            };
            type_ = self.substitute(&body, &arguments[alt_offset + index])?;
            let mut fallback = Vec::with_capacity(field_count);
            for _ in 0..field_count {
                let ExprNode::ForallE {
                    binder_name,
                    body: inner,
                    ..
                } = alt_type.node()
                else {
                    return Ok(Unsupported);
                };
                fallback.push(if binder_name.is_anonymous() {
                    super::name(&["x"])
                } else {
                    binder_name.clone()
                });
                alt_type = inner.clone();
            }
            alt_binder_names.push(alt_lambda_names(
                &arguments[alt_offset + index],
                &fallback,
                field_count,
            ));
        }
        Ok(Plan(Box::new(DeclaredMatcherPlan {
            matcher,
            row,
            levels: levels.clone(),
            params,
            prefix,
            discriminants,
            motive_names,
            alt_binder_names,
        })))
    }

    pub(super) fn split_apply_declared_matcher(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        subject: &Subject,
        plan: DeclaredMatcherPlan,
    ) -> Result<(), NatDefinitionElabError> {
        let parent = self
            .goal_tags
            .get(&goal.id)
            .cloned()
            .unwrap_or_else(Name::anonymous);
        // Step A: revert the selected hypothesis and its dependent cone.
        let (mut goal, reverted_subject) = match subject {
            Subject::Target => (goal, Vec::new()),
            Subject::Hypothesis(local) => {
                self.reverted_proof_goal(proof, goal, HashSet::from([local.id.clone()]))?
            }
        };
        // Step B: turn every discriminant into a distinct local FVar in `goal.lctx`, generalizing
        // computed or repeated discriminants only in matching applications of `plan.prefix`.
        // When later discriminants' types in the matcher motive depend on earlier discriminants
        // (e.g. `match k, (by omega : k ≠ 0), hk with`), generalizing one discriminant at a time
        // produces an ill-typed intermediate application; generalize all discriminants
        // simultaneously from the motive telescope using `Eq`/`HEq` (`generalizeMatchDiscrs` in
        // `Lean/Meta/Tactic/Split.lean:150-205`).
        let mut motive_cursor = self.instantiate_params(
            &plan.matcher.base.type_,
            &plan.matcher.base.level_params,
            &plan.levels,
        )?;
        for param in &plan.params {
            let ExprNode::ForallE { body, .. } = motive_cursor.node() else {
                return Err(unsupported());
            };
            motive_cursor = self.substitute(body, param)?;
        }
        let ExprNode::ForallE {
            binder_type: motive_type,
            ..
        } = motive_cursor.node()
        else {
            return Err(unsupported());
        };
        let motive_type = motive_type.clone();
        let mut has_dependent_discrs = false;
        {
            let mut cursor = &motive_type;
            for r in 0..plan.row.num_discrs {
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = cursor.node()
                else {
                    return Err(unsupported());
                };
                if r > 0 && binder_type.has_loose_bvars() {
                    has_dependent_discrs = true;
                    break;
                }
                cursor = body;
            }
        }
        let all_distinct_fvars = {
            let mut seen = HashSet::new();
            plan.discriminants.iter().all(|discr| {
                matches!(discr.value.node(), ExprNode::FVar { id }
                    if seen.insert(id.clone()) && goal.lctx.find(id).is_some())
            })
        };
        let (goal, vars, generated_heq_ids) = if has_dependent_discrs && !all_distinct_fvars {
            self.split_generalize_dependent_discrs(proof, goal, &plan, &motive_type)?
        } else {
            let mut vars = Vec::with_capacity(plan.row.num_discrs);
            let mut used_fvars = HashSet::new();
            let mut generated_heq_ids = HashSet::new();
            for r in 0..plan.row.num_discrs {
                self.tick()?;
                let discr = &plan.discriminants[r];
                let reused_local = match discr.value.node() {
                    ExprNode::FVar { id } if used_fvars.insert(id.clone()) => {
                        goal.lctx.find(id).cloned()
                    }
                    _ => None,
                };
                if let Some(local) = reused_local {
                    vars.push(DiscrVar {
                        local,
                        from_local: true,
                    });
                } else {
                    let discr_name = self.fresh_inaccessible(&plan.motive_names[r])?;
                    let eq_name = self.fresh_inaccessible(&super::name(&["heq"]))?;
                    let pos = plan.row.num_params + 1 + r;
                    let (next_goal, id) = self.generalized_proof_goal_with_eq(
                        proof,
                        goal,
                        discr_name,
                        Some(eq_name),
                        discr.clone(),
                        |context, target, expression, marker, eq_marker| {
                            context.split_generalize_declared_matcher(
                                target, &plan, pos, expression, marker, eq_marker,
                            )
                        },
                    )?;
                    goal = next_goal;
                    goal.lctx = self.txn.lctx.clone();
                    let local = goal.lctx.find(&id).cloned().ok_or_else(unsupported)?;
                    if let Some(last) = goal.lctx.decls().last()
                        && last.id != id
                    {
                        generated_heq_ids.insert(last.id.clone());
                    }
                    used_fvars.insert(id);
                    vars.push(DiscrVar {
                        local,
                        from_local: false,
                    });
                }
            }
            (goal, vars, generated_heq_ids)
        };
        // Step C: revert every local depending on any discriminant FVar (including `heq` equations
        // from computed discriminants), keeping the discriminant FVars themselves in `goal.lctx`.
        self.txn.lctx = goal.lctx.clone();
        let var_ids: HashSet<FVarId> = vars.iter().map(|v| v.local.id.clone()).collect();
        let mut direct_deps = HashSet::new();
        for local in goal.lctx.decls() {
            self.tick()?;
            if var_ids.contains(&local.id) {
                continue;
            }
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if !reads.is_disjoint(&var_ids) {
                direct_deps.insert(local.id.clone());
            }
        }
        let (goal, reverted_deps) = if direct_deps.is_empty() {
            (goal, Vec::new())
        } else {
            self.reverted_proof_goal(proof, goal, direct_deps)?
        };
        // Step D: build the goal motive and splitter universe levels.
        self.txn.lctx = goal.lctx.clone();
        let goal_target = self.instantiate(&goal.target)?;
        let goal_level = self.split_sort_level(&goal_target)?;
        let mut splitter_levels = plan.levels.clone();
        if let Some(pos) = plan.row.u_elim_pos {
            splitter_levels[pos] = goal_level.clone();
        }
        let mut motive = goal_target.clone();
        for r in (0..plan.row.num_discrs).rev() {
            motive = Expr::lam(
                plan.motive_names[r].clone(),
                vars[r].local.type_.clone(),
                motive
                    .abstract_fvar(&vars[r].local.id, 0)
                    .map_err(|_| unsupported())?,
                BinderInfo::Default,
            );
        }
        // Step E: open every alternative's fields, patterns, and overlap hypotheses from the
        // matcher's type.
        let level_params = self.level_params.clone();
        let opened =
            self.open_declared_matcher_alternatives(&plan, &splitter_levels, &vars, &level_params)?;
        // Step F: create each branch goal, reduce it (defeq + propositional when overlapping),
        // close its branch term, and reintroduce reverted locals.
        let mut branch_terms = Vec::with_capacity(opened.len());
        let mut branches = Vec::with_capacity(opened.len());
        for (alt_index, alt) in opened.iter().enumerate() {
            self.tick()?;
            let mut branch_lctx = LocalContext::new();
            // Determine whether each field is directly a local discriminant's bare variable pattern.
            // When it is, keep the field in the local discriminant's original slot (with the user's
            // name) and defer the inaccessible copy of the discriminant until after `goal.lctx`,
            // matching Lean's `generalizeTargetsEq` + `Cases.unifyEqs?` local ordering.
            let mut var_to_field: HashMap<FVarId, LocalDecl> = HashMap::new();
            let mut placed_fields: HashSet<FVarId> = HashSet::new();
            for (r, var) in vars.iter().enumerate() {
                if var.from_local
                    && let ExprNode::FVar { id } = alt.patterns[r].node()
                    && let Some(field) = alt.fields.iter().find(|f| &f.id == id)
                {
                    var_to_field
                        .entry(var.local.id.clone())
                        .or_insert_with(|| field.clone());
                }
            }
            let mut deferred_vars: Vec<LocalDecl> = Vec::new();
            for local in goal.lctx.decls() {
                if let Some(pos) = vars.iter().position(|v| v.local.id == local.id)
                    && vars[pos].from_local
                {
                    let mut renamed = local.clone();
                    renamed.user_name = self.fresh_inaccessible(&plan.motive_names[pos])?;
                    if let Some(field) = var_to_field.get(&local.id)
                        && !placed_fields.contains(&field.id)
                        && self
                            .elimination_reads(&field.type_)?
                            .iter()
                            .all(|dep| branch_lctx.find(dep).is_some())
                    {
                        branch_lctx.add_param(
                            field.id.clone(),
                            local.user_name.clone(),
                            field.type_.clone(),
                            BinderInfo::Default,
                        );
                        placed_fields.insert(field.id.clone());
                    }
                    deferred_vars.push(renamed);
                    continue;
                }
                eliminate::add_local(&mut branch_lctx, local);
            }
            for deferred in deferred_vars {
                eliminate::add_local(&mut branch_lctx, &deferred);
            }
            for field in &alt.fields {
                if placed_fields.contains(&field.id) {
                    continue;
                }
                let user_name = if let Some(var) = vars.iter().find(|v| {
                    var_to_field
                        .get(&v.local.id)
                        .is_some_and(|f| f.id == field.id)
                }) {
                    var.local.user_name.clone()
                } else {
                    self.fresh_inaccessible(&field.user_name)?
                };
                branch_lctx.add_param(
                    field.id.clone(),
                    user_name,
                    field.type_.clone(),
                    BinderInfo::Default,
                );
            }
            let mut introduced: Vec<LocalDecl> =
                Vec::with_capacity(alt.fields.len() + alt.overlap_props.len());
            for field in &alt.fields {
                if let Some(decl) = branch_lctx.find(&field.id).cloned() {
                    introduced.push(decl);
                } else {
                    return Err(unsupported());
                }
            }
            let mut overlap_ids = Vec::with_capacity(alt.overlap_props.len());
            for prop in &alt.overlap_props {
                let id = FVarId(self.fresh_name()?);
                let user_name = self.fresh_inaccessible(&super::name(&["x"]))?;
                branch_lctx.add_param(id.clone(), user_name, prop.clone(), BinderInfo::Default);
                let decl = branch_lctx.find(&id).cloned().ok_or_else(unsupported)?;
                introduced.push(decl);
                overlap_ids.push(id);
            }
            self.txn.lctx = branch_lctx.clone();
            let mut raw_target = goal_target.clone();
            for (var, pattern) in vars.iter().zip(&alt.patterns) {
                raw_target = replace_fvar(&raw_target, &var.local.id, pattern)?;
            }
            let (reduced_target, transports) = self.split_reduce_declared_matcher_branch(
                &raw_target,
                &plan,
                alt_index,
                &alt.fields,
                &alt.patterns,
                &overlap_ids,
                &level_params,
            )?;
            let (branch_term, branch) = self.build_declared_matcher_branch(
                &goal.lctx,
                branch_lctx,
                &alt.fields,
                &introduced,
                &raw_target,
                &reduced_target,
                transports,
                &reverted_deps,
                &reverted_subject,
                &generated_heq_ids,
            )?;
            branch_terms.push(branch_term);
            branches.push(branch);
        }
        // Step G: walk the matcher's own `casesOn`/`dite` value to synthesize the checked proof
        // closing `goal`.
        self.txn.lctx = goal.lctx.clone();
        let discr_exprs: Vec<Expr> = vars
            .iter()
            .map(|var| Expr::fvar(var.local.id.clone()))
            .collect();
        let proof_term = self.synthesize_declared_matcher_proof(
            &plan,
            &splitter_levels,
            &motive,
            &discr_exprs,
            &opened,
            &branch_terms,
            &level_params,
        )?;
        // Step H: commit the closure and subgoals in written alternative order.
        proof.work.push(Work::Close(goal, proof_term));
        for (index, branch) in branches.into_iter().enumerate().rev() {
            self.goal_tags.insert(
                branch.id.clone(),
                super::super::super::trace::append_tag(
                    &parent,
                    &Name::str(Name::anonymous(), format!("h_{}", index + 1)),
                ),
            );
            proof.work.push(Work::Goal(branch));
        }
        Ok(())
    }

    /// Build a branch goal and its closed proof term, unifying any generated `heq : e = field`
    /// or trivial `heq : t = t` equations (as `Cases.unifyEqs?` does at the pin) with `@Eq.rec`
    /// so computed wildcard branches and repeated-discriminant branches drop redundant locals.
    #[allow(clippy::too_many_arguments)]
    fn build_declared_matcher_branch(
        &mut self,
        base_lctx: &LocalContext,
        branch_lctx: LocalContext,
        alt_fields: &[LocalDecl],
        introduced: &[LocalDecl],
        raw_target: &Expr,
        reduced_target: &Expr,
        transports: Vec<PropTransport>,
        reverted_deps: &[LocalDecl],
        reverted_subject: &[LocalDecl],
        generated_heq_ids: &HashSet<FVarId>,
    ) -> Result<(Expr, ProofGoal), NatDefinitionElabError> {
        let field_count = alt_fields.len();
        let field_decls = &introduced[..field_count];
        let overlap_decls = &introduced[field_count..];
        let mut raw_proof_and_branch: Option<(Expr, ProofGoal)> = None;

        if !generated_heq_ids.is_empty() && !reverted_deps.is_empty() {
            // Open the leading `reverted_deps.len()` binders of `reduced_target` in `branch_lctx`.
            self.txn.lctx = branch_lctx.clone();
            let mut cursor = reduced_target.clone();
            let mut opened_deps: Vec<(LocalDecl, bool)> = Vec::with_capacity(reverted_deps.len());
            let mut opened_ok = true;
            for dep in reverted_deps {
                let (binder_name, binder_type, body, binder_info) = match cursor.node() {
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => (
                        binder_name.clone(),
                        binder_type.clone(),
                        body.clone(),
                        *binder_info,
                    ),
                    _ => {
                        opened_ok = false;
                        break;
                    }
                };
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), binder_name, binder_type, binder_info);
                let decl = self.txn.lctx.find(&id).cloned().ok_or_else(unsupported)?;
                let is_generated_heq = generated_heq_ids.contains(&dep.id);
                opened_deps.push((decl, is_generated_heq));
                cursor = self.substitute(&body, &Expr::fvar(id))?;
            }
            if opened_ok {
                let after_deps = cursor;
                // Identify generated `heq` binders that are reflexive (`t = t`) or equate an
                // expression to a bare alternative field (`e = field_id`).
                struct FieldElim {
                    dep_idx: usize,
                    field_id: FVarId,
                    type_: Expr,
                    level: Level,
                    lhs: Expr,
                }
                let mut drop_dep = vec![false; opened_deps.len()];
                let mut elim_fields: Vec<FieldElim> = Vec::new();
                let mut eliminated_field_ids: HashSet<FVarId> = HashSet::new();
                let all_field_ids: HashSet<FVarId> =
                    field_decls.iter().map(|f| f.id.clone()).collect();
                let opened_dep_ids: HashSet<FVarId> =
                    opened_deps.iter().map(|(d, _)| d.id.clone()).collect();
                for (dep_idx, (dep_decl, is_gen)) in opened_deps.iter().enumerate() {
                    if !*is_gen {
                        continue;
                    }
                    // Generated `heq` must not be read by any later dep or the target.
                    let mut used = self.elimination_reads(&after_deps)?.contains(&dep_decl.id);
                    for (later, _) in &opened_deps[dep_idx + 1..] {
                        if used {
                            break;
                        }
                        used = self.elimination_reads(&later.type_)?.contains(&dep_decl.id);
                    }
                    if used {
                        continue;
                    }
                    let eq_type = self.whnf(&dep_decl.type_)?;
                    let (head, args) = spine(&eq_type);
                    let (ExprNode::Const { name, levels }, [alpha, lhs, rhs]) =
                        (head.node(), args.as_slice())
                    else {
                        continue;
                    };
                    if *name != super::name(&["Eq"]) || levels.len() != 1 {
                        continue;
                    }
                    if lhs == rhs {
                        drop_dep[dep_idx] = true;
                        continue;
                    }
                    if let ExprNode::FVar { id: field_id } = rhs.node()
                        && all_field_ids.contains(field_id)
                        && !eliminated_field_ids.contains(field_id)
                    {
                        let lhs_reads = self.elimination_reads(lhs)?;
                        let alpha_reads = self.elimination_reads(alpha)?;
                        let field_used_in_other_field_type = field_decls.iter().any(|f| {
                            f.id != *field_id
                                && self
                                    .elimination_reads(&f.type_)
                                    .is_ok_and(|reads| reads.contains(field_id))
                        });
                        if !lhs_reads.contains(field_id)
                            && !alpha_reads.contains(field_id)
                            && lhs_reads.is_disjoint(&eliminated_field_ids)
                            && alpha_reads.is_disjoint(&eliminated_field_ids)
                            && lhs_reads.is_disjoint(&opened_dep_ids)
                            && alpha_reads.is_disjoint(&opened_dep_ids)
                            && !field_used_in_other_field_type
                        {
                            // Also make sure no earlier `elim_fields` lhs/type mentions `field_id`,
                            // so all field eliminations commute independently.
                            let commutes = elim_fields.iter().all(|prev| {
                                self.elimination_reads(&prev.lhs)
                                    .is_ok_and(|r| !r.contains(field_id))
                                    && self
                                        .elimination_reads(&prev.type_)
                                        .is_ok_and(|r| !r.contains(field_id))
                            });
                            if commutes {
                                drop_dep[dep_idx] = true;
                                eliminated_field_ids.insert(field_id.clone());
                                elim_fields.push(FieldElim {
                                    dep_idx,
                                    field_id: field_id.clone(),
                                    type_: alpha.clone(),
                                    level: levels[0].clone(),
                                    lhs: lhs.clone(),
                                });
                            }
                        }
                    }
                }
                if drop_dep.iter().any(|&d| d) {
                    // Build `q_base = ∀ overlap_decls, ∀ kept_deps, after_deps` (unsubstituted,
                    // in `branch_lctx` where all `field_decls` are in scope).
                    let kept_dep_indices: Vec<usize> =
                        (0..opened_deps.len()).filter(|&i| !drop_dep[i]).collect();
                    let mut q_base = after_deps.clone();
                    for &i in kept_dep_indices.iter().rev() {
                        q_base = self.close_equality_binder(&opened_deps[i].0, q_base, false)?;
                    }
                    for ov in overlap_decls.iter().rev() {
                        q_base = self.close_equality_binder(ov, q_base, false)?;
                    }
                    // Apply every `field_id := lhs` substitution to obtain the simplified branch
                    // context, overlaps, kept deps, and target.
                    let subst_all = |mut expr: Expr| -> Result<Expr, NatDefinitionElabError> {
                        for elim in &elim_fields {
                            expr = replace_fvar(&expr, &elim.field_id, &elim.lhs)?;
                        }
                        Ok(expr)
                    };
                    let mut final_lctx = LocalContext::new();
                    for local in branch_lctx.decls() {
                        if eliminated_field_ids.contains(&local.id) {
                            continue;
                        }
                        let mut updated = local.clone();
                        if overlap_decls.iter().any(|ov| ov.id == local.id) {
                            updated.type_ = subst_all(updated.type_)?;
                        }
                        eliminate::add_local(&mut final_lctx, &updated);
                    }
                    let mut final_introduced = Vec::new();
                    let mut kept_fields = Vec::new();
                    for field in field_decls {
                        if !eliminated_field_ids.contains(&field.id) {
                            let decl = final_lctx
                                .find(&field.id)
                                .cloned()
                                .ok_or_else(unsupported)?;
                            kept_fields.push(decl.clone());
                            final_introduced.push(decl);
                        }
                    }
                    for ov in overlap_decls {
                        let decl = final_lctx.find(&ov.id).cloned().ok_or_else(unsupported)?;
                        final_introduced.push(decl);
                    }
                    let mut final_target_with_kept_deps = subst_all(after_deps.clone())?;
                    for &i in kept_dep_indices.iter().rev() {
                        let mut dep_decl = opened_deps[i].0.clone();
                        dep_decl.type_ = subst_all(dep_decl.type_)?;
                        final_target_with_kept_deps = self.close_equality_binder(
                            &dep_decl,
                            final_target_with_kept_deps,
                            false,
                        )?;
                    }
                    let mut function_type = final_target_with_kept_deps.clone();
                    for decl in final_introduced.iter().rev() {
                        function_type = self.close_equality_binder(decl, function_type, false)?;
                    }
                    self.txn.lctx = base_lctx.clone();
                    let (hole, mut branch) = self.proof_goal(function_type)?;
                    branch.target = final_target_with_kept_deps;
                    branch.lctx = final_lctx.clone();
                    branch.introduced = final_introduced;
                    // Build `cur_proof : q_base` by unwinding each `FieldElim` in reverse with
                    // `@Eq.rec`. `self.txn.lctx` already holds `branch_lctx + opened_deps`.
                    self.txn.lctx = branch_lctx.clone();
                    for (dep_decl, _) in &opened_deps {
                        eliminate::add_local(&mut self.txn.lctx, dep_decl);
                    }
                    let mut cur_proof = hole;
                    for field in &kept_fields {
                        cur_proof = Expr::app(cur_proof, Expr::fvar(field.id.clone()));
                    }
                    // At step `s` (from `elim_fields.len() - 1` down to `0`), `cur_proof` has
                    // type `q_base` with `elim_fields[0..=s]` substituted; applying `@Eq.rec`
                    // lifts it to `q_base` with `elim_fields[0..s]` substituted.
                    for s in (0..elim_fields.len()).rev() {
                        let mut target_after_s = q_base.clone();
                        for prev in &elim_fields[..s] {
                            target_after_s =
                                replace_fvar(&target_after_s, &prev.field_id, &prev.lhs)?;
                        }
                        let elim = &elim_fields[s];
                        let p_level = self.split_sort_level(&target_after_s)?;
                        let z_id = FVarId(self.fresh_name()?);
                        let eq_lhs_z = apps(
                            constant("Eq", vec![elim.level.clone()]),
                            [
                                elim.type_.clone(),
                                elim.lhs.clone(),
                                Expr::fvar(z_id.clone()),
                            ],
                        );
                        let body_z = replace_fvar(
                            &target_after_s,
                            &elim.field_id,
                            &Expr::fvar(z_id.clone()),
                        )?;
                        let motive = Expr::lam(
                            super::name(&["z"]),
                            elim.type_.clone(),
                            Expr::lam(
                                Name::anonymous(),
                                eq_lhs_z
                                    .abstract_fvar(&z_id, 0)
                                    .map_err(|_| unsupported())?,
                                body_z.abstract_fvar(&z_id, 1).map_err(|_| unsupported())?,
                                BinderInfo::Default,
                            ),
                            BinderInfo::Default,
                        );
                        cur_proof = apps(
                            constant("Eq.rec", vec![p_level, elim.level.clone()]),
                            [
                                elim.type_.clone(),
                                elim.lhs.clone(),
                                motive,
                                cur_proof,
                                Expr::fvar(elim.field_id.clone()),
                                Expr::fvar(opened_deps[elim.dep_idx].0.id.clone()),
                            ],
                        );
                    }
                    // Apply `cur_proof : q_base` to `overlap_decls` and `kept_deps`.
                    for ov in overlap_decls {
                        cur_proof = Expr::app(cur_proof, Expr::fvar(ov.id.clone()));
                    }
                    for &i in &kept_dep_indices {
                        cur_proof = Expr::app(cur_proof, Expr::fvar(opened_deps[i].0.id.clone()));
                    }
                    // Close over all `opened_deps` to recover type `reduced_target`.
                    for (dep_decl, _) in opened_deps.iter().rev() {
                        cur_proof = self.close_equality_binder(dep_decl, cur_proof, true)?;
                    }
                    // Reintroduce kept `reverted_deps` and `reverted_subject` into `branch`.
                    self.txn.lctx = final_lctx;
                    for &i in &kept_dep_indices {
                        self.introduce_proof_binder(
                            &mut branch,
                            reverted_deps[i].user_name.clone(),
                        )?;
                    }
                    for local in reverted_subject {
                        self.introduce_proof_binder(&mut branch, local.user_name.clone())?;
                    }
                    branch.lctx = self.txn.lctx.clone();
                    raw_proof_and_branch = Some((cur_proof, branch));
                }
            }
        }

        let (mut raw_proof, branch) = match raw_proof_and_branch {
            Some(pair) => {
                self.txn.lctx = branch_lctx;
                pair
            }
            None => {
                let mut function_type = reduced_target.clone();
                for decl in introduced.iter().rev() {
                    function_type = self.close_equality_binder(decl, function_type, false)?;
                }
                self.txn.lctx = base_lctx.clone();
                let (hole, mut branch) = self.proof_goal(function_type)?;
                branch.target = reduced_target.clone();
                branch.lctx = branch_lctx.clone();
                branch.introduced = introduced.to_vec();
                self.txn.lctx = branch_lctx;
                let mut raw_proof = hole;
                for decl in introduced {
                    raw_proof = Expr::app(raw_proof, Expr::fvar(decl.id.clone()));
                }
                for local in reverted_deps {
                    self.introduce_proof_binder(&mut branch, local.user_name.clone())?;
                }
                for local in reverted_subject {
                    self.introduce_proof_binder(&mut branch, local.user_name.clone())?;
                }
                branch.lctx = self.txn.lctx.clone();
                (raw_proof, branch)
            }
        };
        if transports.is_empty() {
            self.constrain(raw_target, reduced_target)?;
            self.flush(false)?;
        } else {
            for transport in transports.into_iter().rev() {
                raw_proof = transport.apply(raw_proof);
            }
        }
        let mut branch_term = raw_proof;
        for decl in introduced.iter().rev() {
            branch_term = self.close_equality_binder(decl, branch_term, true)?;
        }
        Ok((branch_term, branch))
    }

    #[allow(clippy::too_many_arguments)]
    fn split_generalize_declared_matcher(
        &mut self,
        target: &Expr,
        plan: &DeclaredMatcherPlan,
        position: usize,
        expression: &Expr,
        marker: &Expr,
        eq_marker: Option<&Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let prefix = self.instantiate(&plan.prefix)?;
        let mut done = HashMap::<usize, Expr>::new();
        let mut pending = vec![(target.clone(), false)];
        let mut found = false;
        while let Some((expr, exit)) = pending.pop() {
            self.tick()?;
            let key = expr.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            let parts = children(&expr);
            if !exit {
                pending.push((expr, true));
                pending.extend(parts.into_iter().map(|part| (part, false)));
                continue;
            }
            let mut moved = false;
            let parts = parts
                .into_iter()
                .map(|part| {
                    let next = done
                        .get(&part.allocation_identity())
                        .expect("split generalization child")
                        .clone();
                    moved |= next.allocation_identity() != part.allocation_identity();
                    next
                })
                .collect();
            let mut value = if moved {
                rebuild(&expr, parts)
            } else {
                expr.clone()
            };
            let (head, arguments) = spine(&expr);
            if matches!(head.node(), ExprNode::Const { name, .. } if name == &plan.matcher.base.name)
                && arguments.len() >= plan.row.arity()
                && arguments.get(position) == Some(expression)
                && arguments[..plan.row.num_params + 1]
                    .iter()
                    .cloned()
                    .fold(head, Expr::app)
                    == prefix
            {
                let (vhead, mut vargs) = spine(&value);
                vargs[position] = marker.clone();
                if let Some(eq_marker) = eq_marker
                    && self.txn.env.contains(&super::name(&["Eq", "trans"]))
                {
                    let alt_offset = plan.row.prefix();
                    for (alt_idx, &field_count) in plan.row.alt_fields.iter().enumerate() {
                        vargs[alt_offset + alt_idx] = self.rewrite_alt_discr_eqs(
                            &vargs[alt_offset + alt_idx],
                            field_count,
                            expression,
                            marker,
                            eq_marker,
                        )?;
                    }
                }
                value = vargs.into_iter().fold(vhead, Expr::app);
                found = true;
            }
            done.insert(key, value);
        }
        if !found {
            return Err(unsupported());
        }
        done.remove(&target.allocation_identity())
            .ok_or_else(unsupported)
    }

    /// Simultaneously generalize all discriminants of a dependent declared matcher from its
    /// `motive_type` telescope (`generalizeMatchDiscrs` in `Lean/Meta/Tactic/Split.lean:150-205`),
    /// connecting each original discriminant to its fresh local via `Eq` (when types match) or
    /// `HEq` (when the discriminant's type depends on earlier generalized discriminants).
    fn split_generalize_dependent_discrs(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        plan: &DeclaredMatcherPlan,
        motive_type: &Expr,
    ) -> Result<(ProofGoal, Vec<DiscrVar>, HashSet<FVarId>), NatDefinitionElabError> {
        let base_lctx = goal.lctx.clone();
        self.txn.lctx = base_lctx.clone();
        let mut cursor = motive_type.clone();
        let names = plan
            .motive_names
            .get(..plan.row.num_discrs)
            .ok_or_else(unsupported)?;
        let mut discr_decls = Vec::with_capacity(names.len());
        for motive_name in names {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
            else {
                return Err(unsupported());
            };
            let user_name = self.fresh_inaccessible(motive_name)?;
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                id.clone(),
                user_name,
                binder_type.clone(),
                BinderInfo::Default,
            );
            let decl = self.txn.lctx.find(&id).cloned().ok_or_else(unsupported)?;
            discr_decls.push(decl);
            cursor = self.substitute(body, &Expr::fvar(id))?;
        }
        let mut eq_decls = Vec::with_capacity(plan.row.num_discrs);
        let mut rfl_terms = Vec::with_capacity(plan.row.num_discrs);
        let mut eq_is_eq = Vec::with_capacity(plan.row.num_discrs);
        for r in 0..plan.row.num_discrs {
            self.tick()?;
            let lhs = self.instantiate(&plan.discriminants[r].value)?;
            let lhs_ty = self.instantiate(&plan.discriminants[r].type_)?;
            let rhs = Expr::fvar(discr_decls[r].id.clone());
            let rhs_ty = &discr_decls[r].type_;
            let level = self.sort_level_of(&lhs_ty)?;
            let rhs_reads = self.elimination_reads(rhs_ty)?;
            let depends_on_earlier = discr_decls[..r]
                .iter()
                .any(|prev| rhs_reads.contains(&prev.id));
            let same_type =
                !depends_on_earlier && self.coercion_kernel_eq(lhs_ty.clone(), rhs_ty.clone())?;
            let (eq_ty, rfl_val) = if same_type {
                (
                    apps(
                        constant("Eq", vec![level.clone()]),
                        [lhs_ty.clone(), lhs.clone(), rhs],
                    ),
                    apps(constant("Eq.refl", vec![level]), [lhs_ty, lhs]),
                )
            } else {
                if !self.txn.env.contains(&super::name(&["HEq"]))
                    || !self.txn.env.contains(&super::name(&["HEq", "refl"]))
                {
                    return Err(unsupported());
                }
                (
                    apps(
                        constant("HEq", vec![level.clone()]),
                        [lhs_ty.clone(), lhs.clone(), rhs_ty.clone(), rhs],
                    ),
                    apps(constant("HEq.refl", vec![level]), [lhs_ty, lhs]),
                )
            };
            let eq_name = self.fresh_inaccessible(&super::name(&["heq"]))?;
            let eq_id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(eq_id.clone(), eq_name, eq_ty, BinderInfo::Default);
            let eq_decl = self
                .txn
                .lctx
                .find(&eq_id)
                .cloned()
                .ok_or_else(unsupported)?;
            eq_decls.push(eq_decl);
            rfl_terms.push(rfl_val);
            eq_is_eq.push(same_type);
        }
        let goal_target = self.instantiate(&goal.target)?;
        let marker_exprs: Vec<Expr> = discr_decls
            .iter()
            .map(|decl| Expr::fvar(decl.id.clone()))
            .collect();
        let eq_exprs: Vec<(Expr, bool)> = eq_decls
            .iter()
            .zip(&eq_is_eq)
            .map(|(decl, &is_eq)| (Expr::fvar(decl.id.clone()), is_eq))
            .collect();
        let replaced_target = self.split_generalize_declared_matcher_all(
            &goal_target,
            plan,
            &marker_exprs,
            &eq_exprs,
        )?;
        let mut target_new = replaced_target;
        for eq_decl in eq_decls.iter().rev() {
            target_new = self.close_equality_binder(eq_decl, target_new, false)?;
        }
        for discr_decl in discr_decls.iter().rev() {
            target_new = self.close_equality_binder(discr_decl, target_new, false)?;
        }
        self.txn.lctx = base_lctx;
        let sort = self.known_type(&target_new)?.ok_or_else(unsupported)?;
        let check = self.hole(sort)?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::SafeDefinitions;
        let report = self
            .txn
            .unify(&check, &target_new, budget)
            .map_err(|reason| failure(SourceInferenceError::Unification(Box::new(reason))))?;
        assert!(report.awakened.is_empty(), "private source queue");
        let (hole, mut next_goal) = self.proof_goal(target_new.clone())?;
        self.inherit_goal_tag(&goal, &next_goal);
        let mut vars = Vec::with_capacity(plan.row.num_discrs);
        for decl in &discr_decls {
            self.introduce_proof_binder(&mut next_goal, decl.user_name.clone())?;
            let introduced = next_goal
                .introduced
                .last()
                .cloned()
                .ok_or_else(unsupported)?;
            vars.push(DiscrVar {
                local: introduced,
                from_local: false,
            });
        }
        let mut generated_heq_ids = HashSet::new();
        for eq_decl in &eq_decls {
            self.introduce_proof_binder(&mut next_goal, eq_decl.user_name.clone())?;
            let introduced = next_goal
                .introduced
                .last()
                .cloned()
                .ok_or_else(unsupported)?;
            generated_heq_ids.insert(introduced.id);
        }
        next_goal.lctx = self.txn.lctx.clone();
        let mut body = Expr::bvar(0).map_err(|_| unsupported())?;
        for discr in &plan.discriminants {
            body = Expr::app(body, self.instantiate(&discr.value)?);
        }
        for rfl_val in rfl_terms {
            body = Expr::app(body, rfl_val);
        }
        let closed = Expr::let_e(self.fresh_name()?, target_new, hole, body, false);
        proof.work.push(Work::Close(goal, closed));
        Ok((next_goal, vars, generated_heq_ids))
    }

    fn split_generalize_declared_matcher_all(
        &mut self,
        target: &Expr,
        plan: &DeclaredMatcherPlan,
        markers: &[Expr],
        eq_markers: &[(Expr, bool)],
    ) -> Result<Expr, NatDefinitionElabError> {
        let prefix = self.instantiate(&plan.prefix)?;
        let mut expected_discrs = Vec::with_capacity(plan.row.num_discrs);
        for discr in &plan.discriminants {
            expected_discrs.push(self.instantiate(&discr.value)?);
        }
        let mut done = HashMap::<usize, Expr>::new();
        let mut pending = vec![(target.clone(), false)];
        let mut found = false;
        while let Some((expr, exit)) = pending.pop() {
            self.tick()?;
            let key = expr.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            let parts = children(&expr);
            if !exit {
                pending.push((expr, true));
                pending.extend(parts.into_iter().map(|part| (part, false)));
                continue;
            }
            let mut moved = false;
            let parts = parts
                .into_iter()
                .map(|part| {
                    let next = done
                        .get(&part.allocation_identity())
                        .expect("split generalization child")
                        .clone();
                    moved |= next.allocation_identity() != part.allocation_identity();
                    next
                })
                .collect();
            let mut value = if moved {
                rebuild(&expr, parts)
            } else {
                expr.clone()
            };
            let (head, arguments) = spine(&expr);
            let discr_start = plan.row.num_params + 1;
            if matches!(head.node(), ExprNode::Const { name, .. } if name == &plan.matcher.base.name)
                && arguments.len() >= plan.row.arity()
                && arguments[..discr_start]
                    .iter()
                    .cloned()
                    .fold(head, Expr::app)
                    == prefix
                && (0..plan.row.num_discrs)
                    .all(|r| arguments.get(discr_start + r) == Some(&expected_discrs[r]))
            {
                let (vhead, mut vargs) = spine(&value);
                for (r, marker) in markers.iter().enumerate() {
                    vargs[discr_start + r] = marker.clone();
                }
                if self.txn.env.contains(&super::name(&["Eq", "trans"])) {
                    let alt_offset = plan.row.prefix();
                    for (r, (eq_marker, is_eq)) in eq_markers.iter().enumerate() {
                        if !*is_eq {
                            continue;
                        }
                        for (alt_idx, &field_count) in plan.row.alt_fields.iter().enumerate() {
                            vargs[alt_offset + alt_idx] = self.rewrite_alt_discr_eqs(
                                &vargs[alt_offset + alt_idx],
                                field_count,
                                &expected_discrs[r],
                                &markers[r],
                                eq_marker,
                            )?;
                        }
                    }
                }
                value = vargs.into_iter().fold(vhead, Expr::app);
                found = true;
            }
            done.insert(key, value);
        }
        if !found {
            return Err(unsupported());
        }
        done.remove(&target.allocation_identity())
            .ok_or_else(unsupported)
    }

    /// `withNewAltEqs` (`Lean/Meta/Tactic/Split.lean:184-187`): when generalizing
    /// computed discriminant `expression` to `marker` with `eq_marker : expression = marker`,
    /// update each dependent `match h : e with` alternative's `h : expression = pat` binder
    /// to `h' : marker = pat`, substituting `Eq.trans eq_marker h'` for `h` in the body.
    fn rewrite_alt_discr_eqs(
        &mut self,
        alt: &Expr,
        field_count: usize,
        expression: &Expr,
        marker: &Expr,
        eq_marker: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut cursor = alt.clone();
        let mut fields: Vec<(Name, Expr, BinderInfo, FVarId)> = Vec::with_capacity(field_count);
        for _ in 0..field_count {
            let ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = cursor.node()
            else {
                return Ok(alt.clone());
            };
            let id = FVarId(self.fresh_name()?);
            let (name, ty, bi, inner) = (
                binder_name.clone(),
                binder_type.clone(),
                *binder_info,
                body.clone(),
            );
            cursor = self.substitute(&inner, &Expr::fvar(id.clone()))?;
            fields.push((name, ty, bi, id));
        }
        let mut eq_binders: Vec<(Name, Expr, BinderInfo, FVarId)> = Vec::new();
        let mut changed = false;
        while let ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = cursor.node()
        {
            let Some((level, ty, lhs, rhs)) = equality_target(binder_type) else {
                break;
            };
            let (name, bi, inner) = (binder_name.clone(), *binder_info, body.clone());
            let new_id = FVarId(self.fresh_name()?);
            if lhs == *expression {
                let new_eq_ty = apps(
                    Expr::const_(super::name(&["Eq"]), vec![level.clone()]),
                    [ty.clone(), marker.clone(), rhs.clone()],
                );
                let trans = apps(
                    Expr::const_(super::name(&["Eq", "trans"]), vec![level]),
                    [
                        ty,
                        expression.clone(),
                        marker.clone(),
                        rhs,
                        eq_marker.clone(),
                        Expr::fvar(new_id.clone()),
                    ],
                );
                cursor = self.substitute(&inner, &trans)?;
                eq_binders.push((name, new_eq_ty, bi, new_id));
                changed = true;
            } else {
                let eq_ty = binder_type.clone();
                cursor = self.substitute(&inner, &Expr::fvar(new_id.clone()))?;
                eq_binders.push((name, eq_ty, bi, new_id));
            }
        }
        if !changed {
            return Ok(alt.clone());
        }
        for (name, ty, bi, id) in eq_binders.into_iter().rev() {
            cursor = Expr::lam(
                name,
                ty,
                cursor.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                bi,
            );
        }
        for (name, ty, bi, id) in fields.into_iter().rev() {
            cursor = Expr::lam(
                name,
                ty,
                cursor.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                bi,
            );
        }
        Ok(cursor)
    }

    fn open_declared_matcher_alternatives(
        &mut self,
        plan: &DeclaredMatcherPlan,
        splitter_levels: &[Level],
        vars: &[DiscrVar],
        level_params: &[Name],
    ) -> Result<Vec<OpenedAlt>, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let result = (|| {
            let mut type_ = self.instantiate_params(
                &plan.matcher.base.type_,
                &plan.matcher.base.level_params,
                splitter_levels,
            )?;
            for param in &plan.params {
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    return Err(unsupported());
                };
                type_ = self.substitute(body, param)?;
            }
            let (motive_type, body) = match type_.node() {
                ExprNode::ForallE {
                    binder_type, body, ..
                } => (binder_type.clone(), body.clone()),
                _ => return Err(unsupported()),
            };
            let motive_id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                motive_id.clone(),
                super::name(&["motive"]),
                motive_type,
                BinderInfo::Default,
            );
            type_ = self.substitute(&body, &Expr::fvar(motive_id.clone()))?;
            for var in vars {
                let ExprNode::ForallE { body, .. } = type_.node() else {
                    return Err(unsupported());
                };
                type_ = self.substitute(body, &Expr::fvar(var.local.id.clone()))?;
            }
            let mut raw_alt_types = Vec::with_capacity(plan.row.alt_fields.len());
            for _ in 0..plan.row.alt_fields.len() {
                let (binder_type, body) = match type_.node() {
                    ExprNode::ForallE {
                        binder_type, body, ..
                    } => (binder_type.clone(), body.clone()),
                    _ => return Err(unsupported()),
                };
                raw_alt_types.push(binder_type);
                let dummy = FVarId(self.fresh_name()?);
                type_ = self.substitute(&body, &Expr::fvar(dummy))?;
            }
            let mut opened = Vec::with_capacity(raw_alt_types.len());
            for (index, alt_type) in raw_alt_types.iter().enumerate() {
                self.tick()?;
                let base_len = self.txn.lctx.len();
                let OpenedAltParts {
                    fields,
                    patterns,
                    has_unit_thunk,
                    discr_eq_types,
                } = self.open_single_alt_type(
                    alt_type,
                    plan.row.alt_fields[index],
                    &plan.alt_binder_names[index],
                    &motive_id,
                    plan.row.num_discrs,
                )?;
                let field_ids: Vec<FVarId> = fields.iter().map(|f| f.id.clone()).collect();
                let mut overlap_props = Vec::new();
                for earlier in 0..index {
                    let earlier_checkpoint = self.txn.lctx.len();
                    let OpenedAltParts {
                        fields: earlier_fields,
                        patterns: earlier_patterns,
                        ..
                    } = self.open_single_alt_type(
                        &raw_alt_types[earlier],
                        plan.row.alt_fields[earlier],
                        &plan.alt_binder_names[earlier],
                        &motive_id,
                        plan.row.num_discrs,
                    )?;
                    let earlier_ids: Vec<FVarId> =
                        earlier_fields.iter().map(|f| f.id.clone()).collect();
                    if self.patterns_unify_columns(
                        &patterns,
                        &earlier_patterns,
                        &field_ids,
                        &earlier_ids,
                    ) {
                        let equations: Vec<(Expr, Expr)> =
                            patterns.iter().cloned().zip(earlier_patterns).collect();
                        if let Some(prop) =
                            self.simp_hypothesis(earlier_ids, equations, level_params)?
                        {
                            overlap_props.push(prop);
                        }
                    }
                    self.txn.lctx.truncate(earlier_checkpoint);
                }
                self.txn.lctx.truncate(base_len);
                opened.push(OpenedAlt {
                    fields,
                    patterns,
                    overlap_props,
                    has_unit_thunk,
                    discr_eq_types,
                });
            }
            Ok(opened)
        })();
        self.txn.lctx.truncate(checkpoint);
        result
    }

    fn open_single_alt_type(
        &mut self,
        alt_type: &Expr,
        field_count: usize,
        names: &[Name],
        motive_id: &FVarId,
        num_discrs: usize,
    ) -> Result<OpenedAltParts, NatDefinitionElabError> {
        let mut cursor = alt_type.clone();
        let mut fields = Vec::with_capacity(field_count);
        let mut has_unit_thunk = false;
        if field_count == 0 {
            if let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
                && matches!(
                    binder_type.node(),
                    ExprNode::Const { name, levels } if *name == super::name(&["Unit"]) && levels.is_empty()
                )
            {
                has_unit_thunk = true;
                cursor = self.substitute(body, &constant("Unit.unit", Vec::new()))?;
            }
        } else {
            for idx in 0..field_count {
                let (binder_name, binder_type, body) = match cursor.node() {
                    ExprNode::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        ..
                    } => (binder_name.clone(), binder_type.clone(), body.clone()),
                    _ => return Err(unsupported()),
                };
                let user_name = names.get(idx).cloned().unwrap_or(binder_name);
                let id = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_param(id.clone(), user_name, binder_type, BinderInfo::Default);
                let decl = self.txn.lctx.find(&id).cloned().ok_or_else(unsupported)?;
                fields.push(decl);
                cursor = self.substitute(&body, &Expr::fvar(id))?;
            }
        }
        // Dependent `match h : e with` matchers append non-dependent `Eq`/`HEq`
        // discriminant equality binders after the pattern fields.
        let mut discr_eq_types = Vec::new();
        while let ExprNode::ForallE {
            binder_type, body, ..
        } = cursor.node()
        {
            if body.has_loose_bvars() {
                break;
            }
            let (eq_head, _) = spine(binder_type);
            let is_eq = matches!(
                eq_head.node(),
                ExprNode::Const { name, .. }
                    if *name == super::name(&["Eq"]) || *name == super::name(&["HEq"])
            );
            if !is_eq {
                break;
            }
            discr_eq_types.push(binder_type.clone());
            cursor = body.clone();
        }
        let (head, args) = spine(&cursor);
        if !matches!(head.node(), ExprNode::FVar { id } if id == motive_id)
            || args.len() != num_discrs
        {
            return Err(unsupported());
        }
        Ok(OpenedAltParts {
            fields,
            patterns: args,
            has_unit_thunk,
            discr_eq_types,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn split_reduce_declared_matcher_branch(
        &mut self,
        root: &Expr,
        plan: &DeclaredMatcherPlan,
        alt_index: usize,
        fields: &[LocalDecl],
        patterns: &[Expr],
        overlap_ids: &[FVarId],
        level_params: &[Name],
    ) -> Result<(Expr, Vec<PropTransport>), NatDefinitionElabError> {
        let defeq = self.split_reduce_declared_matcher_defeq(root, plan)?;
        if overlap_ids.is_empty() {
            return Ok((defeq, Vec::new()));
        }
        // When overlap hypotheses are present, the matcher may remain stuck on a wildcard
        // pattern until rewritten propositionally with `prove_match_equation` + `Eq.rec`.
        let field_exprs: Vec<Expr> = fields.iter().map(|f| Expr::fvar(f.id.clone())).collect();
        let mut current = defeq;
        let mut transports = Vec::new();
        let mut skipped: HashSet<Expr> = HashSet::new();
        for _ in 0..MAX_REDUCTIONS {
            let Some(m_app) =
                self.find_stuck_declared_matcher(&current, plan, patterns, &skipped)?
            else {
                break;
            };
            let (_, args) = spine(&m_app);
            let rhs = beta_alt(
                &args[plan.row.prefix() + alt_index],
                &field_exprs,
                plan.row.alt_fields[alt_index],
            )?;
            let Some(eq_proof) =
                self.prove_match_equation(&m_app, &rhs, overlap_ids, level_params)?
            else {
                skipped.insert(m_app);
                continue;
            };
            let Some(m_type) = self.known_type(&m_app)? else {
                skipped.insert(m_app);
                continue;
            };
            let m_level = self.split_sort_level(&m_type)?;
            let target_level = self.split_sort_level(&current)?;
            let z_id = FVarId(self.fresh_name()?);
            let (replaced, changed) =
                self.replace_simp_reachable_term(&current, &m_app, &Expr::fvar(z_id.clone()))?;
            if !changed {
                skipped.insert(m_app);
                continue;
            }
            let next_target = replace_fvar(&replaced, &z_id, &rhs)?;
            let next_target = self.split_reduce_declared_matcher_defeq(&next_target, plan)?;
            // `eq_proof : m_app = rhs`. Symmetry via `Eq.rec` requires no `Eq.symm` constant:
            // `eq_symm : rhs = m_app := @Eq.rec α m_app (fun z _ => Eq z m_app) (Eq.refl m_app) rhs eq_proof`.
            let symm_motive = {
                let z = FVarId(self.fresh_name()?);
                let eq_z = apps(
                    constant("Eq", vec![m_level.clone()]),
                    [m_type.clone(), Expr::fvar(z.clone()), m_app.clone()],
                );
                let eq_m_z = apps(
                    constant("Eq", vec![m_level.clone()]),
                    [m_type.clone(), m_app.clone(), Expr::fvar(z.clone())],
                );
                Expr::lam(
                    super::name(&["z"]),
                    m_type.clone(),
                    Expr::lam(
                        Name::anonymous(),
                        eq_m_z.abstract_fvar(&z, 0).map_err(|_| unsupported())?,
                        eq_z.abstract_fvar(&z, 1).map_err(|_| unsupported())?,
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                )
            };
            let eq_symm = apps(
                constant("Eq.rec", vec![Level::zero(), m_level.clone()]),
                [
                    m_type.clone(),
                    m_app.clone(),
                    symm_motive,
                    apps(
                        constant("Eq.refl", vec![m_level.clone()]),
                        [m_type.clone(), m_app.clone()],
                    ),
                    rhs.clone(),
                    eq_proof,
                ],
            );
            // Transport motive: `fun z (_ : rhs = z) => current[m_app := z]`.
            let eq_rhs_z = apps(
                constant("Eq", vec![m_level.clone()]),
                [m_type.clone(), rhs.clone(), Expr::fvar(z_id.clone())],
            );
            let rw_motive = Expr::lam(
                super::name(&["z"]),
                m_type.clone(),
                Expr::lam(
                    Name::anonymous(),
                    eq_rhs_z
                        .abstract_fvar(&z_id, 0)
                        .map_err(|_| unsupported())?,
                    replaced
                        .abstract_fvar(&z_id, 1)
                        .map_err(|_| unsupported())?,
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            );
            transports.push(PropTransport {
                target_level,
                m_level,
                m_type,
                rhs,
                rw_motive,
                m_app,
                eq_symm,
            });
            current = next_target;
        }
        Ok((current, transports))
    }

    fn split_reduce_declared_matcher_defeq(
        &mut self,
        root: &Expr,
        plan: &DeclaredMatcherPlan,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut current = root.clone();
        for _ in 0..MAX_REDUCTIONS {
            let mut parameters = HashMap::new();
            let mut reaches = HashMap::new();
            let mut done = HashMap::<(usize, Reach), Expr>::new();
            let mut work = vec![(current.clone(), Reach::Simp, false)];
            let mut changed = false;
            while let Some((expr, reach, exit)) = work.pop() {
                self.tick()?;
                let key = (expr.allocation_identity(), reach);
                if done.contains_key(&key) {
                    continue;
                }
                let (head, args) = spine(&expr);
                if matches!(head.node(), ExprNode::Const { name, .. } if name == &plan.matcher.base.name)
                    && args.len() >= plan.row.arity()
                {
                    let reduced =
                        self.whnf_with_transparency(&expr, UnificationTransparency::None, false)?;
                    if reduced != expr {
                        changed = true;
                        done.insert(key, reduced);
                        continue;
                    }
                }
                let parts = children(&expr);
                if !exit {
                    let plan_reach = self.split_reaches(&expr, reach, &mut parameters)?;
                    work.push((expr, reach, true));
                    for (part, part_reach) in parts.into_iter().zip(&plan_reach) {
                        if let Some(part_reach) = part_reach {
                            work.push((part, *part_reach, false));
                        }
                    }
                    reaches.insert(key, plan_reach);
                    continue;
                }
                let plan_reach = reaches.remove(&key).expect("match reduction traversal");
                let mut moved = false;
                let parts = parts
                    .into_iter()
                    .zip(plan_reach)
                    .map(|(part, reach)| {
                        let value = reach
                            .and_then(|reach| done.get(&(part.allocation_identity(), reach)))
                            .cloned()
                            .unwrap_or_else(|| part.clone());
                        moved |= value.allocation_identity() != part.allocation_identity();
                        value
                    })
                    .collect();
                let value = if moved {
                    self.head_beta(rebuild(&expr, parts))?
                } else {
                    expr
                };
                done.insert(key, value);
            }
            let next = done
                .remove(&(current.allocation_identity(), Reach::Simp))
                .expect("match reduction root");
            if !changed {
                return Ok(next);
            }
            current = next;
        }
        Err(failure(SourceInferenceError::ResourceLimit))
    }

    fn find_stuck_declared_matcher(
        &mut self,
        root: &Expr,
        plan: &DeclaredMatcherPlan,
        expected_discrs: &[Expr],
        skipped: &HashSet<Expr>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut parameters = HashMap::new();
        let mut visited = HashSet::new();
        let mut work = vec![(root.clone(), Reach::Simp)];
        while let Some((expr, reach)) = work.pop() {
            self.tick()?;
            if !visited.insert((expr.allocation_identity(), reach)) {
                continue;
            }
            let (head, args) = spine(&expr);
            if matches!(head.node(), ExprNode::Const { name, .. } if name == &plan.matcher.base.name)
                && args.len() >= plan.row.arity()
                && args[plan.row.num_params + 1..plan.row.prefix()] == *expected_discrs
                && args[..plan.row.arity()]
                    .iter()
                    .all(|arg| !arg.has_loose_bvars())
            {
                // Return the exact matcher application (without trailing over-applied args).
                let exact = args[..plan.row.arity()]
                    .iter()
                    .cloned()
                    .fold(head, Expr::app);
                if !skipped.contains(&exact) {
                    return Ok(Some(exact));
                }
            }
            let parts = children(&expr);
            let plan_reach = self.split_reaches(&expr, reach, &mut parameters)?;
            for (part, part_reach) in parts.into_iter().zip(plan_reach).rev() {
                if let Some(part_reach) = part_reach {
                    work.push((part, part_reach));
                }
            }
        }
        Ok(None)
    }

    fn replace_simp_reachable_term(
        &mut self,
        root: &Expr,
        needle: &Expr,
        replacement: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let (needle_head, needle_args) = spine(needle);
        let mut parameters = HashMap::new();
        let mut reaches = HashMap::new();
        let mut done = HashMap::<(usize, Reach), Expr>::new();
        let mut work = vec![(root.clone(), Reach::Simp, false)];
        let mut changed = false;
        while let Some((expr, reach, exit)) = work.pop() {
            self.tick()?;
            let key = (expr.allocation_identity(), reach);
            if done.contains_key(&key) {
                continue;
            }
            if &expr == needle {
                changed = true;
                done.insert(key, replacement.clone());
                continue;
            }
            let (e_head, e_args) = spine(&expr);
            let over_applied_match = !needle_args.is_empty()
                && e_args.len() > needle_args.len()
                && e_head == needle_head
                && e_args[..needle_args.len()] == needle_args[..];
            let parts = children(&expr);
            if !exit {
                let mut plan_reach = self.split_reaches(&expr, reach, &mut parameters)?;
                if over_applied_match {
                    // The prefix `needle` itself is being replaced; only recurse into trailing args.
                    for slot in plan_reach.iter_mut().take(1 + needle_args.len()) {
                        *slot = None;
                    }
                }
                work.push((expr, reach, true));
                for (part, part_reach) in parts.into_iter().zip(&plan_reach) {
                    if let Some(part_reach) = part_reach {
                        work.push((part, *part_reach, false));
                    }
                }
                reaches.insert(key, plan_reach);
                continue;
            }
            let plan_reach = reaches.remove(&key).expect("term replacement traversal");
            let mut moved = false;
            let parts: Vec<Expr> = parts
                .into_iter()
                .zip(plan_reach)
                .map(|(part, reach)| {
                    let value = reach
                        .and_then(|reach| done.get(&(part.allocation_identity(), reach)))
                        .cloned()
                        .unwrap_or_else(|| part.clone());
                    moved |= value.allocation_identity() != part.allocation_identity();
                    value
                })
                .collect();
            let value = if over_applied_match {
                changed = true;
                parts[1 + needle_args.len()..]
                    .iter()
                    .cloned()
                    .fold(replacement.clone(), Expr::app)
            } else if moved {
                rebuild(&expr, parts)
            } else {
                expr
            };
            done.insert(key, value);
        }
        let next = done
            .remove(&(root.allocation_identity(), Reach::Simp))
            .expect("term replacement root");
        Ok((next, changed))
    }

    #[allow(clippy::too_many_arguments)]
    fn synthesize_declared_matcher_proof(
        &mut self,
        plan: &DeclaredMatcherPlan,
        splitter_levels: &[Level],
        motive: &Expr,
        discr_exprs: &[Expr],
        opened: &[OpenedAlt],
        branch_terms: &[Expr],
        level_params: &[Name],
    ) -> Result<Expr, NatDefinitionElabError> {
        if opened.iter().all(|alt| alt.overlap_props.is_empty()) {
            let mut proof = Expr::const_(plan.matcher.base.name.clone(), splitter_levels.to_vec());
            for param in &plan.params {
                proof = Expr::app(proof, param.clone());
            }
            proof = Expr::app(proof, motive.clone());
            for discr in discr_exprs {
                proof = Expr::app(proof, discr.clone());
            }
            for (alt_index, alt) in opened.iter().enumerate() {
                let mut alt_body = branch_terms[alt_index].clone();
                if alt.discr_eq_types.is_empty() && !alt.has_unit_thunk {
                    proof = Expr::app(proof, alt_body);
                    continue;
                }
                for field in &alt.fields {
                    alt_body = Expr::app(alt_body, Expr::fvar(field.id.clone()));
                }
                for eq_ty in alt.discr_eq_types.iter().rev() {
                    alt_body = Expr::lam(
                        Name::anonymous(),
                        eq_ty.clone(),
                        alt_body,
                        BinderInfo::Default,
                    );
                }
                if alt.has_unit_thunk {
                    alt_body = Expr::lam(
                        Name::anonymous(),
                        constant("Unit", Vec::new()),
                        alt_body,
                        BinderInfo::Default,
                    );
                }
                for field in alt.fields.iter().rev() {
                    alt_body = Expr::lam(
                        field.user_name.clone(),
                        field.type_.clone(),
                        alt_body
                            .abstract_fvar(&field.id, 0)
                            .map_err(|_| unsupported())?,
                        BinderInfo::Default,
                    );
                }
                proof = Expr::app(proof, alt_body);
            }
            return Ok(proof);
        }
        if opened.iter().any(|alt| !alt.discr_eq_types.is_empty()) {
            return Err(unsupported());
        }
        let mut body = self.instantiate_params(
            &plan.matcher.value,
            &plan.matcher.base.level_params,
            splitter_levels,
        )?;
        for param in &plan.params {
            let ExprNode::Lam { body: inner, .. } = body.node() else {
                return Err(unsupported());
            };
            body = self.substitute(inner, param)?;
        }
        let ExprNode::Lam { body: inner, .. } = body.node() else {
            return Err(unsupported());
        };
        body = self.substitute(inner, motive)?;
        for discr in discr_exprs {
            let ExprNode::Lam { body: inner, .. } = body.node() else {
                return Err(unsupported());
            };
            body = self.substitute(inner, discr)?;
        }
        let mut alt_markers = Vec::with_capacity(opened.len());
        for _ in 0..opened.len() {
            let ExprNode::Lam { body: inner, .. } = body.node() else {
                return Err(unsupported());
            };
            let marker = FVarId(self.fresh_name()?);
            body = self.substitute(inner, &Expr::fvar(marker.clone()))?;
            alt_markers.push(marker);
        }
        self.instantiate_splitter_tree(
            &body,
            plan,
            &alt_markers,
            opened,
            branch_terms,
            &[],
            level_params,
            0,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn instantiate_splitter_tree(
        &mut self,
        node: &Expr,
        plan: &DeclaredMatcherPlan,
        alt_markers: &[FVarId],
        opened: &[OpenedAlt],
        branch_terms: &[Expr],
        neg_hyps: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        const MAX_TREE_DEPTH: usize = 128;
        self.tick()?;
        if depth >= MAX_TREE_DEPTH {
            return Err(unsupported());
        }
        if let ExprNode::MData { expr, .. } = node.node() {
            return self.instantiate_splitter_tree(
                expr,
                plan,
                alt_markers,
                opened,
                branch_terms,
                neg_hyps,
                level_params,
                depth + 1,
            );
        }
        let (head, args) = spine(node);
        // Leaf: `alt_marker[i] arg_1 ... arg_q` (or `alt_marker[i] Unit.unit`).
        if let ExprNode::FVar { id } = head.node()
            && let Some(alt_index) = alt_markers.iter().position(|marker| marker == id)
        {
            let alt = &opened[alt_index];
            let field_count = plan.row.alt_fields[alt_index];
            let mut leaf = branch_terms[alt_index].clone();
            let leaf_fields: &[Expr] = if field_count == 0 {
                if args.len() != 1 {
                    return Err(unsupported());
                }
                &[]
            } else {
                if args.len() != field_count {
                    return Err(unsupported());
                }
                for arg in &args {
                    leaf = Expr::app(leaf, arg.clone());
                }
                &args
            };
            for overlap in &alt.overlap_props {
                let mut concrete = overlap.clone();
                for (field, value) in alt.fields.iter().zip(leaf_fields) {
                    concrete = replace_fvar(&concrete, &field.id, value)?;
                }
                let proof = self.prove_overlap_hypothesis(&concrete, neg_hyps, level_params)?;
                leaf = Expr::app(leaf, proof);
            }
            return Ok(leaf);
        }
        // Unreachable branch inside the matcher's own case tree (e.g. `False.elim`/`absurd`
        // discharging an impossible constructor such as `0 ≠ 0`): `motive` is already
        // substituted into `node`, so it already has the splitter's target type.
        if !self
            .elimination_reads(node)?
            .iter()
            .any(|id| alt_markers.contains(id))
        {
            return Ok(node.clone());
        }
        // Branch: `dite`, `Eq.ndrec_symm`, or `T.casesOn`.
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(unsupported());
        };
        if matches!(name.leaf_view(), LeafView::Str(s) if s.starts_with("_sparseCasesOn_"))
            && crate::eliminator_tags::read(
                &self.txn.env,
                crate::eliminator_tags::TagKind::SparseCasesOn,
            )
            .is_ok_and(|set| set.contains(name))
        {
            if let Some(expanded) = self.expand_sparse_cases_on_for_splitter(name, levels, &args)? {
                return self.instantiate_splitter_tree(
                    &expanded,
                    plan,
                    alt_markers,
                    opened,
                    branch_terms,
                    neg_hyps,
                    level_params,
                    depth + 1,
                );
            }
            return Err(unsupported());
        }
        if *name == super::name(&["dite"]) && args.len() == 5 {
            let new_then = self.transform_dite_then(
                &args[3],
                plan,
                alt_markers,
                opened,
                branch_terms,
                neg_hyps,
                level_params,
                depth + 1,
            )?;
            let new_else = match args[4].node() {
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let (binder_name, binder_type, body, binder_info) = (
                        binder_name.clone(),
                        binder_type.clone(),
                        body.clone(),
                        *binder_info,
                    );
                    let checkpoint = self.txn.lctx.len();
                    let transformed = (|| {
                        let id = FVarId(self.fresh_name()?);
                        self.txn.lctx.add_param(
                            id.clone(),
                            binder_name.clone(),
                            binder_type.clone(),
                            binder_info,
                        );
                        let opened_body = self.substitute(&body, &Expr::fvar(id.clone()))?;
                        let mut next_neg = neg_hyps.to_vec();
                        next_neg.push(id.clone());
                        let inner = self.instantiate_splitter_tree(
                            &opened_body,
                            plan,
                            alt_markers,
                            opened,
                            branch_terms,
                            &next_neg,
                            level_params,
                            depth + 1,
                        )?;
                        Ok(Expr::lam(
                            binder_name,
                            binder_type,
                            inner.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                            binder_info,
                        ))
                    })();
                    self.txn.lctx.truncate(checkpoint);
                    transformed?
                }
                _ => return Err(unsupported()),
            };
            return Ok(apps(
                head,
                [
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    new_then,
                    new_else,
                ],
            ));
        }
        if *name == super::name(&["Eq", "ndrec_symm"]) && (args.len() == 5 || args.len() == 6) {
            let new_inner = self.instantiate_splitter_tree(
                &args[3],
                plan,
                alt_markers,
                opened,
                branch_terms,
                neg_hyps,
                level_params,
                depth + 1,
            )?;
            let mut new_args = args;
            new_args[3] = new_inner;
            return Ok(new_args.into_iter().fold(head, Expr::app));
        }
        if !matches!(name.leaf_view(), LeafView::Str("casesOn")) {
            return Err(unsupported());
        }
        let family_name = name.parent();
        let Some(ConstantInfo::Induct(inductive)) = self.txn.env.find(&family_name).cloned() else {
            return Err(unsupported());
        };
        let minor_start = inductive.num_params as usize + 1 + inductive.num_indices as usize + 1;
        let minor_end = minor_start + inductive.ctors.len();
        if args.len() < minor_end {
            return Err(unsupported());
        }
        let extra_args = &args[minor_end..];
        let mut new_args = args[..minor_start].to_vec();
        for (ctor_name, minor) in inductive.ctors.iter().zip(&args[minor_start..minor_end]) {
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(ctor_name).cloned()
            else {
                return Err(unsupported());
            };
            let checkpoint = self.txn.lctx.len();
            let transformed = (|| {
                let mut cursor = minor.clone();
                let mut binders =
                    Vec::with_capacity(constructor.num_fields as usize + extra_args.len());
                for _ in 0..constructor.num_fields {
                    let (binder_name, binder_type, body, binder_info) = match cursor.node() {
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => (
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            *binder_info,
                        ),
                        _ => return Err(unsupported()),
                    };
                    let id = FVarId(self.fresh_name()?);
                    self.txn.lctx.add_param(
                        id.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        binder_info,
                    );
                    binders.push((id.clone(), binder_name, binder_type, binder_info));
                    cursor = self.substitute(&body, &Expr::fvar(id))?;
                }
                for _ in 0..extra_args.len() {
                    let ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = cursor.node()
                    else {
                        break;
                    };
                    let (binder_name, binder_type, body, binder_info) = (
                        binder_name.clone(),
                        binder_type.clone(),
                        body.clone(),
                        *binder_info,
                    );
                    let id = FVarId(self.fresh_name()?);
                    self.txn.lctx.add_param(
                        id.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        binder_info,
                    );
                    binders.push((id.clone(), binder_name, binder_type, binder_info));
                    cursor = self.substitute(&body, &Expr::fvar(id))?;
                }
                let mut body = self.instantiate_splitter_tree(
                    &cursor,
                    plan,
                    alt_markers,
                    opened,
                    branch_terms,
                    neg_hyps,
                    level_params,
                    depth + 1,
                )?;
                for (id, binder_name, binder_type, binder_info) in binders.into_iter().rev() {
                    body = Expr::lam(
                        binder_name,
                        binder_type,
                        body.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                        binder_info,
                    );
                }
                Ok(body)
            })();
            self.txn.lctx.truncate(checkpoint);
            new_args.push(transformed?);
        }
        new_args.extend(extra_args.iter().cloned());
        Ok(new_args.into_iter().fold(head, Expr::app))
    }

    fn expand_sparse_cases_on_for_splitter(
        &mut self,
        sparse_name: &Name,
        levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let Some(ConstantInfo::Defn(sparse_def)) = self.txn.env.find(sparse_name).cloned() else {
            return Ok(None);
        };
        if sparse_def.base.level_params.len() != levels.len() || args.len() < 3 {
            return Ok(None);
        }
        let mut body =
            self.instantiate_params(&sparse_def.value, &sparse_def.base.level_params, levels)?;
        let mut lam_count = 0usize;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            if lam_count >= args.len() - 1 {
                return Ok(None);
            }
            body = self.substitute(inner, &args[lam_count])?;
            lam_count += 1;
        }
        if args.len() != lam_count + 1 {
            return Ok(None);
        }
        let else_minor = &args[lam_count];
        let (rec_head, rec_args) = spine(&body);
        let ExprNode::Const { name: rec_name, .. } = rec_head.node() else {
            return Ok(None);
        };
        if !matches!(rec_name.leaf_view(), LeafView::Str("rec")) {
            return Ok(None);
        }
        let family_name = rec_name.parent();
        let Some(ConstantInfo::Induct(inductive)) = self.txn.env.find(&family_name).cloned() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Rec(recursor)) = self.txn.env.find(rec_name).cloned() else {
            return Ok(None);
        };
        if inductive.num_indices != 0 {
            return Ok(None);
        }
        let num_params = inductive.num_params as usize;
        if rec_args.len() != num_params + 1 + inductive.ctors.len() + 1
            || args.len() < num_params + 2
        {
            return Ok(None);
        }
        let params = &args[..num_params];
        let motive = &args[num_params];
        let major = &args[num_params + 1];
        let rec_arms = &rec_args[num_params + 1..num_params + 1 + inductive.ctors.len()];
        let cases_on = Name::str(family_name, "casesOn");
        let Some(ConstantInfo::Defn(cases_def)) = self.txn.env.find(&cases_on) else {
            return Ok(None);
        };
        if cases_def.base.level_params.len() != levels.len()
            || levels.len() < inductive.base.level_params.len()
        {
            return Ok(None);
        }
        let family_levels: Vec<Level> =
            levels[levels.len() - inductive.base.level_params.len()..].to_vec();
        // Count the total binder arity of each minor premise of `I.rec` so we peel
        // any trailing induction-hypothesis binders (for recursive constructors like
        // `List.cons` / `Tree.node`) before substituting `else_minor`.
        let mut minor_total_binders = Vec::with_capacity(inductive.ctors.len());
        let mut rec_ty_cursor = &recursor.base.type_;
        for _ in 0..(num_params + 1) {
            let ExprNode::ForallE { body, .. } = rec_ty_cursor.node() else {
                return Ok(None);
            };
            rec_ty_cursor = body;
        }
        for _ in 0..inductive.ctors.len() {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = rec_ty_cursor.node()
            else {
                return Ok(None);
            };
            let mut arity = 0usize;
            let mut m = binder_type;
            while let ExprNode::ForallE { body: inner, .. } = m.node() {
                arity += 1;
                m = inner;
            }
            minor_total_binders.push(arity);
            rec_ty_cursor = body;
        }
        let mut cases_args: Vec<Expr> = Vec::with_capacity(num_params + 2 + inductive.ctors.len());
        cases_args.extend(params.iter().cloned());
        cases_args.push(motive.clone());
        cases_args.push(major.clone());
        for ((ctor_name, rec_arm), total_binders) in inductive
            .ctors
            .iter()
            .zip(rec_arms)
            .zip(minor_total_binders)
        {
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(ctor_name).cloned()
            else {
                return Ok(None);
            };
            let Some(num_ihs) = total_binders.checked_sub(constructor.num_fields as usize) else {
                return Ok(None);
            };
            let checkpoint = self.txn.lctx.len();
            let built_minor = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
                let mut cursor = rec_arm.clone();
                let mut binders = Vec::with_capacity(constructor.num_fields as usize);
                for _ in 0..constructor.num_fields {
                    let ExprNode::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } = cursor.node()
                    else {
                        return Ok(None);
                    };
                    let (bname, bty, body, binfo) = (
                        binder_name.clone(),
                        binder_type.clone(),
                        body.clone(),
                        *binder_info,
                    );
                    let id = FVarId(self.fresh_name()?);
                    self.txn
                        .lctx
                        .add_param(id.clone(), bname.clone(), bty.clone(), binfo);
                    binders.push((id.clone(), bname, bty, binfo));
                    cursor = self.substitute(&body, &Expr::fvar(id))?;
                }
                for _ in 0..num_ihs {
                    let ExprNode::Lam { body: ih_body, .. } = cursor.node() else {
                        return Ok(None);
                    };
                    if ih_body.has_loose_bvar(0) {
                        return Ok(None);
                    }
                    let ih_body = ih_body.clone();
                    cursor = self.substitute(&ih_body, &Expr::sort(Level::zero()))?;
                }
                let ExprNode::Lam {
                    body: else_body, ..
                } = cursor.node()
                else {
                    return Ok(None);
                };
                let mut minor_body = self.substitute(else_body, else_minor)?;
                minor_body = self.head_beta(minor_body)?;
                if let ExprNode::FVar { id: major_id } = major.node() {
                    let mut ctor_val = Expr::const_(ctor_name.clone(), family_levels.clone());
                    for param in params {
                        ctor_val = Expr::app(ctor_val, param.clone());
                    }
                    for (fid, _, _, _) in &binders {
                        ctor_val = Expr::app(ctor_val, Expr::fvar(fid.clone()));
                    }
                    minor_body = replace_fvar(&minor_body, major_id, &ctor_val)?;
                }
                for (fid, bname, bty, binfo) in binders.into_iter().rev() {
                    minor_body = Expr::lam(
                        bname,
                        bty,
                        minor_body
                            .abstract_fvar(&fid, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        binfo,
                    );
                }
                Ok(Some(minor_body))
            })();
            self.txn.lctx.truncate(checkpoint);
            let Some(minor) = built_minor? else {
                return Ok(None);
            };
            cases_args.push(minor);
        }
        Ok(Some(
            cases_args
                .into_iter()
                .fold(Expr::const_(cases_on, levels.to_vec()), Expr::app),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn transform_dite_then(
        &mut self,
        then_fn: &Expr,
        plan: &DeclaredMatcherPlan,
        alt_markers: &[FVarId],
        opened: &[OpenedAlt],
        branch_terms: &[Expr],
        neg_hyps: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        if let ExprNode::MData { data, expr } = then_fn.node() {
            let inner = self.transform_dite_then(
                expr,
                plan,
                alt_markers,
                opened,
                branch_terms,
                neg_hyps,
                level_params,
                depth,
            )?;
            return Ok(Expr::mdata(data.clone(), inner));
        }
        let (head, args) = spine(then_fn);
        if matches!(head.node(), ExprNode::Const { name, .. } if *name == super::name(&["Eq", "ndrec_symm"]))
            && args.len() == 5
        {
            let new_inner = self.instantiate_splitter_tree(
                &args[3],
                plan,
                alt_markers,
                opened,
                branch_terms,
                neg_hyps,
                level_params,
                depth,
            )?;
            let mut new_args = args;
            new_args[3] = new_inner;
            return Ok(new_args.into_iter().fold(head, Expr::app));
        }
        if let ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = then_fn.node()
        {
            let (binder_name, binder_type, body, binder_info) = (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                *binder_info,
            );
            let checkpoint = self.txn.lctx.len();
            let transformed = (|| {
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    binder_info,
                );
                let opened_body = self.substitute(&body, &Expr::fvar(id.clone()))?;
                let inner = self.instantiate_splitter_tree(
                    &opened_body,
                    plan,
                    alt_markers,
                    opened,
                    branch_terms,
                    neg_hyps,
                    level_params,
                    depth,
                )?;
                Ok(Expr::lam(
                    binder_name,
                    binder_type,
                    inner.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                    binder_info,
                ))
            })();
            self.txn.lctx.truncate(checkpoint);
            return transformed;
        }
        Err(unsupported())
    }

    /// Prove a leaf's instantiated overlap hypothesis `∀ ys, e_1 = p_1 → ... → e_t = p_t → False`
    /// by finding a constructor clash (possibly beneath matching outer constructors via
    /// `constructor_injection_evidence`) or a contradiction with an ambient `dite` else-branch
    /// hypothesis `h_ne : ¬(x = v)`.
    fn prove_overlap_hypothesis(
        &mut self,
        prop: &Expr,
        neg_hyps: &[FVarId],
        level_params: &[Name],
    ) -> Result<Expr, NatDefinitionElabError> {
        let checkpoint = self.txn.lctx.len();
        let result = (|| {
            let mut cursor = prop.clone();
            let mut binders = Vec::new();
            while let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = cursor.node()
            {
                let (binder_name, binder_type, body, binder_info) = (
                    binder_name.clone(),
                    binder_type.clone(),
                    body.clone(),
                    *binder_info,
                );
                self.tick()?;
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    binder_info,
                );
                binders.push((id.clone(), binder_name, binder_type, binder_info));
                cursor = self.substitute(&body, &Expr::fvar(id))?;
            }
            let mut contradiction = None;
            for (id, _, binder_type, _) in &binders {
                let ev = Typed {
                    value: Expr::fvar(id.clone()),
                    type_: binder_type.clone(),
                };
                if let Some(proof) =
                    self.refute_constructor_equality(&ev, neg_hyps, level_params, 0)?
                {
                    contradiction = Some(proof);
                    break;
                }
            }
            let mut body = contradiction.ok_or_else(unsupported)?;
            for (id, binder_name, binder_type, binder_info) in binders.into_iter().rev() {
                body = Expr::lam(
                    binder_name,
                    binder_type,
                    body.abstract_fvar(&id, 0).map_err(|_| unsupported())?,
                    binder_info,
                );
            }
            Ok(body)
        })();
        self.txn.lctx.truncate(checkpoint);
        result
    }

    fn refute_with_neg_hyps(
        &mut self,
        evidence: &Typed,
        neg_hyps: &[FVarId],
        level_params: &[Name],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if neg_hyps.is_empty() {
            return Ok(None);
        }
        let eq_name = super::name(&["Eq"]);
        let not_name = super::name(&["Not"]);
        let false_name = super::name(&["False"]);
        for neg_id in neg_hyps {
            let Some(neg_decl) = self.txn.lctx.find(neg_id).cloned() else {
                continue;
            };
            let negated = {
                let (head, args) = spine(&neg_decl.type_);
                match (head.node(), args.as_slice()) {
                    (ExprNode::Const { name, .. }, [inner]) if *name == not_name => inner.clone(),
                    _ => match neg_decl.type_.node() {
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } if matches!(body.node(), ExprNode::Const { name, .. } if *name == false_name) => {
                            binder_type.clone()
                        }
                        _ => continue,
                    },
                }
            };
            if self.closed_defeq(&negated, &evidence.type_, level_params)? {
                return Ok(Some(Expr::app(
                    Expr::fvar(neg_id.clone()),
                    evidence.value.clone(),
                )));
            }
            let (ev_head, ev_args) = spine(&evidence.type_);
            let (neg_head, neg_args) = spine(&negated);
            if let (
                (
                    ExprNode::Const {
                        name: ev_name,
                        levels: ev_levels,
                    },
                    [ev_ty, ev_lhs, ev_rhs],
                ),
                (ExprNode::Const { name: neg_name, .. }, [_, neg_lhs, neg_rhs]),
            ) = (
                (ev_head.node(), ev_args.as_slice()),
                (neg_head.node(), neg_args.as_slice()),
            ) && *ev_name == eq_name
                && *neg_name == eq_name
                && ev_levels.len() == 1
                && self.closed_defeq(ev_lhs, neg_rhs, level_params)?
                && self.closed_defeq(ev_rhs, neg_lhs, level_params)?
            {
                let u = ev_levels[0].clone();
                let z = FVarId(self.fresh_name()?);
                let eq_z = apps(
                    constant("Eq", vec![u.clone()]),
                    [ev_ty.clone(), Expr::fvar(z.clone()), ev_lhs.clone()],
                );
                let eq_lhs_z = apps(
                    constant("Eq", vec![u.clone()]),
                    [ev_ty.clone(), ev_lhs.clone(), Expr::fvar(z.clone())],
                );
                let symm_motive = Expr::lam(
                    super::name(&["z"]),
                    ev_ty.clone(),
                    Expr::lam(
                        Name::anonymous(),
                        eq_lhs_z.abstract_fvar(&z, 0).map_err(|_| unsupported())?,
                        eq_z.abstract_fvar(&z, 1).map_err(|_| unsupported())?,
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                );
                let eq_symm = apps(
                    constant("Eq.rec", vec![Level::zero(), u.clone()]),
                    [
                        ev_ty.clone(),
                        ev_lhs.clone(),
                        symm_motive,
                        apps(
                            constant("Eq.refl", vec![u]),
                            [ev_ty.clone(), ev_lhs.clone()],
                        ),
                        ev_rhs.clone(),
                        evidence.value.clone(),
                    ],
                );
                return Ok(Some(Expr::app(Expr::fvar(neg_id.clone()), eq_symm)));
            }
        }
        Ok(None)
    }

    fn refute_constructor_equality(
        &mut self,
        evidence: &Typed,
        neg_hyps: &[FVarId],
        level_params: &[Name],
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if depth >= MAX_REFUTE_DEPTH {
            return Ok(None);
        }
        if let Some(clash) = self.constructor_clash_evidence(evidence)? {
            return Ok(Some(clash.value));
        }
        if let Some(proof) = self.refute_with_neg_hyps(evidence, neg_hyps, level_params)? {
            return Ok(Some(proof));
        }
        let type_ = self.whnf(&evidence.type_)?;
        let (head, args) = spine(&type_);
        let (ExprNode::Const { name, .. }, [alpha, lhs, rhs]) = (head.node(), args.as_slice())
        else {
            return Ok(None);
        };
        if *name != super::name(&["Eq"]) {
            return Ok(None);
        }
        let alpha = self.whnf(alpha)?;
        let lhs = self.whnf(lhs)?;
        let rhs = self.whnf(rhs)?;
        let num_fields = {
            let (lhead, _) = spine(&lhs);
            let (rhead, _) = spine(&rhs);
            match (lhead.node(), rhead.node()) {
                (ExprNode::Const { name: lname, .. }, ExprNode::Const { name: rname, .. })
                    if lname == rname =>
                {
                    match self.txn.env.find(lname) {
                        Some(ConstantInfo::Ctor(ctor)) => ctor.num_fields as usize,
                        _ => return Ok(None),
                    }
                }
                _ if matches!(alpha.node(), ExprNode::Const { name, .. } if name == &super::name(&["Nat"])) =>
                {
                    // `Nat` literals such as `1` are `Nat.succ`-headed under `equality_constructor`.
                    1
                }
                _ => return Ok(None),
            }
        };
        for field_idx in 0..num_fields {
            if let Some(field_ev) = self.constructor_injection_evidence(evidence, field_idx)?
                && let Some(proof) =
                    self.refute_constructor_equality(&field_ev, neg_hyps, level_params, depth + 1)?
            {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }
}

pub(in crate::source::tactics) struct PropTransport {
    target_level: Level,
    m_level: Level,
    m_type: Expr,
    rhs: Expr,
    rw_motive: Expr,
    m_app: Expr,
    eq_symm: Expr,
}

impl PropTransport {
    pub(in crate::source::tactics) fn apply(self, body: Expr) -> Expr {
        apps(
            constant("Eq.rec", vec![self.target_level, self.m_level]),
            [
                self.m_type,
                self.rhs,
                self.rw_motive,
                body,
                self.m_app,
                self.eq_symm,
            ],
        )
    }
}

pub(in crate::source::tactics) struct FunIndOpenedAlt {
    pub(in crate::source::tactics) fields: Vec<LocalDecl>,
    pub(in crate::source::tactics) patterns: Vec<Expr>,
    pub(in crate::source::tactics) overlap_props: Vec<Expr>,
    pub(in crate::source::tactics) has_unit_thunk: bool,
}

pub(in crate::source::tactics) struct FunIndMatcherPlan {
    plan: DeclaredMatcherPlan,
    splitter_levels: Vec<Level>,
    opened: Vec<OpenedAlt>,
    pub(in crate::source::tactics) level_params: Vec<Name>,
    pub(in crate::source::tactics) discrs: Vec<Typed>,
    pub(in crate::source::tactics) motive_names: Vec<Name>,
    pub(in crate::source::tactics) alts: Vec<Expr>,
    pub(in crate::source::tactics) remaining: Vec<Expr>,
    pub(in crate::source::tactics) opened_alts: Vec<FunIndOpenedAlt>,
}

impl Context {
    /// Inspect a declared matcher application (`f.match_<n> params motive discrs alts remaining...`)
    /// for `fun_induction` / `fun_cases` principle derivation, opening all alternatives
    /// and overlap hypotheses with `Prop`-eliminating splitter levels.
    pub(in crate::source::tactics) fn fun_ind_prepare_matcher(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<FunIndMatcherPlan>, NatDefinitionElabError> {
        let (head, arguments) = spine(expr);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(row) = journal::find(&self.txn.env, name)? else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(matcher)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if matcher.safety != DefinitionSafety::Safe
            || levels.len() != matcher.base.level_params.len()
            || arguments.len() < row.arity()
            || row.num_discrs == 0
            || row.alt_fields.is_empty()
        {
            return Ok(None);
        }
        let params = arguments[..row.num_params].to_vec();
        let prefix = arguments[..row.num_params + 1]
            .iter()
            .cloned()
            .fold(head.clone(), Expr::app);
        let mut discriminants = Vec::with_capacity(row.num_discrs);
        for r in 0..row.num_discrs {
            self.tick()?;
            let discr = self.instantiate(&arguments[row.num_params + 1 + r])?;
            let Some(type_) = self.known_type(&discr)? else {
                return Ok(None);
            };
            discriminants.push(Typed {
                value: discr,
                type_,
            });
        }
        let mut cursor =
            self.instantiate_params(&matcher.base.type_, &matcher.base.level_params, levels)?;
        for param in &params {
            let ExprNode::ForallE { body, .. } = cursor.node() else {
                return Ok(None);
            };
            cursor = self.substitute(body, param)?;
        }
        let (motive_type, after_motive) = match cursor.node() {
            ExprNode::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => return Ok(None),
        };
        let mut motive_names = Vec::with_capacity(row.num_discrs);
        let mut mt_cursor = motive_type;
        for _ in 0..row.num_discrs {
            let ExprNode::ForallE {
                binder_name, body, ..
            } = mt_cursor.node()
            else {
                return Ok(None);
            };
            motive_names.push(if binder_name.is_anonymous() {
                super::name(&["x"])
            } else {
                binder_name.clone()
            });
            mt_cursor = body.clone();
        }
        cursor = self.substitute(&after_motive, &arguments[row.num_params])?;
        for discr in &discriminants {
            let ExprNode::ForallE { body, .. } = cursor.node() else {
                return Ok(None);
            };
            cursor = self.substitute(body, &discr.value)?;
        }
        let alt_offset = row.num_params + 1 + row.num_discrs;
        let mut alt_binder_names = Vec::with_capacity(row.alt_fields.len());
        for (index, &field_count) in row.alt_fields.iter().enumerate() {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
            else {
                return Ok(None);
            };
            let mut alt_type = binder_type.clone();
            cursor = self.substitute(body, &arguments[alt_offset + index])?;
            let mut fallback = Vec::with_capacity(field_count);
            for _ in 0..field_count {
                let ExprNode::ForallE {
                    binder_name,
                    body: inner,
                    ..
                } = alt_type.node()
                else {
                    return Ok(None);
                };
                fallback.push(if binder_name.is_anonymous() {
                    super::name(&["x"])
                } else {
                    binder_name.clone()
                });
                alt_type = inner.clone();
            }
            alt_binder_names.push(alt_lambda_names(
                &arguments[alt_offset + index],
                &fallback,
                field_count,
            ));
        }
        let plan = DeclaredMatcherPlan {
            matcher,
            row,
            levels: levels.clone(),
            params: params.clone(),
            prefix,
            discriminants: discriminants.clone(),
            motive_names: motive_names.clone(),
            alt_binder_names,
        };
        let mut splitter_levels = plan.levels.clone();
        if let Some(pos) = plan.row.u_elim_pos {
            splitter_levels[pos] = Level::zero();
        }
        let checkpoint = self.txn.lctx.len();
        let mut temp_vars: Vec<DiscrVar> = Vec::with_capacity(plan.row.num_discrs);
        for r in 0..plan.row.num_discrs {
            let id = FVarId(self.fresh_name()?);
            let mut ty = discriminants[r].type_.clone();
            for prev in 0..r {
                if let ExprNode::FVar { id: prev_id } = discriminants[prev].value.node() {
                    ty = replace_fvar(&ty, prev_id, &Expr::fvar(temp_vars[prev].local.id.clone()))?;
                }
            }
            self.txn.lctx.add_param(
                id.clone(),
                motive_names[r].clone(),
                ty.clone(),
                BinderInfo::Default,
            );
            let local = self.txn.lctx.find(&id).expect("temp discr").clone();
            temp_vars.push(DiscrVar {
                local,
                from_local: false,
            });
        }
        let level_params = self.level_params.clone();
        let opened_result = self.open_declared_matcher_alternatives(
            &plan,
            &splitter_levels,
            &temp_vars,
            &level_params,
        );
        self.txn.lctx.truncate(checkpoint);
        let opened = opened_result?;
        let opened_alts = opened
            .iter()
            .map(|alt| FunIndOpenedAlt {
                fields: alt.fields.clone(),
                patterns: alt.patterns.clone(),
                overlap_props: alt.overlap_props.clone(),
                has_unit_thunk: alt.has_unit_thunk,
            })
            .collect();
        let alts = arguments[alt_offset..plan.row.arity()].to_vec();
        let remaining = arguments[plan.row.arity()..].to_vec();
        Ok(Some(FunIndMatcherPlan {
            plan,
            splitter_levels,
            opened,
            level_params,
            discrs: discriminants,
            motive_names,
            alts,
            remaining,
            opened_alts,
        }))
    }

    /// Reduce occurrences of `plan`'s matcher in `target` for alternative `alt_index`
    /// (defeq + propositional via `prove_match_equation` when overlapping).
    pub(in crate::source::tactics) fn fun_ind_reduce_matcher_branch(
        &mut self,
        target: &Expr,
        plan: &FunIndMatcherPlan,
        alt_index: usize,
        overlap_ids: &[FVarId],
    ) -> Result<(Expr, Vec<PropTransport>), NatDefinitionElabError> {
        self.split_reduce_declared_matcher_branch(
            target,
            &plan.plan,
            alt_index,
            &plan.opened[alt_index].fields,
            &plan.opened[alt_index].patterns,
            overlap_ids,
            &plan.level_params,
        )
    }

    /// Synthesize the checked splitter proof term closing a functional-induction
    /// matcher split (`plan`) with the given `Prop` motive, discriminants, and branch terms.
    pub(in crate::source::tactics) fn fun_ind_synthesize_matcher_proof(
        &mut self,
        plan: &FunIndMatcherPlan,
        motive: &Expr,
        discr_exprs: &[Expr],
        branch_terms: &[Expr],
    ) -> Result<Expr, NatDefinitionElabError> {
        self.synthesize_declared_matcher_proof(
            &plan.plan,
            &plan.splitter_levels,
            motive,
            discr_exprs,
            &plan.opened,
            branch_terms,
            &plan.level_params,
        )
    }
}
