//! Conditional assignment checking for native unification.
//!
//! An assignment may mention unsolved metavariables. Instead of treating those
//! holes as constants or declaring them solved, build a universally quantified
//! typing obligation over their declared types. The ordinary kernel checks that
//! obligation. Locals and residual holes share a dependency graph: a type hole
//! may precede a local whose type mentions it, while a residual value may itself
//! depend on earlier locals. Scope compatibility includes the residual's entire
//! declared context, not just the free variables visible in its type.

pub(super) mod closure;

use super::{
    Engine, Equation, UnificationDeferred, UnificationError, ValidationTarget, same_terms,
};
use crate::lctx::{LocalContext, LocalDecl};
use crate::mvar::{AssignmentJustification, MetavarDecl, MetavarKind, MetavarStore};
use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, MVarId};
use fln_core::name::Name;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Binding {
    Local(FVarId),
    Residual(MVarId),
}

struct PreparedBinding {
    binding: Binding,
    user_name: Name,
    domain: Expr,
    value: Option<Expr>,
    style: BinderInfo,
}

enum Task {
    Enter(Binding),
    Exit(PreparedBinding),
}

type PreparedValue = (Expr, Expr, Vec<MVarId>);

fn name_order(left: &Name, right: &Name) -> Ordering {
    if left == right {
        Ordering::Equal
    } else if left.lt(right) {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

fn binding_order(left: &Binding, right: &Binding) -> Ordering {
    match (left, right) {
        (Binding::Local(a), Binding::Local(b)) => name_order(&a.0, &b.0),
        (Binding::Residual(a), Binding::Residual(b)) => name_order(&a.0, &b.0),
        (Binding::Local(_), Binding::Residual(_)) => Ordering::Less,
        (Binding::Residual(_), Binding::Local(_)) => Ordering::Greater,
    }
}

fn binding_order_in_context(
    left: &Binding,
    right: &Binding,
    local_positions: &HashMap<FVarId, usize>,
) -> Ordering {
    match (left, right) {
        (Binding::Local(a), Binding::Local(b)) => local_positions
            .get(a)
            .cmp(&local_positions.get(b))
            .then_with(|| name_order(&a.0, &b.0)),
        (Binding::Residual(a), Binding::Residual(b)) => name_order(&a.0, &b.0),
        (Binding::Local(_), Binding::Residual(_)) => Ordering::Less,
        (Binding::Residual(_), Binding::Local(_)) => Ordering::Greater,
    }
}

struct PlannedRestriction {
    old_id: MVarId,
    declaration: MetavarDecl,
    restricted_lctx: LocalContext,
    lifted: Vec<LocalDecl>,
    new_depth: u32,
}

fn lctx_is_subprefix(
    sub: &LocalContext,
    sup: &LocalContext,
    meter: &mut super::Meter<'_>,
) -> Result<bool, UnificationError> {
    if sub.len() > sup.len() {
        return Ok(false);
    }
    for (left, right) in sub.decls().iter().zip(sup.decls()) {
        meter.node()?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn common_lctx_prefix(
    left: &LocalContext,
    right: &LocalContext,
    meter: &mut super::Meter<'_>,
) -> Result<LocalContext, UnificationError> {
    let mut common = LocalContext::new();
    for (a, b) in left.decls().iter().zip(right.decls()) {
        meter.node()?;
        if a != b {
            break;
        }
        if let Some(value) = &a.value {
            common.add_let(
                a.id.clone(),
                a.user_name.clone(),
                a.type_.clone(),
                value.clone(),
            );
        } else {
            common.add_param(
                a.id.clone(),
                a.user_name.clone(),
                a.type_.clone(),
                a.binder_info,
            );
        }
    }
    Ok(common)
}

pub(super) struct PreparedValueCheck {
    pub value: PreparedValue,
    /// A `let` local stands here without its value, so a refusal need not be one of the term.
    pub hides_value: bool,
    pub reused: usize,
    pub verified_mask: Vec<bool>,
    pub arrow_formed_locals: HashSet<usize>,
    pub telescope: LocalContext,
}

impl Engine<'_> {
    /// Narrow out-of-scope natural residual metavariables blocking an otherwise
    /// valid pattern assignment (mirroring Lean 4's `CheckAssignment.checkMVar`,
    /// `Lean/Meta/ExprDefEq.lean:1070-1103`). Only runs at the fixed point after
    /// ordinary orientations, pending synthesis, pruning, first-order and head
    /// recovery have all had first choice.
    pub(super) fn restrict_pattern_residuals(
        &mut self,
        (left, right, locals): &Equation,
    ) -> Result<bool, UnificationError> {
        let left = self.instantiate(left)?;
        let right = self.instantiate(right)?;
        for (lhs, rhs) in [(&left, &right), (&right, &left)] {
            if self.try_restrict_pattern_side(lhs, rhs, locals)? {
                return Ok(true);
            }
        }
        let reduced_left = self.whnf_for_comparison(&left, locals)?;
        let reduced_right = self.whnf_for_comparison(&right, locals)?;
        if same_terms(&left, &reduced_left, &mut self.meter)?
            && same_terms(&right, &reduced_right, &mut self.meter)?
        {
            return Ok(false);
        }
        for (lhs, rhs) in [
            (&reduced_left, &reduced_right),
            (&reduced_right, &reduced_left),
        ] {
            if self.try_restrict_pattern_side(lhs, rhs, locals)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn try_restrict_pattern_side(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let candidate = match self.build_pattern_candidate(lhs, rhs, locals) {
            Ok(Some(candidate)) => candidate,
            Ok(None) | Err(UnificationError::Deferred(_)) => return Ok(false),
            Err(error) => return Err(error),
        };
        if !candidate.value.has_expr_mvar() {
            return Ok(false);
        }
        match self.assignment_residual_scope(
            &candidate.id,
            &candidate.value,
            &candidate.declaration.lctx,
            candidate.declaration.depth,
        ) {
            Err(UnificationError::Deferred(UnificationDeferred::EscapingLocal(_))) => {}
            Ok(()) | Err(UnificationError::Deferred(_)) => return Ok(false),
            Err(error) => return Err(error),
        }
        let pattern_binders: HashSet<FVarId> = candidate.binders.into_iter().collect();
        let mut visiting = HashSet::new();
        let mut effective_scopes = HashMap::new();
        let mut effective_lifted = HashMap::new();
        let mut plan = Vec::new();
        if !self.collect_residual_restrictions(
            &candidate.value,
            &candidate.id,
            &candidate.declaration.lctx,
            candidate.declaration.depth,
            &pattern_binders,
            &pattern_binders,
            &mut visiting,
            &mut effective_scopes,
            &mut effective_lifted,
            &mut plan,
        )? || plan.is_empty()
        {
            return Ok(false);
        }
        if self.generation().saturating_add(plan.len()) > self.budget.max_assignments {
            return Err(UnificationError::AssignmentLimit {
                limit: self.budget.max_assignments,
            });
        }
        let mut reserved = self.reserved_metavariables()?;
        let mut ordinal = 0_u64;
        for step in plan {
            let new_id = loop {
                self.meter.node()?;
                let suffix = ordinal.to_string();
                let candidate_id = MVarId(Name::from_components([
                    "_fln_unify_restricted",
                    suffix.as_str(),
                ]));
                ordinal = ordinal
                    .checked_add(1)
                    .ok_or(UnificationError::ExpressionScope)?;
                if !self.work.mvars.mentions_id(&candidate_id)
                    && reserved.insert(candidate_id.clone())
                {
                    break candidate_id;
                }
            };
            let mut restricted_type = self.instantiate(&step.declaration.type_)?;
            for local in step.lifted.iter().rev() {
                let domain = self.instantiate(&local.type_)?;
                restricted_type = restricted_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| UnificationError::ExpressionScope)?;
                restricted_type = Expr::forall_e(
                    local.user_name.clone(),
                    domain,
                    restricted_type,
                    local.binder_info,
                );
            }
            let new_scope_args = if step.lifted.is_empty() {
                step.declaration.scope_args
            } else {
                Some(
                    step.declaration
                        .scope_args
                        .unwrap_or(0)
                        .checked_add(step.lifted.len())
                        .ok_or(UnificationError::ExpressionScope)?,
                )
            };
            self.work.mvars.declare_with_scope_args(
                new_id.clone(),
                step.declaration.user_name,
                restricted_type,
                step.restricted_lctx,
                MetavarKind::Natural,
                step.new_depth,
                step.declaration.origin,
                new_scope_args,
            );
            let mut replacement = Expr::mvar(new_id);
            for local in &step.lifted {
                replacement = Expr::app(replacement, Expr::fvar(local.id.clone()));
            }
            let awakened = self
                .work
                .assign_mvar(
                    step.old_id.clone(),
                    replacement,
                    AssignmentJustification::DirectDefEq,
                )
                .map_err(UnificationError::Metavariable)?;
            self.awakened.extend(awakened);
            self.assigned.push(step.old_id);
        }
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_residual_restrictions(
        &mut self,
        expr: &Expr,
        target: &MVarId,
        scope_limit: &LocalContext,
        depth_limit: u32,
        pattern_binders: &HashSet<FVarId>,
        available_lifted: &HashSet<FVarId>,
        visiting: &mut HashSet<MVarId>,
        effective_scopes: &mut HashMap<MVarId, LocalContext>,
        effective_lifted: &mut HashMap<MVarId, Vec<FVarId>>,
        plan: &mut Vec<PlannedRestriction>,
    ) -> Result<bool, UnificationError> {
        let expanded = self.instantiate(expr)?;
        if !expanded.has_expr_mvar() {
            return Ok(true);
        }
        let mut residuals: Vec<_> = self
            .work
            .mvars
            .collect_mvars(&expanded)
            .into_iter()
            .collect();
        residuals.sort_by(|a, b| name_order(&a.0, &b.0));
        for residual in residuals {
            self.meter.node()?;
            if &residual == target || visiting.contains(&residual) {
                return Ok(false);
            }
            if let Some(existing_scope) = effective_scopes.get(&residual).cloned() {
                if !lctx_is_subprefix(&existing_scope, scope_limit, &mut self.meter)? {
                    return Ok(false);
                }
                if let Some(lifted_ids) = effective_lifted.get(&residual)
                    && lifted_ids
                        .iter()
                        .any(|fv| !scope_limit.contains(fv) && !available_lifted.contains(fv))
                {
                    return Ok(false);
                }
                continue;
            }
            let Some(declaration) = self.work.mvars.get_decl(&residual).cloned() else {
                return Ok(false);
            };
            if declaration.depth > depth_limit || declaration.depth > self.budget.max_metavar_depth
            {
                return Ok(false);
            }
            if lctx_is_subprefix(&declaration.lctx, scope_limit, &mut self.meter)? {
                let next_depth = declaration.depth.min(depth_limit);
                let empty_lifted = HashSet::new();
                visiting.insert(residual.clone());
                let ok = self.collect_residual_restrictions(
                    &declaration.type_,
                    target,
                    &declaration.lctx,
                    next_depth,
                    pattern_binders,
                    &empty_lifted,
                    visiting,
                    effective_scopes,
                    effective_lifted,
                    plan,
                )?;
                visiting.remove(&residual);
                if !ok {
                    return Ok(false);
                }
                effective_scopes.insert(residual.clone(), declaration.lctx);
                effective_lifted.insert(residual, Vec::new());
                continue;
            }
            if declaration.kind != MetavarKind::Natural
                || declaration.delayed.is_some()
                || !self.work.mvars.assignment_permitted(&residual)
            {
                return Ok(false);
            }
            let restricted_lctx =
                common_lctx_prefix(scope_limit, &declaration.lctx, &mut self.meter)?;
            if restricted_lctx.len() >= declaration.lctx.len() {
                return Ok(false);
            }
            let decl_type = self.instantiate(&declaration.type_)?;
            if decl_type.has_loose_bvars() {
                return Ok(false);
            }
            let ends_in_sort = |mut expr: &Expr| {
                loop {
                    match expr.node() {
                        ExprNode::MData { expr: inner, .. } => expr = inner,
                        ExprNode::ForallE { body, .. } => expr = body,
                        ExprNode::Sort { .. } => return true,
                        _ => return false,
                    }
                }
            };
            let sort_is_never_zero = |mut expr: &Expr| {
                loop {
                    match expr.node() {
                        ExprNode::MData { expr: inner, .. } => expr = inner,
                        ExprNode::ForallE { body, .. } => expr = body,
                        ExprNode::Sort { level } => return level.is_never_zero(),
                        _ => return false,
                    }
                }
            };
            let decl_ends_in_sort = ends_in_sort(&decl_type);
            let decl_is_strict_type = decl_ends_in_sort && sort_is_never_zero(&decl_type);
            // Mirror Lean 4's `CheckAssignment.checkMVar` + `elimMVarDeps`
            // (`Lean/Meta/ExprDefEq.lean:1085-1103`): for value pattern binders
            // whose lifted target may inhabit `Prop` / `Sort ?u` or a term type
            // (e.g. `o = some a` in nested dependent `funext`), lambda-lift the
            // binder as an explicit Pi parameter (`?m := ?m_lifted a₁ ... aₖ`).
            // For strictly non-`Prop` `Type u` holes (`Sort (Succ _)`) over a
            // non-`Sort` value binder (e.g. auto-bound `o : Option (Option ?α)`),
            // drop the binder rather than lifting to avoid introducing circular
            // self-dependencies into `o`/`f`'s own types.
            let new_depth = declaration.depth.min(depth_limit);
            let mut lifted: Vec<LocalDecl> = Vec::new();
            let mut lifted_set: HashSet<FVarId> = HashSet::new();
            for dropped in &declaration.lctx.decls()[restricted_lctx.len()..] {
                self.meter.node()?;
                if pattern_binders.contains(&dropped.id) {
                    let dropped_ty = self.instantiate(&dropped.type_)?;
                    if dropped_ty.has_loose_bvars() || ends_in_sort(&dropped_ty) {
                        return Ok(false);
                    }
                    if decl_is_strict_type {
                        continue;
                    }
                    if !available_lifted.contains(&dropped.id)
                        || dropped.value.is_some()
                        || declaration.instance_typed
                    {
                        return Ok(false);
                    }
                    let dropped_free = self.scan(&dropped_ty)?.fvars;
                    if dropped_free
                        .iter()
                        .any(|fv| !restricted_lctx.contains(fv) && !lifted_set.contains(fv))
                    {
                        return Ok(false);
                    }
                    visiting.insert(residual.clone());
                    let ok = self.collect_residual_restrictions(
                        &dropped_ty,
                        target,
                        &restricted_lctx,
                        new_depth,
                        pattern_binders,
                        &lifted_set,
                        visiting,
                        effective_scopes,
                        effective_lifted,
                        plan,
                    )?;
                    visiting.remove(&residual);
                    if !ok {
                        return Ok(false);
                    }
                    lifted_set.insert(dropped.id.clone());
                    lifted.push(LocalDecl {
                        type_: dropped_ty,
                        value: None,
                        ..dropped.clone()
                    });
                }
            }
            let free = self.scan(&decl_type)?.fvars;
            if free
                .iter()
                .any(|local| !restricted_lctx.contains(local) && !lifted_set.contains(local))
            {
                return Ok(false);
            }
            visiting.insert(residual.clone());
            let ok = self.collect_residual_restrictions(
                &decl_type,
                target,
                &restricted_lctx,
                new_depth,
                pattern_binders,
                &lifted_set,
                visiting,
                effective_scopes,
                effective_lifted,
                plan,
            )?;
            visiting.remove(&residual);
            if !ok {
                return Ok(false);
            }
            let lifted_ids: Vec<FVarId> = lifted.iter().map(|d| d.id.clone()).collect();
            effective_scopes.insert(residual.clone(), restricted_lctx.clone());
            effective_lifted.insert(residual.clone(), lifted_ids);
            plan.push(PlannedRestriction {
                old_id: residual,
                declaration,
                restricted_lctx,
                lifted,
                new_depth,
            });
        }
        Ok(true)
    }

    pub(super) fn index_local_context<'a>(
        &mut self,
        locals: &'a LocalContext,
    ) -> Result<&'a HashMap<FVarId, usize>, UnificationError> {
        self.meter.tick()?;
        locals.unique_positions().ok_or(UnificationError::Deferred(
            UnificationDeferred::InvalidLocalContext,
        ))
    }

    /// Check latent scope before choosing an assignment orientation. A residual
    /// can capture a private local even when its type contains no free variable.
    /// Use the same binding dependency walk as conditional K1 validation, but do
    /// not assign, quantify or check anything here. A refusal lets the ordinary
    /// worklist try the reverse orientation or retry after the residual resolves.
    pub(super) fn assignment_residual_scope(
        &mut self,
        target: &MVarId,
        value: &Expr,
        allowed: &LocalContext,
        target_depth: u32,
    ) -> Result<(), UnificationError> {
        if !value.has_expr_mvar() {
            return Ok(());
        }
        let mut pending = self.binding_reads(value)?;
        // Preserve the store's existing occurs-check policy. This preflight is
        // an orientation hint, not an alternative occurs check or cycle solver.
        if pending.contains(&Binding::Residual(target.clone())) {
            return Ok(());
        }
        let local_positions = self.index_local_context(allowed)?;
        let mut seen = HashSet::new();
        let validation_target = ValidationTarget::Assignment(target.clone());
        while let Some(binding) = pending.pop() {
            self.meter.node()?;
            if !seen.insert(binding.clone()) || binding == Binding::Residual(target.clone()) {
                continue;
            }
            let (_, dependencies) = self.prepare_binding(
                binding,
                &validation_target,
                allowed,
                local_positions,
                target_depth,
            )?;
            pending.extend(dependencies);
        }
        Ok(())
    }

    fn validation_instantiate(
        &mut self,
        expr: &Expr,
        store: &MetavarStore,
    ) -> Result<Expr, UnificationError> {
        // No substitution can affect a ground field. The dependency walk and
        // final closure checks still visit its free variables and parameters.
        if !expr.has_expr_mvar() && !expr.has_level_mvar() {
            self.meter.tick()?;
            return Ok(expr.clone());
        }
        self.scan(expr)?;
        let expanded = store.instantiate(expr);
        self.scan(&expanded)?;
        let remaining = self
            .budget
            .max_visited_nodes
            .saturating_sub(self.meter.nodes);
        let result = self
            .work
            .universes
            .instantiate_expr_with_limit(&expanded, remaining)
            .map_err(UnificationError::Universe)?;
        self.scan(&result)?;
        Ok(result)
    }

    fn binding_reads(&mut self, expr: &Expr) -> Result<Vec<Binding>, UnificationError> {
        let expanded = self.instantiate(expr)?;
        let facts = self.scan(&expanded)?;
        let mut reads: Vec<_> = facts.fvars.into_iter().map(Binding::Local).collect();
        if expanded.has_expr_mvar() {
            reads.extend(
                self.work
                    .mvars
                    .collect_mvars(&expanded)
                    .into_iter()
                    .map(Binding::Residual),
            );
        }
        reads.sort_by(binding_order);
        reads.dedup();
        Ok(reads)
    }

    fn prepare_binding(
        &mut self,
        binding: Binding,
        target: &ValidationTarget,
        allowed: &LocalContext,
        local_positions: &HashMap<FVarId, usize>,
        target_depth: u32,
    ) -> Result<(PreparedBinding, Vec<Binding>), UnificationError> {
        self.meter.tick()?;
        let (mut prepared, mut dependencies) = match &binding {
            Binding::Local(id) => {
                let Some(&position) = local_positions.get(id) else {
                    return Err(UnificationError::Deferred(target.escaping()));
                };
                let local = &allowed.decls()[position];
                (
                    PreparedBinding {
                        binding: binding.clone(),
                        user_name: local.user_name.clone(),
                        domain: local.type_.clone(),
                        value: local.value.clone(),
                        style: local.binder_info,
                    },
                    Vec::new(),
                )
            }
            Binding::Residual(id) => {
                let declaration = self.work.mvars.get_decl(id).cloned().ok_or_else(|| {
                    UnificationError::Deferred(UnificationDeferred::UnknownMetavariable(id.clone()))
                })?;
                if declaration.depth > target_depth
                    || declaration.depth > self.budget.max_metavar_depth
                {
                    return Err(UnificationError::Deferred(
                        UnificationDeferred::MetavariableDepth(id.clone()),
                    ));
                }
                let mut seen = HashSet::new();
                for local in declaration.lctx.decls() {
                    self.meter.tick()?;
                    let Some(&position) = local_positions.get(&local.id) else {
                        return Err(UnificationError::Deferred(target.escaping()));
                    };
                    let allowed_local = &allowed.decls()[position];
                    if !seen.insert(local.id.clone())
                        || allowed_local.type_ != local.type_
                        || allowed_local.value != local.value
                        || allowed_local.binder_info != local.binder_info
                    {
                        return Err(UnificationError::Deferred(target.escaping()));
                    }
                }
                (
                    PreparedBinding {
                        binding: binding.clone(),
                        user_name: declaration.user_name,
                        domain: declaration.type_,
                        value: None,
                        style: BinderInfo::Default,
                    },
                    Vec::new(),
                )
            }
        };
        dependencies.extend(self.binding_reads(&prepared.domain)?);
        if let Some(value) = &prepared.value {
            let reads = self.binding_reads(value)?;
            if self.waits_for_inner_scope(&reads, local_positions)? {
                prepared.value = None;
            } else {
                dependencies.extend(reads);
            }
        }
        dependencies.sort_by(|left, right| binding_order_in_context(left, right, local_positions));
        dependencies.dedup();
        Ok((prepared, dependencies))
    }

    /// Whether one of these holes belongs under a binder of the term it occurs in, as those of the
    /// `5 + 1` in `let r := match n with | _ => 5 + 1` do until the numerals get their type. No
    /// telescope over the outer locals can state such a value. What holds of a parameter in the
    /// place of that local holds of the local, so the check can go on without the value.
    fn waits_for_inner_scope(
        &mut self,
        reads: &[Binding],
        local_positions: &HashMap<FVarId, usize>,
    ) -> Result<bool, UnificationError> {
        for read in reads {
            let Binding::Residual(id) = read else {
                continue;
            };
            self.meter.tick()?;
            if self.work.mvars.get_decl(id).is_some_and(|hole| {
                hole.lctx
                    .decls()
                    .iter()
                    .any(|local| !local_positions.contains_key(&local.id))
            }) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// An unused parameter still has a type-formation obligation. For simple
    /// arrows over earlier sort-typed locals it follows from the checks of
    /// those locals and Pi formation alone. No bound variable, let value,
    /// constant, metavariable or application can be discharged this way.
    /// Cache successes only, in increasing prefix order over the live context.
    fn formed_by_arrows(
        &mut self,
        domain: &Expr,
        prefix: usize,
        locals: &LocalContext,
        positions: &HashMap<FVarId, usize>,
        formed: &mut HashSet<usize>,
    ) -> Result<bool, UnificationError> {
        let mut todo = vec![(domain, false)];
        while let Some((expr, visited)) = todo.pop() {
            self.meter.node()?;
            let key = expr.allocation_identity();
            if formed.contains(&key) {
                continue;
            }
            match expr.node() {
                ExprNode::FVar { id }
                    if positions.get(id).is_some_and(|&index| {
                        index < prefix
                            && matches!(locals.decls()[index].type_.node(), ExprNode::Sort { .. })
                    }) => {}
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    if !visited {
                        todo.extend([(expr, true), (body, false), (binder_type, false)]);
                        continue;
                    }
                }
                _ => return Ok(false),
            }
            formed.insert(key);
        }
        Ok(true)
    }

    /// Whether a local's type or value still has holes. What they become can be settled by
    /// an equation that is not solved yet: in `{x : Option {a // p a}}` the universe of `Option` is
    /// one less than `max 1 ?u`, so no choice of both holes for themselves makes it a type. A term
    /// that does not mention such a local does not depend on that, and the finished declaration
    /// states the local again.
    fn has_holes(&mut self, local: &LocalDecl) -> Result<bool, UnificationError> {
        for field in std::iter::once(&local.type_).chain(&local.value) {
            if field.has_expr_mvar() || field.has_level_mvar() {
                let field = self.instantiate(field)?;
                if field.has_expr_mvar() || field.has_level_mvar() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Shared closure construction for assignments and queued HasType rows.
    /// No artificial metavariable is declared to check a term's type: only the
    /// private validation copy replaces existing residuals with bound locals.
    pub(super) fn prepare_value_check(
        &mut self,
        target: &ValidationTarget,
        raw_value: &Expr,
        raw_type: &Expr,
        locals: &LocalContext,
        depth: u32,
    ) -> Result<PreparedValueCheck, UnificationError> {
        let mut roots = self.binding_reads(raw_value)?;
        roots.extend(self.binding_reads(raw_type)?);
        let local_positions = self.index_local_context(locals)?;
        // A captured context can be built by callers without type checking.
        // Validate even unused fields. Referenced locals always enter via the
        // dependency walk, regardless of how their type was formed.
        let (checked, verified_mask) = self.checked_locals_mask(locals)?;
        let mut arrow_formed_locals = HashSet::new();
        if checked < locals.len() {
            let mut formed = HashSet::new();
            for local in &locals.decls()[checked..] {
                if verified_mask[local.index] {
                    continue;
                }
                if !local.is_let()
                    && self.formed_by_arrows(
                        &local.type_,
                        local.index,
                        locals,
                        local_positions,
                        &mut formed,
                    )?
                {
                    arrow_formed_locals.insert(local.index);
                } else if !self.has_holes(local)? {
                    roots.push(Binding::Local(local.id.clone()));
                }
            }
        }
        roots.sort_by(|left, right| binding_order_in_context(left, right, local_positions));
        roots.dedup();
        let mut tasks: Vec<_> = roots.into_iter().rev().map(Task::Enter).collect();
        let mut visiting = HashSet::new();
        let mut finished = HashSet::new();
        let mut validation_store = self.work.mvars.clone_for_validation();
        let mut telescope = LocalContext::new();
        let mut residuals = Vec::new();
        let mut hides_value = false;
        while let Some(task) = tasks.pop() {
            self.meter.tick()?;
            match task {
                Task::Enter(binding) => {
                    if finished.contains(&binding) {
                        continue;
                    }
                    if !visiting.insert(binding.clone()) {
                        return Err(UnificationError::Deferred(target.unresolved()));
                    }
                    let (prepared, dependencies) =
                        self.prepare_binding(binding, target, locals, local_positions, depth)?;
                    hides_value |= prepared.value.is_none()
                        && matches!(&prepared.binding, Binding::Local(id)
                            if locals.find(id).is_some_and(|local| local.is_let()));
                    tasks.push(Task::Exit(prepared));
                    tasks.extend(dependencies.into_iter().rev().map(Task::Enter));
                }
                Task::Exit(prepared) => {
                    let domain =
                        self.validation_instantiate(&prepared.domain, &validation_store)?;
                    let value = prepared
                        .value
                        .as_ref()
                        .map(|value| self.validation_instantiate(value, &validation_store))
                        .transpose()?;
                    for expr in std::iter::once(&domain).chain(value.iter()) {
                        if expr.has_expr_mvar() || expr.has_loose_bvars() {
                            return Err(UnificationError::Deferred(target.unresolved()));
                        }
                        if self
                            .scan(expr)?
                            .fvars
                            .iter()
                            .any(|id| !telescope.contains(id))
                        {
                            return Err(UnificationError::Deferred(target.escaping()));
                        }
                    }
                    match &prepared.binding {
                        Binding::Local(id) => {
                            if let Some(value) = value {
                                telescope.add_let(id.clone(), prepared.user_name, domain, value);
                            } else {
                                telescope.add_param(
                                    id.clone(),
                                    prepared.user_name,
                                    domain,
                                    prepared.style,
                                );
                            }
                        }
                        Binding::Residual(id) => {
                            let fresh = self.fresh()?;
                            // A residual is represented by a universally bound
                            // local only in this validation copy. Opaque goals
                            // remain unassigned and opaque in the actual store.
                            validation_store
                                .assign(
                                    id.clone(),
                                    Expr::fvar(fresh.clone()),
                                    AssignmentJustification::UserGiven,
                                )
                                .map_err(UnificationError::Metavariable)?;
                            telescope.add_param(
                                fresh,
                                prepared.user_name,
                                domain,
                                BinderInfo::Default,
                            );
                            residuals.push(id.clone());
                        }
                    }
                    visiting.remove(&prepared.binding);
                    finished.insert(prepared.binding);
                }
            }
        }
        let value = self.validation_instantiate(raw_value, &validation_store)?;
        let type_ = self.validation_instantiate(raw_type, &validation_store)?;
        let (value, type_) = closure::close(value, type_, &telescope, &mut self.meter)?;
        Ok(PreparedValueCheck {
            value: (value, type_, residuals),
            hides_value,
            reused: checked,
            verified_mask,
            arrow_formed_locals,
            telescope,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::UnificationBudget;
    use super::*;
    use crate::mvar::MetavarKind;
    use crate::seed::bootstrap_nat_environment;
    use crate::txn::ElabTxn;
    use fln_core::expr::{Literal, NatLit};
    use fln_core::level::Level;
    use fln_core::options::KVMap;
    use fln_kernel::verdict::Budget;

    fn name(value: &str) -> Name {
        Name::from_components([value])
    }
    fn nat() -> Expr {
        Expr::const_(name("Nat"), Vec::new())
    }
    fn number(value: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(value)))
    }
    fn budget() -> UnificationBudget {
        UnificationBudget::new(Budget::for_stack_bytes(1024 * 1024))
    }
    fn transaction() -> ElabTxn {
        ElabTxn::new(
            bootstrap_nat_environment(budget().kernel).unwrap(),
            KVMap::new(),
            12,
        )
    }
    fn declare(txn: &mut ElabTxn, text: &str, type_: Expr, kind: MetavarKind) -> MVarId {
        let id = MVarId(name(text));
        txn.mvars.declare(
            id.clone(),
            id.0.clone(),
            type_,
            txn.lctx.clone(),
            kind,
            0,
            None,
        );
        id
    }
    fn local(txn: &mut ElabTxn, text: &str, type_: Expr) -> FVarId {
        let id = FVarId(name(text));
        txn.lctx
            .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        id
    }

    #[test]
    fn partial_alias_is_checked_but_its_residual_is_not_solved() {
        let mut txn = transaction();
        let a = declare(&mut txn, "a", nat(), MetavarKind::Natural);
        let b = declare(&mut txn, "b", nat(), MetavarKind::Natural);
        let before_lctx = txn.lctx.clone();
        let before_env = txn.env.clone();
        let report = txn
            .unify(&Expr::mvar(a.clone()), &Expr::mvar(b.clone()), budget())
            .unwrap();
        assert_eq!(report.residual_metavariables, vec![b.clone()]);
        assert_eq!(report.kernel_checks, 1, "one for each accepted assignment");
        assert_eq!(
            txn.mvars.get_assigned_expr(&a),
            Some(&Expr::mvar(b.clone()))
        );
        assert!(!txn.mvars.is_assigned(&b));
        assert_eq!(txn.lctx, before_lctx);
        assert_eq!(txn.env, before_env);
        txn.unify(&Expr::mvar(b), &number(7), budget()).unwrap();
        assert_eq!(txn.instantiate_expr(&Expr::mvar(a)).unwrap(), number(7));
    }

    #[test]
    fn dependent_residual_types_are_abstracted_before_their_values() {
        let mut txn = transaction();
        let t = declare(
            &mut txn,
            "type",
            Expr::sort(Level::one()),
            MetavarKind::Natural,
        );
        let b = declare(
            &mut txn,
            "value",
            Expr::mvar(t.clone()),
            MetavarKind::Natural,
        );
        let a = declare(
            &mut txn,
            "target",
            Expr::mvar(t.clone()),
            MetavarKind::Natural,
        );
        let report = txn
            .unify(&Expr::mvar(a), &Expr::mvar(b.clone()), budget())
            .unwrap();
        assert_eq!(report.residual_metavariables, vec![t.clone(), b.clone()]);
        assert!(!txn.mvars.is_assigned(&t));
        assert!(!txn.mvars.is_assigned(&b));
    }

    #[test]
    fn read_only_residuals_can_be_abstracted_without_becoming_assignable() {
        let mut txn = transaction();
        let outer = declare(
            &mut txn,
            "outer",
            Expr::sort(Level::one()),
            MetavarKind::Natural,
        );
        let value = local(&mut txn, "value", Expr::mvar(outer.clone()));
        txn.mvars.restrict_assignments_to_new();
        let fresh = declare(
            &mut txn,
            "fresh",
            Expr::mvar(outer.clone()),
            MetavarKind::Natural,
        );
        let before_lctx = txn.lctx.clone();
        let before_env = txn.env.clone();
        let report = txn
            .unify(
                &Expr::mvar(fresh.clone()),
                &Expr::fvar(value.clone()),
                budget(),
            )
            .unwrap();
        assert_eq!(report.residual_metavariables, vec![outer.clone()]);
        assert!(report.kernel_checks > 0);
        assert_eq!(
            txn.mvars.get_assigned_expr(&fresh),
            Some(&Expr::fvar(value))
        );
        assert!(!txn.mvars.is_assigned(&outer));
        assert!(!txn.mvars.assignment_permitted(&outer));
        assert!(txn.mvars.assignment_permitted(&fresh));
        assert_eq!(txn.lctx, before_lctx);
        assert_eq!(txn.env, before_env);

        // Closing the successful obligation cannot grant a subsequent real
        // unification permission to specialize the enclosing type hole.
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(outer.clone()), &nat(), budget()),
            Err(UnificationError::Deferred(UnificationDeferred::MetavariableDepth(id)))
                if id == outer
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn residual_and_local_binders_are_topologically_interleaved() {
        let mut txn = transaction();
        let t = declare(
            &mut txn,
            "type",
            Expr::sort(Level::one()),
            MetavarKind::Natural,
        );
        local(&mut txn, "x", Expr::mvar(t.clone()));
        let b = declare(&mut txn, "b", Expr::mvar(t.clone()), MetavarKind::Natural);
        let a = declare(&mut txn, "a", Expr::mvar(t.clone()), MetavarKind::Natural);
        let report = txn
            .unify(&Expr::mvar(a), &Expr::mvar(b.clone()), budget())
            .unwrap();
        assert_eq!(report.residual_metavariables, vec![t.clone(), b.clone()]);
        assert!(!txn.mvars.is_assigned(&b));
        assert!(!txn.mvars.is_assigned(&t));
        assert_eq!(txn.lctx.len(), 1);
    }

    #[test]
    fn residual_context_cannot_hide_a_newer_free_variable() {
        let mut txn = transaction();
        let a = declare(&mut txn, "older", nat(), MetavarKind::Natural);
        local(&mut txn, "later", nat());
        // A natural newer hole can safely be assigned to the older one. Keep
        // this negative cell nonassignable so it still exercises scope refusal,
        // not the formerly missing reverse-orientation capability.
        let b = declare(&mut txn, "newer", nat(), MetavarKind::SyntheticOpaque);
        let before_mvars = txn.mvars.clone();
        let before_queue = txn.constraints.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(a), &Expr::mvar(b), budget()),
            Err(UnificationError::Deferred(
                UnificationDeferred::EscapingLocal(_)
            ))
        ));
        assert_eq!(txn.mvars, before_mvars);
        assert_eq!(txn.constraints, before_queue);
    }

    /// `let r := match n with | _ => 5 + 1` before the numerals have a type: the holes of the arm
    /// have its variable in their context, and `r` is a local of everything after it.
    fn waiting_let(txn: &mut ElabTxn, type_: Expr) -> FVarId {
        let outer = txn.lctx.clone();
        local(txn, "arm", nat());
        let hole = declare(txn, "numeral", type_.clone(), MetavarKind::Synthetic);
        txn.lctx = outer;
        let id = FVarId(name("r"));
        let value = Expr::app(
            Expr::lam(name("_"), nat(), Expr::mvar(hole), BinderInfo::Default),
            number(0),
        );
        txn.lctx.add_let(id.clone(), id.0.clone(), type_, value);
        id
    }

    #[test]
    fn a_let_that_waits_for_holes_of_an_inner_scope_refuses_no_other_assignment() {
        let mut txn = transaction();
        let r = waiting_let(&mut txn, nat());
        let a = declare(&mut txn, "a", nat(), MetavarKind::Natural);
        txn.unify(&Expr::mvar(a.clone()), &number(3), budget())
            .unwrap();
        assert_eq!(txn.mvars.get_assigned_expr(&a), Some(&number(3)));
        // Its type is enough for a term that names it.
        let endo = Expr::forall_e(name("n"), nat(), nat(), BinderInfo::Default);
        let f = local(&mut txn, "f", endo);
        let b = declare(&mut txn, "b", nat(), MetavarKind::Natural);
        txn.unify(
            &Expr::mvar(b.clone()),
            &Expr::app(Expr::fvar(f), Expr::fvar(r)),
            budget(),
        )
        .unwrap();
        assert!(txn.mvars.is_assigned(&b));
    }

    #[test]
    fn a_term_that_needs_the_waiting_value_of_a_let_is_undecided_and_not_refused() {
        let mut txn = transaction();
        let r = waiting_let(&mut txn, Expr::sort(Level::one()));
        let a = declare(&mut txn, "a", Expr::fvar(r), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(a), &number(3), budget()),
            Err(UnificationError::Deferred(_))
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn opaque_residuals_remain_opaque_in_the_real_store() {
        let mut txn = transaction();
        let a = declare(&mut txn, "a", nat(), MetavarKind::Natural);
        let b = declare(&mut txn, "opaque", nat(), MetavarKind::SyntheticOpaque);
        let report = txn
            .unify(&Expr::mvar(a), &Expr::mvar(b.clone()), budget())
            .unwrap();
        assert_eq!(report.residual_metavariables, vec![b.clone()]);
        assert!(!txn.mvars.is_assigned(&b));
        assert_eq!(
            txn.mvars.get_decl(&b).unwrap().kind,
            MetavarKind::SyntheticOpaque
        );
    }

    #[test]
    fn a_failed_conditional_check_defers_instead_of_rejecting_an_unsolved_type() {
        let mut txn = transaction();
        let t = declare(
            &mut txn,
            "type",
            Expr::sort(Level::one()),
            MetavarKind::Natural,
        );
        // A literal would now infer t = Nat. An opaque residual value instead
        // still needs conditional validation; it cannot be retagged as Nat.
        let b = declare(
            &mut txn,
            "b",
            Expr::mvar(t.clone()),
            MetavarKind::SyntheticOpaque,
        );
        let a = declare(&mut txn, "a", nat(), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(a), &Expr::mvar(b), budget()),
            Err(UnificationError::Deferred(
                UnificationDeferred::UnresolvedAssignmentType(_)
            ))
        ));
        assert_eq!(txn.mvars, before);
        assert!(!txn.mvars.is_assigned(&t));
    }

    #[test]
    fn declaration_type_cycles_are_not_followed_forever() {
        let mut txn = transaction();
        let b = MVarId(name("b"));
        let c = MVarId(name("c"));
        txn.mvars.declare(
            b.clone(),
            b.0.clone(),
            Expr::mvar(c.clone()),
            txn.lctx.clone(),
            MetavarKind::Natural,
            0,
            None,
        );
        txn.mvars.declare(
            c.clone(),
            c.0.clone(),
            Expr::mvar(b.clone()),
            txn.lctx.clone(),
            MetavarKind::Natural,
            0,
            None,
        );
        let a = declare(&mut txn, "a", nat(), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(a), &Expr::mvar(b), budget()),
            Err(UnificationError::Deferred(
                UnificationDeferred::UnresolvedAssignmentType(_)
            ))
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn dependent_function_patterns_can_retain_a_typed_residual_body() {
        let mut txn = transaction();
        let b = declare(&mut txn, "body", nat(), MetavarKind::Natural);
        let f = declare(
            &mut txn,
            "function",
            Expr::forall_e(name("x"), nat(), nat(), BinderInfo::Default),
            MetavarKind::Natural,
        );
        let x = local(&mut txn, "x", nat());
        let lhs = Expr::app(Expr::mvar(f.clone()), Expr::fvar(x));
        let report = txn.unify(&lhs, &Expr::mvar(b.clone()), budget()).unwrap();
        assert_eq!(report.residual_metavariables, vec![b.clone()]);
        assert!(!txn.mvars.is_assigned(&b));
        let assignment = txn.mvars.get_assigned_expr(&f).unwrap();
        assert!(!assignment.has_fvar());
        assert!(assignment.has_expr_mvar());
    }

    #[test]
    fn natural_residual_with_extra_local_is_restricted_for_outer_pattern() {
        let mut txn = transaction();
        let type0 = Expr::sort(Level::one());
        let x = local(&mut txn, "x", nat());
        let wrap = local(
            &mut txn,
            "wrap",
            Expr::forall_e(name("_"), type0.clone(), type0.clone(), BinderInfo::Default),
        );
        let f = declare(
            &mut txn,
            "outer_fn",
            Expr::forall_e(name("_"), nat(), type0.clone(), BinderInfo::Default),
            MetavarKind::Natural,
        );
        txn.mvars.set_scope_args(&f, 1).unwrap();
        // Simulate a `let rec` binding in scope when a nested natural hole is created.
        local(&mut txn, "go", nat());
        let inner = declare(&mut txn, "inner", type0, MetavarKind::Natural);
        let lhs = Expr::app(Expr::mvar(f.clone()), Expr::fvar(x));
        let rhs = Expr::app(Expr::fvar(wrap), Expr::mvar(inner.clone()));
        let report = txn.unify(&lhs, &rhs, budget()).unwrap();
        assert!(txn.mvars.is_assigned(&f));
        assert!(txn.mvars.is_assigned(&inner));
        let restricted = txn.mvars.instantiate(&Expr::mvar(inner));
        let fln_core::expr::ExprNode::MVar { id: restricted_id } = restricted.node() else {
            panic!("expected restricted residual metavariable, got {restricted:?}");
        };
        let restricted_decl = txn.mvars.get_decl(restricted_id).unwrap();
        assert_eq!(restricted_decl.lctx.len(), 2);
        assert_eq!(report.residual_metavariables, vec![restricted_id.clone()]);
    }

    #[test]
    fn natural_residual_whose_type_depends_on_extra_local_still_defers() {
        let mut txn = transaction();
        let type0 = Expr::sort(Level::one());
        let x = local(&mut txn, "x", nat());
        let wrap = local(
            &mut txn,
            "wrap",
            Expr::forall_e(name("_"), type0.clone(), type0.clone(), BinderInfo::Default),
        );
        let f = declare(
            &mut txn,
            "outer_fn",
            Expr::forall_e(name("_"), nat(), type0.clone(), BinderInfo::Default),
            MetavarKind::Natural,
        );
        txn.mvars.set_scope_args(&f, 1).unwrap();
        let extra = local(&mut txn, "extra", nat());
        let dependent_type = Expr::app(
            Expr::lam(name("_"), nat(), type0, BinderInfo::Default),
            Expr::fvar(extra),
        );
        let inner = declare(&mut txn, "inner", dependent_type, MetavarKind::Natural);
        let before_mvars = txn.mvars.clone();
        let lhs = Expr::app(Expr::mvar(f), Expr::fvar(x));
        let rhs = Expr::app(Expr::fvar(wrap), Expr::mvar(inner));
        assert!(matches!(
            txn.unify(&lhs, &rhs, budget()),
            Err(UnificationError::Deferred(
                UnificationDeferred::EscapingLocal(_)
            ))
        ));
        assert_eq!(txn.mvars, before_mvars);
    }

    #[test]
    fn opaque_residual_inside_constructor_is_not_restricted() {
        let mut txn = transaction();
        let type0 = Expr::sort(Level::one());
        let x = local(&mut txn, "x", nat());
        let wrap = local(
            &mut txn,
            "wrap",
            Expr::forall_e(name("_"), type0.clone(), type0.clone(), BinderInfo::Default),
        );
        let f = declare(
            &mut txn,
            "outer_fn",
            Expr::forall_e(name("_"), nat(), type0.clone(), BinderInfo::Default),
            MetavarKind::Natural,
        );
        txn.mvars.set_scope_args(&f, 1).unwrap();
        local(&mut txn, "go", nat());
        let inner = declare(
            &mut txn,
            "opaque_inner",
            type0,
            MetavarKind::SyntheticOpaque,
        );
        let before_mvars = txn.mvars.clone();
        let lhs = Expr::app(Expr::mvar(f), Expr::fvar(x));
        let rhs = Expr::app(Expr::fvar(wrap), Expr::mvar(inner));
        assert!(matches!(
            txn.unify(&lhs, &rhs, budget()),
            Err(UnificationError::Deferred(
                UnificationDeferred::EscapingLocal(_)
            ))
        ));
        assert_eq!(txn.mvars, before_mvars);
    }

    #[test]
    fn a_checked_prefix_cannot_outlive_its_universe_assignment() {
        let mut txn = transaction();
        let u = fln_core::level::LMVarId(name("u"));
        txn.universes.assign(u.clone(), Level::one());
        txn.lctx.add_let(
            FVarId(name("p")),
            name("p"),
            Expr::sort(Level::mvar(u.clone())),
            Expr::sort(Level::zero()),
        );
        let first = declare(&mut txn, "first", nat(), MetavarKind::Natural);
        txn.unify(&Expr::mvar(first), &number(1), budget()).unwrap();
        local(&mut txn, "suffix", nat());
        let mut engine = txn.engine(budget(), &|| false, None);
        assert_eq!(engine.checked_prefix(&txn.lctx).unwrap(), 1);
        engine.budget.transparency = super::super::UnificationTransparency::SafeDefinitions;
        assert_eq!(engine.checked_prefix(&txn.lctx).unwrap(), 0);
        engine.budget = budget();
        engine.work.allow_unsafe = true;
        assert_eq!(engine.checked_prefix(&txn.lctx).unwrap(), 0);

        // The raw syntax is unchanged, but Prop no longer has the claimed sort.
        txn.universes.assign(u, Level::zero());
        let second = declare(&mut txn, "second", nat(), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(second), &number(2), budget()),
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, fln_core::outcome::Outcome::Complete(
                    fln_kernel::verdict::Verdict::Rejected { .. }
                ))
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn reusing_a_checked_context_requires_the_same_let_value() {
        let mut txn = transaction();
        let id = FVarId(name("cached"));
        let ty = nat();
        txn.lctx
            .add_let(id.clone(), name("cached"), ty.clone(), number(1));
        let first = declare(&mut txn, "first", nat(), MetavarKind::Natural);
        let second = declare(&mut txn, "second", nat(), MetavarKind::Natural);
        let cold = txn.unify(&Expr::mvar(first), &number(2), budget()).unwrap();
        let warm = txn
            .unify(&Expr::mvar(second), &number(3), budget())
            .unwrap();
        assert_eq!(cold.kernel_checks, warm.kernel_checks);
        assert!(warm.unifier_steps < cold.unifier_steps);

        txn.lctx.truncate(0);
        txn.lctx
            .add_let(id, name("cached"), ty, Expr::sort(Level::one()));
        let target = declare(&mut txn, "third", nat(), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(target), &number(4), budget()),
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, fln_core::outcome::Outcome::Complete(
                    fln_kernel::verdict::Verdict::Rejected { .. }
                ))
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn a_shared_well_formed_domain_does_not_hide_an_ill_typed_codomain() {
        let mut txn = transaction();
        let carrier = Expr::fvar(local(&mut txn, "carrier", Expr::sort(Level::one())));
        let element = Expr::fvar(local(&mut txn, "element", carrier.clone()));
        let arrow = Expr::forall_e(name("_"), carrier.clone(), carrier, BinderInfo::Default);
        local(&mut txn, "valid", arrow.clone());
        // The domain is already known to be a type. The codomain is a
        // term of that type's carrier, not itself a type.
        let bad = Expr::forall_e(name("_"), arrow, element, BinderInfo::Default);
        local(&mut txn, "invalid", bad);
        let target = declare(&mut txn, "target", nat(), MetavarKind::Natural);
        let before = txn.mvars.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(target), &number(42), budget()),
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, fln_core::outcome::Outcome::Complete(
                    fln_kernel::verdict::Verdict::Rejected { .. }
                ))
        ));
        assert_eq!(txn.mvars, before);
    }

    #[test]
    fn unused_locals_do_not_enter_assignment_validation_telescope() {
        let mut txn = transaction();
        let type0 = Expr::sort(Level::one());
        let carrier = local(&mut txn, "carrier", type0);
        // Build a deep unused local type mentioning `carrier` so `has_fvar()` is true.
        let mut deep = Expr::fvar(carrier);
        for _ in 0..40 {
            deep = Expr::forall_e(name("_"), deep.clone(), deep, BinderInfo::Default);
        }
        for i in 0..8 {
            local(&mut txn, &format!("unused_{i}"), deep.clone());
        }
        let target = declare(&mut txn, "target", nat(), MetavarKind::Natural);
        let report = txn
            .unify(&Expr::mvar(target.clone()), &number(42), budget())
            .unwrap();
        assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&number(42)));
        assert!(
            report.unifier_steps < 250,
            "unused locals bloated assignment check: {} steps",
            report.unifier_steps
        );
    }
}
