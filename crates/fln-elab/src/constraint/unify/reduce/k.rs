//! Guarded reductions for singleton recursors (K reduction and structure eta).
//!
//! Singleton-Prop elimination requires the recursor's K flag, zero constructor
//! fields, and matching indices. A nonrecursive, index-free, non-Prop single-
//! constructor structure can also eta-expand a typed neutral major to its sole
//! constructor applied to field projections (the pin's `to_cnstr_when_structure`
//! / `toCtorWhenStructure`).
//! Reconstruct the actual major domain from its telescope and
//! compare it with the instantiated constructor result using the caller's
//! reduction policy. This is a sufficient conversion rule, never an
//! index-unification or proof-synthesis heuristic.
//! Like beta/iota, it is a reduction aid, not an input typing judgment.
use super::*;

/// An admitted rule guarded by assignment-free type conversion. Nested
/// constructor iota shares the same heap comparison as singleton recursor
/// reduction.
pub(super) struct Candidate {
    pub(super) pending: Vec<(Expr, Expr)>,
    pub(super) result: Expr,
}

pub(super) struct Comparison {
    pub(super) candidate: Candidate,
    pub(super) blocked_head: Expr,
    pub(super) arguments: Vec<Expr>,
    pub(super) major: usize,
}

/// Iterative frames for non-recursive neutral major type synthesis inside WHNF.
enum MajorTypeFrame {
    Application(Expr),
    Projection {
        structure: Name,
        index: u64,
        receiver: Expr,
    },
}

/// Non-Prop sort check matching the kernel's `is_prop` for closed levels while
/// deferring unresolved universe metavariables that could still become `0`
/// (e.g. `PUnit.{?u}`).
fn is_structure_eta_sort(level: &Level) -> bool {
    level.is_never_zero() || (!level.has_mvar() && !level.is_always_zero())
}

impl Engine<'_> {
    pub(super) fn singleton_candidate(
        &mut self,
        rec_head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        locals: &LocalContext,
    ) -> Result<Option<Candidate>, UnificationError> {
        self.meter.node()?;
        if recursor.is_unsafe
            || recursor.all.len() != 1
            || recursor.num_motives != 1
            || recursor.num_minors != 1
            || recursor.rules.len() != 1
            || (recursor.k && recursor.rules[0].nfields != 0)
            || (!recursor.k && recursor.num_indices != 0)
        {
            return Ok(None);
        }
        let rec_head = self.instantiate(rec_head)?;
        let ExprNode::Const { levels, .. } = rec_head.node() else {
            return Ok(None);
        };
        if levels.len() != recursor.base.level_params.len() {
            return Ok(None);
        }
        let (prefix, major) = recursor_positions(recursor)?;
        if major >= arguments.len() {
            return Ok(None);
        }
        let rule = &recursor.rules[0];
        let Some(ConstantInfo::Induct(family)) = self.work.env.find(&recursor.all[0]) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(&rule.ctor) else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.num_nested != 0
            || family.all != recursor.all
            || family.num_indices != recursor.num_indices
            || family.num_params != recursor.num_params
            || family.ctors.len() != 1
            || family.ctors[0] != rule.ctor
            || ctor.is_unsafe
            || ctor.induct != family.base.name
            || ctor.num_params != family.num_params
            || ctor.num_fields != rule.nfields
            || ctor.base.level_params != family.base.level_params
        {
            return Ok(None);
        }
        let mut result_sort = &family.base.type_;
        while let ExprNode::ForallE { body, .. } = result_sort.node() {
            self.meter.node()?;
            result_sort = body;
        }
        for _ in &family.base.level_params {
            self.meter.node()?;
        }
        let family_name = family.base.name.clone();
        let family_parameters = family.base.level_params.clone();
        let constructor_type = ctor.base.type_.clone();
        let family_levels = if recursor.base.level_params == family_parameters {
            levels.as_slice()
        } else if recursor.base.level_params.len() == family_parameters.len() + 1
            && recursor.base.level_params[1..] == family_parameters
        {
            &levels[1..]
        } else {
            return Ok(None);
        };
        let major_expr = &arguments[arguments.len() - major - 1];
        let local_guard = if recursor.k {
            if !matches!(result_sort.node(), ExprNode::Sort { level } if level.is_zero()) {
                return Ok(None);
            }
            None
        } else {
            if family.is_rec
                || family.is_reflexive
                || family_name != recursor.all[0]
                || ctor.base.name != rule.ctor
                || ctor.cidx != 0
            {
                return Ok(None);
            }
            // Classify the *instantiated* sort: `PUnit.{1}` and `PUnit.{u}` are
            // eligible while `PUnit.{0}` / `Prop` structures are excluded and
            // unsolved level metavariables (`PUnit.{?u}`) defer.
            let sort = crate::universe::parameters::instantiate(
                || self.meter.node(),
                || UnificationError::ExpressionScope,
                result_sort,
                &family_parameters,
                family_levels,
            )?;
            if !matches!(sort.node(), ExprNode::Sort { level } if is_structure_eta_sort(level)) {
                return Ok(None);
            }
            let Some(major_type) = self.neutral_major_type(major_expr, locals)? else {
                return Ok(None);
            };
            let mut expected = Expr::const_(family_name.clone(), family_levels.to_vec());
            for parameter in arguments.iter().rev().take(count(recursor.num_params)?) {
                self.meter.node()?;
                expected = Expr::app(expected, parameter.clone());
            }
            Some((expected, major_type))
        };
        self.scan(&recursor.base.type_)?;
        let mut telescope = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &recursor.base.type_,
            &recursor.base.level_params,
            levels,
        )?;
        for argument in arguments.iter().rev().take(major) {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = telescope.node() else {
                return Ok(None);
            };
            telescope = self.substitute(body, argument)?;
        }
        let ExprNode::ForallE { binder_type, .. } = telescope.node() else {
            return Ok(None);
        };
        let major_domain = self.instantiate(binder_type)?;
        self.scan(&constructor_type)?;
        let mut constructor_result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &constructor_type,
            &family_parameters,
            family_levels,
        )?;
        for parameter in arguments.iter().rev().take(count(recursor.num_params)?) {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = constructor_result.node() else {
                return Ok(None);
            };
            constructor_result = self.substitute(body, parameter)?;
        }
        let field_count = count(rule.nfields)?;
        let mut field_projections = Vec::with_capacity(field_count);
        for index in 0..field_count {
            self.meter.node()?;
            let index = u64::try_from(index).map_err(|_| UnificationError::ExpressionScope)?;
            let projection = Expr::proj(family_name.clone(), index, major_expr.clone());
            let ExprNode::ForallE { body, .. } = constructor_result.node() else {
                return Ok(None);
            };
            constructor_result = self.substitute(body, &projection)?;
            field_projections.push(projection);
        }
        let constructor_result = self.instantiate(&constructor_result)?;
        // Index/type conversion resumes on the enclosing reduction machine's heap
        // stack. Neither recursive whnf calls nor speculative hole assignments
        // are needed. A failed comparison restores the blocked eliminator.
        self.scan(&rule.rhs)?;
        let mut result = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &rule.rhs,
            &recursor.base.level_params,
            levels,
        )?;
        for argument in arguments.iter().rev().take(prefix) {
            self.meter.node()?;
            result = Expr::app(result, argument.clone());
        }
        for projection in field_projections {
            self.meter.node()?;
            result = Expr::app(result, projection);
        }
        let mut pending = vec![(major_domain, constructor_result.clone())];
        if let Some((expected, major_type)) = local_guard {
            // Compare at the caller's transparency without assigning holes.
            // Both the rule's constructor and the major must have this exact
            // family (including its parameters and universe instantiation).
            pending.push((constructor_result, expected.clone()));
            pending.push((expected, self.instantiate(&major_type)?));
        }
        Ok(Some(Candidate { pending, result }))
    }

    /// Synthesize a stuck neutral major's type iteratively with zero recursive
    /// `whnf` calls. Unassigned metavariables and constructor applications
    /// return `None` so they are never eta-expanded here; any definition
    /// unfolding needed to match the synthesized type against `expected` runs
    /// on the enclosing reduction machine's heap continuation stack.
    pub(super) fn neutral_major_type(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        let mut head = expr.clone();
        let mut frames = Vec::new();
        loop {
            self.meter.node()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    frames.push(MajorTypeFrame::Application(a.clone()));
                    head = f.clone();
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    frames.push(MajorTypeFrame::Projection {
                        structure: struct_name.clone(),
                        index: *idx,
                        receiver: expr.clone(),
                    });
                    head = expr.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                ExprNode::MVar { id } => {
                    if let Some(assigned) = self.work.mvars.get_assigned_expr(id) {
                        head = assigned.clone();
                    } else {
                        return Ok(None);
                    }
                }
                _ => break,
            }
        }
        if head.has_level_mvar() {
            head = self.instantiate(&head)?;
        }
        let mut type_ = match head.node() {
            ExprNode::FVar { id } => {
                let Some(local) = locals.find(id) else {
                    return Ok(None);
                };
                local.type_.clone()
            }
            ExprNode::Const { name, levels } => {
                let Some(info) = self.work.env.find(name) else {
                    return Ok(None);
                };
                // Never eta-expand a constructor application (even under-applied).
                let safe = match info {
                    ConstantInfo::Axiom(v) => !v.is_unsafe,
                    ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Safe,
                    ConstantInfo::Opaque(v) => !v.is_unsafe,
                    ConstantInfo::Induct(v) => !v.is_unsafe,
                    ConstantInfo::Ctor(_) => false,
                    ConstantInfo::Rec(v) => !v.is_unsafe,
                    ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => true,
                };
                let base = info.constant_val();
                if !safe || base.level_params.len() != levels.len() {
                    return Ok(None);
                }
                for _ in &base.level_params {
                    self.meter.node()?;
                }
                let parameters = base.level_params.clone();
                let const_type = base.type_.clone();
                self.scan(&const_type)?;
                crate::universe::parameters::instantiate(
                    || self.meter.node(),
                    || UnificationError::ExpressionScope,
                    &const_type,
                    &parameters,
                    levels,
                )?
            }
            _ => return Ok(None),
        };
        while let Some(frame) = frames.pop() {
            self.meter.node()?;
            if type_.has_expr_mvar() || type_.has_level_mvar() {
                type_ = self.instantiate(&type_)?;
            }
            while let ExprNode::MData { expr, .. } = type_.node() {
                self.meter.node()?;
                type_ = expr.clone();
            }
            match frame {
                MajorTypeFrame::Application(argument) => {
                    let ExprNode::ForallE { body, .. } = type_.node() else {
                        return Ok(None);
                    };
                    type_ = self.substitute(body, &argument)?;
                }
                MajorTypeFrame::Projection {
                    structure,
                    index,
                    receiver,
                } => {
                    let Some(projected) =
                        self.neutral_projection_type(&type_, &structure, index, &receiver)?
                    else {
                        return Ok(None);
                    };
                    type_ = projected;
                }
            }
        }
        Ok(Some(type_))
    }

    fn neutral_projection_type(
        &mut self,
        receiver_type: &Expr,
        structure: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, UnificationError> {
        let mut ty_head = receiver_type.clone();
        let mut ty_args = Vec::new();
        loop {
            self.meter.node()?;
            match ty_head.node() {
                ExprNode::App { f, a } => {
                    ty_args.push(a.clone());
                    ty_head = f.clone();
                }
                ExprNode::MData { expr, .. } => ty_head = expr.clone(),
                _ => break,
            }
        }
        ty_args.reverse();
        if ty_head.has_level_mvar() {
            ty_head = self.instantiate(&ty_head)?;
        }
        let ExprNode::Const { name, levels } = ty_head.node() else {
            return Ok(None);
        };
        if name != structure {
            return Ok(None);
        }
        let Some(ConstantInfo::Induct(ind)) = self.work.env.find(structure) else {
            return Ok(None);
        };
        if ind.is_unsafe
            || ind.is_rec
            || ind.is_reflexive
            || ind.num_indices != 0
            || ind.num_nested != 0
            || ind.all.len() != 1
            || &ind.all[0] != structure
            || ind.ctors.len() != 1
            || &ind.base.name != structure
            || ind.base.level_params.len() != levels.len()
            || count(ind.num_params)? != ty_args.len()
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(&ind.ctors[0]) else {
            return Ok(None);
        };
        if ctor.is_unsafe
            || ctor.cidx != 0
            || &ctor.induct != structure
            || ctor.base.name != ind.ctors[0]
            || ctor.num_params != ind.num_params
            || ctor.base.level_params != ind.base.level_params
            || index >= u64::from(ctor.num_fields)
        {
            return Ok(None);
        }
        let mut result_sort = &ind.base.type_;
        while let ExprNode::ForallE { body, .. } = result_sort.node() {
            self.meter.node()?;
            result_sort = body;
        }
        for _ in &ind.base.level_params {
            self.meter.node()?;
        }
        let level_params = ind.base.level_params.clone();
        let ctor_type = ctor.base.type_.clone();
        let sort = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            result_sort,
            &level_params,
            levels,
        )?;
        if !matches!(sort.node(), ExprNode::Sort { level } if is_structure_eta_sort(level)) {
            return Ok(None);
        }
        self.scan(&ctor_type)?;
        let mut type_ = crate::universe::parameters::instantiate(
            || self.meter.node(),
            || UnificationError::ExpressionScope,
            &ctor_type,
            &level_params,
            levels,
        )?;
        for parameter in &ty_args {
            self.meter.node()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = self.substitute(body, parameter)?;
        }
        let target = usize::try_from(index).map_err(|_| UnificationError::ExpressionScope)?;
        for prior in 0..=target {
            self.meter.node()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if prior == target {
                return Ok(Some(binder_type.clone()));
            }
            let prior_idx = u64::try_from(prior).map_err(|_| UnificationError::ExpressionScope)?;
            let field = Expr::proj(structure.clone(), prior_idx, receiver.clone());
            type_ = self.substitute(body, &field)?;
        }
        Ok(None)
    }
}
