//! Guarded structure-eta recursor reduction (`toCtorWhenStructure`) for source WHNF.
//!
//! A nonrecursive, index-free, non-Prop single-constructor structure can reduce
//! a stuck neutral major `m` by eta-expanding it to `C.mk m.0 ... m.(n-1)` once
//! its synthesized type matches the recursor's instantiated major domain at the
//! caller's reduction policy. Unassigned metavariables and constructor
//! applications are never eta-expanded here, and no metavariables are assigned.
use super::*;

const MAX_STRUCTURE_ETA_TYPE_DEPTH: u8 = 4;

enum SourceMajorTypeFrame {
    Application(Expr),
    Projection {
        structure: Name,
        index: u64,
        receiver: Expr,
    },
}

fn is_source_structure_eta_sort(level: &Level) -> bool {
    level.is_never_zero() || (!level.has_mvar() && !level.is_always_zero())
}

impl Context {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn source_structure_eta_iota(
        &mut self,
        rec_head: &Expr,
        recursor: &RecursorVal,
        arguments: &[Expr],
        major_head: &Expr,
        major_arguments: &[Expr],
        demand_transparency: UnificationTransparency,
        zeta_delta: bool,
        structure_eta_depth: u8,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if self
            .simp_active_reductions
            .is_some_and(|config| !config.iota)
        {
            return Ok(None);
        }
        if recursor.is_unsafe
            || recursor.k
            || recursor.all.len() != 1
            || recursor.num_motives != 1
            || recursor.num_minors != 1
            || recursor.rules.len() != 1
            || recursor.num_indices != 0
        {
            return Ok(None);
        }
        // Unassigned metavariables and constructors are never eta-expanded.
        match major_head.node() {
            ExprNode::MVar { .. } => return Ok(None),
            ExprNode::Const { name, .. }
                if matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_))) =>
            {
                return Ok(None);
            }
            _ => {}
        }
        let rec_head = self.instantiate(rec_head)?;
        let ExprNode::Const { levels, .. } = rec_head.node() else {
            return Ok(None);
        };
        if levels.len() != recursor.base.level_params.len() {
            return Ok(None);
        }
        let major = recursor_major(recursor)?;
        if major >= arguments.len() {
            return Ok(None);
        }
        let rule = &recursor.rules[0];
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&recursor.all[0]).cloned()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&rule.ctor).cloned() else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.is_rec
            || family.is_reflexive
            || family.num_nested != 0
            || family.num_indices != 0
            || family.all != recursor.all
            || family.base.name != recursor.all[0]
            || family.num_params != recursor.num_params
            || family.ctors.len() != 1
            || family.ctors[0] != rule.ctor
            || ctor.is_unsafe
            || ctor.cidx != 0
            || ctor.induct != family.base.name
            || ctor.base.name != rule.ctor
            || ctor.num_params != family.num_params
            || ctor.num_fields != rule.nfields
            || ctor.base.level_params != family.base.level_params
        {
            return Ok(None);
        }
        let family_levels = if recursor.base.level_params == family.base.level_params {
            levels.as_slice()
        } else if recursor.base.level_params.len() == family.base.level_params.len() + 1
            && recursor.base.level_params[1..] == family.base.level_params
        {
            &levels[1..]
        } else {
            return Ok(None);
        };
        let mut result_sort = &family.base.type_;
        while let ExprNode::ForallE { body, .. } = result_sort.node() {
            self.tick()?;
            result_sort = body;
        }
        let sort =
            self.instantiate_params(result_sort, &family.base.level_params, family_levels)?;
        let sort = self.instantiate(&sort)?;
        if !matches!(sort.node(), ExprNode::Sort { level } if is_source_structure_eta_sort(level)) {
            return Ok(None);
        }
        let major_expr = if major_arguments.is_empty() {
            major_head.clone()
        } else {
            self.rebuild_application(major_head.clone(), major_arguments.to_vec())?
        };
        let Some(major_type) = self.source_neutral_major_type(&major_expr)? else {
            return Ok(None);
        };
        let mut expected = Expr::const_(family.base.name.clone(), family_levels.to_vec());
        for parameter in arguments.iter().rev().take(recursor.num_params as usize) {
            self.tick()?;
            expected = Expr::app(expected, parameter.clone());
        }
        let expected = self.instantiate(&expected)?;
        let major_type = self.instantiate(&major_type)?;
        if !self.source_eta_types_equal(
            expected.clone(),
            major_type,
            demand_transparency,
            zeta_delta,
            structure_eta_depth,
        )? {
            return Ok(None);
        }
        let mut domain =
            self.instantiate_params(&recursor.base.type_, &recursor.base.level_params, levels)?;
        for argument in arguments.iter().rev().take(major) {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = domain.node() else {
                return Ok(None);
            };
            domain = self.substitute(body, argument)?;
        }
        let ExprNode::ForallE { binder_type, .. } = domain.node() else {
            return Ok(None);
        };
        let major_domain = self.instantiate(binder_type)?;
        let mut constructor_result =
            self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, family_levels)?;
        for parameter in arguments.iter().rev().take(recursor.num_params as usize) {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = constructor_result.node() else {
                return Ok(None);
            };
            constructor_result = self.substitute(body, parameter)?;
        }
        let field_count = rule.nfields as usize;
        let mut field_projections = Vec::with_capacity(field_count);
        for index in 0..field_count {
            self.tick()?;
            let projection = Expr::proj(family.base.name.clone(), index as u64, major_expr.clone());
            let ExprNode::ForallE { body, .. } = constructor_result.node() else {
                return Ok(None);
            };
            constructor_result = self.substitute(body, &projection)?;
            field_projections.push(projection);
        }
        let constructor_result = self.instantiate(&constructor_result)?;
        if !self.source_eta_types_equal(
            major_domain,
            constructor_result.clone(),
            demand_transparency,
            zeta_delta,
            structure_eta_depth,
        )? || !self.source_eta_types_equal(
            constructor_result,
            expected,
            demand_transparency,
            zeta_delta,
            structure_eta_depth,
        )? {
            return Ok(None);
        }
        let mut value = self.instantiate_params(&rule.rhs, &recursor.base.level_params, levels)?;
        for argument in arguments.iter().rev().take(recursor_prefix(recursor)?) {
            self.tick()?;
            value = Expr::app(value, argument.clone());
        }
        for projection in field_projections {
            self.tick()?;
            value = Expr::app(value, projection);
        }
        Ok(Some(value))
    }

    fn source_eta_types_equal(
        &mut self,
        left: Expr,
        right: Expr,
        transparency: UnificationTransparency,
        zeta_delta: bool,
        depth: u8,
    ) -> Result<bool, NatDefinitionElabError> {
        if left == right {
            return Ok(true);
        }
        if depth >= MAX_STRUCTURE_ETA_TYPE_DEPTH {
            return Ok(false);
        }
        enum CompareStep {
            Pair(Expr, Expr),
            PushBinder(Expr),
            PopBinder,
        }
        let saved_bvars = self.source_bvar_types.len();
        let result = (|| -> Result<bool, NatDefinitionElabError> {
            let mut pending = vec![CompareStep::Pair(left, right)];
            while let Some(step) = pending.pop() {
                self.tick()?;
                match step {
                    CompareStep::PushBinder(ty) => {
                        self.source_bvar_types.push(ty);
                        continue;
                    }
                    CompareStep::PopBinder => {
                        self.source_bvar_types.pop();
                        continue;
                    }
                    CompareStep::Pair(left, right) => {
                        if left == right {
                            continue;
                        }
                        let left = self.reduce_source_head_with_depth(
                            &left,
                            transparency,
                            transparency,
                            zeta_delta,
                            depth + 1,
                        )?;
                        let right = self.reduce_source_head_with_depth(
                            &right,
                            transparency,
                            transparency,
                            zeta_delta,
                            depth + 1,
                        )?;
                        if left == right {
                            continue;
                        }
                        match (left.node(), right.node()) {
                            (ExprNode::MData { expr: le, .. }, _) => {
                                pending.push(CompareStep::Pair(le.clone(), right));
                            }
                            (_, ExprNode::MData { expr: re, .. }) => {
                                pending.push(CompareStep::Pair(left, re.clone()));
                            }
                            (ExprNode::App { f: lf, a: la }, ExprNode::App { f: rf, a: ra }) => {
                                pending.push(CompareStep::Pair(la.clone(), ra.clone()));
                                pending.push(CompareStep::Pair(lf.clone(), rf.clone()));
                            }
                            (
                                ExprNode::Lam {
                                    binder_type: lt,
                                    body: lb,
                                    ..
                                },
                                ExprNode::Lam {
                                    binder_type: rt,
                                    body: rb,
                                    ..
                                },
                            )
                            | (
                                ExprNode::ForallE {
                                    binder_type: lt,
                                    body: lb,
                                    ..
                                },
                                ExprNode::ForallE {
                                    binder_type: rt,
                                    body: rb,
                                    ..
                                },
                            ) => {
                                pending.push(CompareStep::PopBinder);
                                pending.push(CompareStep::Pair(lb.clone(), rb.clone()));
                                pending.push(CompareStep::PushBinder(lt.clone()));
                                pending.push(CompareStep::Pair(lt.clone(), rt.clone()));
                            }
                            (
                                ExprNode::Proj {
                                    struct_name: ls,
                                    idx: li,
                                    expr: le,
                                },
                                ExprNode::Proj {
                                    struct_name: rs,
                                    idx: ri,
                                    expr: re,
                                },
                            ) if ls == rs && li == ri => {
                                pending.push(CompareStep::Pair(le.clone(), re.clone()));
                            }
                            (
                                ExprNode::Const {
                                    name: ln,
                                    levels: ll,
                                },
                                ExprNode::Const {
                                    name: rn,
                                    levels: rl,
                                },
                            ) if ln == rn
                                && ll.len() == rl.len()
                                && ll.iter().zip(rl).all(|(a, b)| a.is_equiv(b)) => {}
                            (ExprNode::Sort { level: ll }, ExprNode::Sort { level: rl })
                                if ll.is_equiv(rl) => {}
                            _ => return Ok(false),
                        }
                    }
                }
            }
            Ok(true)
        })();
        self.source_bvar_types.truncate(saved_bvars);
        result
    }

    fn source_neutral_major_type(
        &mut self,
        expr: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut head = expr.clone();
        let mut frames = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    frames.push(SourceMajorTypeFrame::Application(a.clone()));
                    head = f.clone();
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    frames.push(SourceMajorTypeFrame::Projection {
                        structure: struct_name.clone(),
                        index: *idx,
                        receiver: expr.clone(),
                    });
                    head = expr.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                ExprNode::MVar { id } => {
                    if let Some(assigned) = self.txn.mvars.get_assigned_expr(id).cloned() {
                        head = assigned;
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
                let Some(local) = self.txn.lctx.find(id) else {
                    return Ok(None);
                };
                local.type_.clone()
            }
            ExprNode::BVar { idx } => {
                let Some(slot) = usize::try_from(*idx)
                    .ok()
                    .and_then(|offset| self.source_bvar_types.len().checked_sub(offset + 1))
                else {
                    return Ok(None);
                };
                let shift = idx
                    .checked_add(1)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                self.source_bvar_types[slot]
                    .lift_loose(0, shift)
                    .map_err(|_| failure(SourceInferenceError::Scope))?
            }
            ExprNode::Const { name, levels } => {
                let Some(info) = self.txn.env.find(name).cloned() else {
                    return Ok(None);
                };
                let safe = match &info {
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
                self.instantiate_params(&base.type_, &base.level_params, levels)?
            }
            _ => return Ok(None),
        };
        while let Some(frame) = frames.pop() {
            self.tick()?;
            if type_.has_expr_mvar() || type_.has_level_mvar() {
                type_ = self.instantiate(&type_)?;
            }
            while let ExprNode::MData { expr, .. } = type_.node() {
                self.tick()?;
                type_ = expr.clone();
            }
            match frame {
                SourceMajorTypeFrame::Application(argument) => {
                    let ExprNode::ForallE { body, .. } = type_.node() else {
                        return Ok(None);
                    };
                    type_ = self.substitute(body, &argument)?;
                }
                SourceMajorTypeFrame::Projection {
                    structure,
                    index,
                    receiver,
                } => {
                    let Some(projected) =
                        self.source_neutral_projection_type(&type_, &structure, index, &receiver)?
                    else {
                        return Ok(None);
                    };
                    type_ = projected;
                }
            }
        }
        Ok(Some(type_))
    }

    fn source_neutral_projection_type(
        &mut self,
        receiver_type: &Expr,
        structure: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut ty_head = receiver_type.clone();
        let mut ty_args = Vec::new();
        loop {
            self.tick()?;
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
        let Some(ConstantInfo::Induct(ind)) = self.txn.env.find(structure).cloned() else {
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
            || ind.num_params as usize != ty_args.len()
        {
            return Ok(None);
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(&ind.ctors[0]).cloned() else {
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
            self.tick()?;
            result_sort = body;
        }
        let sort = self.instantiate_params(result_sort, &ind.base.level_params, levels)?;
        let sort = self.instantiate(&sort)?;
        if !matches!(sort.node(), ExprNode::Sort { level } if is_source_structure_eta_sort(level)) {
            return Ok(None);
        }
        let mut type_ =
            self.instantiate_params(&ctor.base.type_, &ind.base.level_params, levels)?;
        for parameter in &ty_args {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = self.substitute(body, parameter)?;
        }
        let target = usize::try_from(index).map_err(|_| failure(SourceInferenceError::Scope))?;
        for prior in 0..=target {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if prior == target {
                return Ok(Some(binder_type.clone()));
            }
            let field = Expr::proj(structure.clone(), prior as u64, receiver.clone());
            type_ = self.substitute(body, &field)?;
        }
        Ok(None)
    }
}
