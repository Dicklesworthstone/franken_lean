//! The pin's `isDefEqUnitLike` (Lean/Meta/ExprDefEq.lean): neutral values
//! of the same nonrecursive, zero-field structure compare by their types.
//! Constructor eta alone cannot compare two distinct neutral inhabitants.
//!
//! The metadata and type hints select the rung, but are not typing evidence.
//! A shared K1 guard checks BOTH original inhabitants before either disappears.
//! It never creates an inhabitant, solves an opaque hole, or publishes a decl.
use super::*;

impl Engine<'_> {
    pub(super) fn unit_like_eta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if self.cannot_be_unit_like(left, locals)? {
            return Ok(false);
        }
        let Some(left_type) = self.eta_neutral_type(left, locals)? else {
            return Ok(false);
        };
        let left_type = if self.is_whnf_type_head(&left_type) {
            left_type
        } else {
            self.whnf(&left_type, locals)?
        };
        let (head, parameters) = self.eta_spine(&left_type)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(false);
        };
        let Some(shape) = self.eta_shape(name)? else {
            return Ok(false);
        };
        if shape.fields != 0
            || parameters.len() != shape.parameters
            || levels.len() != shape.level_params.len()
        {
            return Ok(false);
        }
        let family = self.eta_specialize(&shape.family_type, &shape.level_params, levels)?;
        let Some(sort) = self.eta_apply_type(family, &parameters, locals)? else {
            return Ok(false);
        };
        let ExprNode::Sort { level } = sort.node() else {
            return Ok(false);
        };
        // Do not trust a field-count tag detached from its constructor type.
        let constructor =
            self.eta_specialize(&shape.constructor_type, &shape.level_params, levels)?;
        let Some(result) = self.eta_apply_type(constructor, &parameters, locals)? else {
            return Ok(false);
        };
        if !same_terms(&result, &left_type, &mut self.meter)? {
            return Ok(false);
        }
        let Some(right_type) = self.eta_neutral_type(right, locals)? else {
            return Ok(false);
        };
        let same_type = same_terms(&left_type, &right_type, &mut self.meter)?;
        if !same_type
            && (left_type.has_expr_mvar()
                || left_type.has_level_mvar()
                || right_type.has_expr_mvar()
                || right_type.has_level_mvar())
        {
            // Type hints produce an ordinary equation, never an equality
            // verdict. Keep the original pair on the outer worklist, so it
            // returns through the K1 guard after assignments make progress.
            // An unchanged generation reaches the normal deferred fixed point.
            pending.push_front((left_type, right_type, locals.clone()));
            return Err(UnificationError::Deferred(
                UnificationDeferred::UnsupportedEquation,
            ));
        }
        // Even after useful type inference, erasing the original arguments
        // must not erase an unresolved term, instance, or universe obligation.
        // The whole transaction rolls back if those cannot be resolved.
        if left.has_expr_mvar()
            || right.has_expr_mvar()
            || left.has_level_mvar()
            || right.has_level_mvar()
        {
            return Ok(false);
        }
        if [&left_type, &right_type, &sort]
            .iter()
            .any(|term| term.has_expr_mvar() || term.has_level_mvar() || term.has_loose_bvars())
        {
            return Ok(false);
        }
        if !self.check_typed_pair(
            left_type.clone(),
            level.clone(),
            left.clone(),
            right.clone(),
            locals,
        )? {
            return Ok(false);
        }
        if !same_type {
            // K1 validates typing, but its delta is broader than the caller's.
            // Parameter and universe conversion still use the original policy.
            pending.push_front((left_type, right_type, locals.clone()));
        }
        Ok(true)
    }

    /// O(1) syntactic filter: returns `true` only when `expr`'s type is
    /// syntactically guaranteed not to be a safe, nonrecursive, nonindexed,
    /// zero-field structure (`Sort`, `ForallE`, or an inductive failing
    /// `unit_like_eta`'s shape preconditions). Avoiding `eta_neutral_type` on
    /// functions, sorts, and non-unit-like records (`Monad`, `Functor`,
    /// `Except`, `Subtype`, etc.) eliminates deep typeclass-diamond walks.
    fn cannot_be_unit_like(
        &mut self,
        expr: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let mut head = expr;
        let mut arity = 0usize;
        loop {
            self.meter.tick()?;
            match head.node() {
                ExprNode::App { f, .. } => {
                    arity += 1;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        let head_type: &Expr = match head.node() {
            ExprNode::Sort { .. }
            | ExprNode::ForallE { .. }
            | ExprNode::Lam { .. }
            | ExprNode::Lit { .. } => return Ok(true),
            ExprNode::FVar { id } => {
                let Some(local) = locals.find(id) else {
                    return Ok(false);
                };
                &local.type_
            }
            ExprNode::MVar { id } => {
                let Some(decl) = self.work.mvars.get_decl(id) else {
                    return Ok(false);
                };
                &decl.type_
            }
            ExprNode::Const { name, .. } => {
                let Some(info) = self.work.env.find(name) else {
                    return Ok(false);
                };
                if matches!(info, ConstantInfo::Induct(_)) {
                    return Ok(true);
                }
                &info.constant_val().type_
            }
            ExprNode::Proj {
                struct_name, idx, ..
            } => {
                let Some(ConstantInfo::Induct(family)) = self.work.env.find(struct_name) else {
                    return Ok(false);
                };
                let [ctor_name] = family.ctors.as_slice() else {
                    return Ok(false);
                };
                let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(ctor_name) else {
                    return Ok(false);
                };
                let target = (ctor.num_params as usize).saturating_add(*idx as usize);
                let mut cursor = &ctor.base.type_;
                let mut seen = 0usize;
                loop {
                    self.meter.tick()?;
                    match cursor.node() {
                        ExprNode::MData { expr, .. } => cursor = expr,
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            if seen == target {
                                break binder_type;
                            }
                            seen += 1;
                            cursor = body;
                        }
                        _ => return Ok(false),
                    }
                }
            }
            _ => return Ok(false),
        };
        let mut cursor = head_type;
        let mut foralls = 0usize;
        loop {
            self.meter.tick()?;
            match cursor.node() {
                ExprNode::MData { expr, .. } => cursor = expr,
                ExprNode::ForallE { body, .. } => {
                    foralls += 1;
                    cursor = body;
                }
                _ => break,
            }
        }
        if arity < foralls {
            return Ok(true);
        }
        if arity > foralls {
            return Ok(false);
        }
        let mut codomain_head = cursor;
        loop {
            self.meter.tick()?;
            match codomain_head.node() {
                ExprNode::App { f, .. } => codomain_head = f,
                ExprNode::MData { expr, .. } => codomain_head = expr,
                _ => break,
            }
        }
        match codomain_head.node() {
            ExprNode::Sort { .. } => Ok(true),
            ExprNode::Const { name, .. } => {
                let Some(ConstantInfo::Induct(induct)) = self.work.env.find(name) else {
                    return Ok(false);
                };
                if induct.is_unsafe
                    || induct.is_rec
                    || induct.is_reflexive
                    || induct.num_indices != 0
                    || induct.num_nested != 0
                    || induct.all.len() != 1
                    || induct.ctors.len() != 1
                {
                    return Ok(true);
                }
                let Some(ConstantInfo::Ctor(ctor)) = self.work.env.find(&induct.ctors[0]) else {
                    return Ok(false);
                };
                Ok(ctor.num_fields != 0)
            }
            _ => Ok(false),
        }
    }
}
