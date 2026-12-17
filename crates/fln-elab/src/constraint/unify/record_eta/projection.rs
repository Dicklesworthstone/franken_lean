//! Lazy receiver comparison and singleton projection inversion (plan §10.2).
//!
//! The pinned `Lean/Meta/ExprDefEq.lean::isDefEqProj.isDefEqSingleton`
//! solves `(?m ...).field = value` as `?m ... = Constructor ... value`
//! only for non-class, nonrecursive records with exactly one field. We use
//! the ordinary pattern solver and replay the original projection equation.
//! No new admission authority, assumed proof, or arbitrary field is introduced.

use super::*;

impl Engine<'_> {
    /// Preserve the receiver of a stuck primitive projection until the pin's
    /// `isDefEqProjDelta` has tried quick assignment and lazy receiver delta.
    /// Once both constructors are exposed, compare only the selected fields:
    /// unrelated data (and holes in that data) must not constrain this equation.
    pub(in crate::constraint::unify) fn compare_projection_delta(
        &mut self,
        left: &Expr,
        right: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        if !self.budget.proj || self.budget.transparency != UnificationTransparency::Default {
            return Ok(false);
        }
        if let (
            ExprNode::Proj {
                struct_name: a,
                idx: i,
                expr: x,
            },
            ExprNode::Proj {
                struct_name: b,
                idx: j,
                expr: y,
            },
        ) = (left.node(), right.node())
            && a == b
            && i == j
        {
            let mut x = self.whnf_with_lazy_outer_delta(x, locals, true)?;
            let mut y = self.whnf_with_lazy_outer_delta(y, locals, true)?;
            loop {
                self.meter.tick()?;
                if self.same_up_to_assignment(&x, &y)? {
                    return Ok(true);
                }
                if self.congruence_depth < application_congruence::MAX_CONGRUENCE_DEPTH
                    && (self.flexible_head(&x)? || self.flexible_head(&y)?)
                    && matches!(
                        self.try_congruence_equations(
                            &[(x.clone(), y.clone(), locals.clone())],
                            self.fail_fast,
                            true,
                        )?,
                        application_congruence::CongruenceResult::Solved
                    )
                {
                    return Ok(true);
                }
                // As in isDefEqDeltaStep, a shared definition gets its reversible
                // argument trial before delta. Constructor arguments do not.
                if self.try_shared_head_congruence(&x, &y, locals, pending)? {
                    return Ok(true);
                }
                if let Some((next_x, next_y)) = self.projection_delta_step(&x, &y, locals)? {
                    x = self.whnf_with_lazy_outer_delta(&next_x, locals, true)?;
                    y = self.whnf_with_lazy_outer_delta(&next_y, locals, true)?;
                    continue;
                }
                let x_field = self.projection_constructor_field(a, *i, &x)?;
                let y_field = self.projection_constructor_field(a, *i, &y)?;
                let equation = match (x_field, y_field) {
                    (Some(x), Some(y)) => (x, y, locals.clone()),
                    // When only one receiver reduced to a constructor (e.g.
                    // `Fin.mk n.toNat _ : Fin (2^32)` vs `n.toBitVec.toFin : Fin (2^8)`),
                    // preserve the reduced field against the surviving projection rather
                    // than comparing receivers that may inhabit different parameter instances.
                    (Some(x_val), None) => (x_val, Expr::proj(b.clone(), *j, y), locals.clone()),
                    (None, Some(y_val)) => (Expr::proj(a.clone(), *i, x), y_val, locals.clone()),
                    (None, None) => (x, y, locals.clone()),
                };
                self.meter.node()?;
                pending.push_front(equation);
                return Ok(true);
            }
        }

        // Initial comparison intentionally leaves ordinary outer receiver
        // definitions folded at `Instances` transparency. Since
        // `lazy_projection_delta` only throttles outer `Expr::Proj` heads,
        // resume unrestricted projection reduction only on `Proj`-headed sides.
        fn is_proj_headed(mut expr: &Expr) -> bool {
            loop {
                match expr.node() {
                    ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } => expr = f,
                    ExprNode::Proj { .. } => return true,
                    _ => return false,
                }
            }
        }
        let left_proj = is_proj_headed(left);
        let right_proj = is_proj_headed(right);
        if !left_proj && !right_proj {
            return Ok(false);
        }
        let reduced_left = if left_proj {
            self.whnf_with_lazy_outer_delta(left, locals, true)?
        } else {
            left.clone()
        };
        let reduced_right = if right_proj {
            self.whnf_with_lazy_outer_delta(right, locals, true)?
        } else {
            right.clone()
        };
        if !same_terms(left, &reduced_left, &mut self.meter)?
            || !same_terms(right, &reduced_right, &mut self.meter)?
        {
            self.meter.node()?;
            pending.push_front((reduced_left, reduced_right, locals.clone()));
            return Ok(true);
        }
        Ok(false)
    }

    fn projection_constructor_field(
        &mut self,
        structure: &Name,
        index: u64,
        expr: &Expr,
    ) -> Result<Option<Expr>, UnificationError> {
        let (head, mut arguments) = self.eta_spine(expr)?;
        // constructor_field consumes the reducer's reversed application spine.
        arguments.reverse();
        Ok(crate::records::constructor_field(
            &self.work.env,
            structure,
            index,
            &head,
            &arguments,
        ))
    }

    pub(super) fn invert_singleton_projection(
        &mut self,
        projected: &Expr,
        value: &Expr,
        locals: &LocalContext,
        pending: &mut VecDeque<Equation>,
    ) -> Result<bool, UnificationError> {
        let ExprNode::Proj {
            struct_name,
            idx: 0,
            expr: receiver,
        } = projected.node()
        else {
            return Ok(false);
        };
        // The Reference's projection/projection case has priority over its
        // singleton rule. Do not replace it with a different approximation.
        if matches!(value.node(), ExprNode::Proj { .. }) {
            return Ok(false);
        }
        let receiver = self.whnf(receiver, locals)?;
        let (head, _) = self.eta_spine(&receiver)?;
        let ExprNode::MVar { id } = head.node() else {
            return Ok(false);
        };
        let Some(declaration) = self.work.mvars.get_decl(id) else {
            return Ok(false);
        };
        if self.work.mvars.is_assigned(id)
            || declaration.kind == MetavarKind::SyntheticOpaque
            || declaration.depth > self.budget.max_metavar_depth
            || declaration.delayed.is_some()
        {
            return Ok(false);
        }
        let Some(shape) = self.eta_shape(struct_name)? else {
            return Ok(false);
        };
        if shape.fields != 1 || !self.singleton_classification_allows(struct_name)? {
            return Ok(false);
        }
        // The declared receiver type selects the parameters and universes, not
        // the unchecked projection annotation or the proposed field value.
        let Some(receiver_type) = self.eta_neutral_type(&receiver, locals)? else {
            return Ok(false);
        };
        let (head, parameters) = self.eta_spine(&receiver_type)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(false);
        };
        if name != struct_name
            || parameters.len() != shape.parameters
            || levels.len() != shape.level_params.len()
        {
            return Ok(false);
        }
        // Checks the full constructor telescope and its result family, including
        // known Type-valuedness. This does not type-check the proposed value:
        // assignment typing and the final K1 barrier retain that authority.
        if self
            .eta_projection_type(receiver_type, struct_name, 0, &receiver, locals)?
            .is_none()
        {
            return Ok(false);
        }
        let mut constructor = Expr::const_(shape.constructor, levels.clone());
        for parameter in parameters {
            self.meter.node()?;
            constructor = Expr::app(constructor, parameter);
        }
        self.meter.node()?;
        constructor = Expr::app(constructor, value.clone());
        match self.pattern(&receiver, &constructor, locals, pending) {
            Ok(true) => {
                self.meter.node()?;
                pending.push_back((projected.clone(), value.clone(), locals.clone()));
                Ok(true)
            }
            // A nonpattern, escaping local or blocked assignment is not a
            // reason to suppress the remaining comparison rungs.
            Ok(false) | Err(UnificationError::Deferred(_)) => Ok(false),
            Err(error) => Err(error),
        }
    }

    fn singleton_classification_allows(
        &mut self,
        structure: &Name,
    ) -> Result<bool, UnificationError> {
        // Class inversion bypasses instance selection (Reference issue #2011).
        // Use the same validated, bounded registry as class projection reduction.
        // Charging every unrelated imported journal byte to this one lookup makes
        // an ordinary singleton equation exhaust its budget under real Init.
        // The cache binds both journals and the declarations they validate; failed
        // reads are not cached and cannot establish that a family is a non-class.
        self.meter.node()?;
        Ok(self
            .projection_registry
            .read(&self.work.env)
            .is_ok_and(|registry| !registry.is_class(structure)))
    }
}
