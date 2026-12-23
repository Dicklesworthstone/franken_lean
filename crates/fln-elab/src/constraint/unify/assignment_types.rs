//! Type constraints produced by native pattern assignment (plan §10.2).
//!
//! A term equation can determine its missing type as well as its value. These
//! are ordinary worklist equations, not typing judgments: every assigned value
//! and every inferred type still passes the parent's K1 validation barrier.
//! Neutral synthesis deliberately leaves argument checking to that barrier.
use super::*;
use fln_core::expr::BinderInfo;

/// Heap continuations keep nested binder synthesis off the Rust call stack.
/// The context is private to this hint; no opened local enters the transaction.
enum TypeFrame {
    Lambda {
        id: FVarId,
        name: Name,
        domain: Expr,
        style: BinderInfo,
        checkpoint: usize,
    },
    PiDomain {
        name: Name,
        domain: Expr,
        body: Expr,
        style: BinderInfo,
    },
    PiBody {
        domain_level: Level,
        checkpoint: usize,
    },
    Let {
        id: FVarId,
        value: Expr,
        checkpoint: usize,
    },
    Application(Expr),
}

impl Engine<'_> {
    /// Check the closed obligation with the opacity restrictions for type
    /// inference, including conversions inside the assigned value. The pin
    /// defaults `respectTransparency.types` to true. The additional result
    /// type comparison at implicit transparency lives in `check_assignment`.
    pub(super) fn check_assignment_type_conversion(
        &mut self,
        target: &ValidationTarget,
        value: &Expr,
        expected: &Expr,
        parameters: &[Name],
    ) -> Result<(), UnificationError> {
        // Even equal inferred result types cannot skip this query: a term's
        // internal applications and annotations may require forbidden delta.
        // Native type hints deliberately do not validate those arguments.
        let reducibility =
            crate::reducibility::table(&self.work.env).map_err(UnificationError::Reducibility)?;
        let unrestricted = std::collections::BTreeSet::new();
        let opaque_definitions =
            if self.budget.transparency == UnificationTransparency::SafeDefinitions {
                &unrestricted
            } else {
                reducibility.opaque_definitions()
            };
        self.meter.tick()?;
        self.kernel_checks += 1;
        match fln_kernel::check_type_with_unfolding(
            &self.work.env,
            parameters,
            value,
            expected,
            self.budget.kernel,
            fln_kernel::DefEqUnfolding {
                opaque_definitions,
                unfold_theorems: false,
                allow_unsafe: self.work.allow_unsafe,
            },
        ) {
            Outcome::Complete(Verdict::Accepted { .. }) => self.meter.tick(),
            Outcome::Complete(Verdict::Rejected { .. }) => {
                Err(UnificationError::Deferred(target.unresolved()))
            }
            outcome => Err(UnificationError::ConversionCheck {
                outcome: Box::new(outcome),
            }),
        }
    }

    pub(super) fn assignment_type_equation(
        &mut self,
        expected: &Expr,
        value: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Equation>, UnificationError> {
        let expected = self.instantiate(expected)?;
        let value = self.instantiate(value)?;
        // A closed type with a value holding no universe hole — and referencing no
        // local whose declared type/value still holds an expression or universe
        // hole — needs no type synthesis: the K1 verdict stands. A value with a
        // universe hole (`?α : Type := PUnit.{?u+1}`) or a local whose declared
        // type still has a hole (`?β' : Type u := β` where `β : Sort ?u2`) is
        // checked with that hole generalized, which no closed type survives; the
        // pin's `checkTypesAndAssign` unifies the two types first (`Type u =?=
        // Sort ?u2` assigns `?u2 := u + 1`).
        let mut needs_synthesis =
            expected.has_expr_mvar() || expected.has_level_mvar() || value.has_level_mvar();
        if !needs_synthesis && value.has_fvar() {
            let fvars = self.scan(&value)?.fvars;
            for decl in locals.decls() {
                if !fvars.contains(&decl.id) {
                    continue;
                }
                if decl.type_.has_expr_mvar() || decl.type_.has_level_mvar() {
                    let ty = self.instantiate(&decl.type_)?;
                    if ty.has_expr_mvar() || ty.has_level_mvar() {
                        needs_synthesis = true;
                        break;
                    }
                }
                if let Some(decl_val) = &decl.value
                    && (decl_val.has_expr_mvar() || decl_val.has_level_mvar())
                {
                    let val = self.instantiate(decl_val)?;
                    if val.has_expr_mvar() || val.has_level_mvar() {
                        needs_synthesis = true;
                        break;
                    }
                }
            }
        }
        // A bare residual alias against a closed target validates universally
        // unless `infer_alias_levels` opts into Lean's `checkTypesAndAssign`
        // universe-equation inference (`?α : Type u := ?β` with `?β : Type ?u1`
        // infers `?u1 := u`). Compound values always inspect nested holes so
        // their result type can be inferred.
        if !needs_synthesis && value.has_expr_mvar() {
            let mut term = &value;
            while let ExprNode::MData { expr, .. } = term.node() {
                self.meter.node()?;
                term = expr;
            }
            if let ExprNode::MVar { id } = term.node() {
                if !self.budget.infer_alias_levels {
                    return Ok(None);
                }
                if let Some(decl) = self.work.mvars.get_decl(id)
                    && decl.type_.has_level_mvar()
                {
                    let ty = self.instantiate(&decl.type_.clone())?;
                    if ty.has_level_mvar() {
                        needs_synthesis = true;
                    }
                }
            } else {
                for id in self.work.mvars.collect_mvars(&value) {
                    self.meter.node()?;
                    if let Some(decl) = self.work.mvars.get_decl(&id)
                        && (decl.type_.has_level_mvar() || decl.type_.has_expr_mvar())
                    {
                        let ty = self.instantiate(&decl.type_.clone())?;
                        if ty.has_level_mvar() || ty.has_expr_mvar() {
                            needs_synthesis = true;
                            break;
                        }
                    }
                }
            }
        }
        if !needs_synthesis {
            // Preserve the existing K1 verdict for a closed ill-typed value.
            // Do not make every ordinary assignment pay for type synthesis.
            return Ok(None);
        }
        self.value_type_equation(&expected, &value, locals)
    }

    /// A HasType row may constrain holes in the value's declared type even
    /// when the expected type is closed. Unlike assignment hints it cannot
    /// skip synthesis just because that expected type contains no holes.
    pub(super) fn value_type_equation(
        &mut self,
        expected: &Expr,
        value: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Equation>, UnificationError> {
        let expected = self.instantiate(expected)?;
        let inferred = match self.assignment_value_type(value, locals) {
            // An unavailable approximation is not a failed typing judgment.
            // Final assignment checking will retain unresolved obligations.
            Err(UnificationError::Deferred(_)) => None,
            result => result?,
        };
        let Some(inferred) = inferred else {
            return Ok(None);
        };
        self.scan(&inferred)?;
        if same_terms(&expected, &inferred, &mut self.meter)? {
            return Ok(None);
        }
        for _ in locals.decls() {
            self.meter.node()?;
        }
        Ok(Some((expected, inferred, locals.clone())))
    }

    /// Retry after assignments reveal formerly blocked function/sort shapes.
    /// The caller gates this once per assignment generation, so an unsupported
    /// hint cannot reschedule itself indefinitely. Candidate declaration order
    /// is the assignment ledger's order, never hash-map iteration order.
    ///
    /// Nested congruence subtrials pass their entry `start` index so they only
    /// check assignments introduced within the subtrial and cannot re-emit an
    /// outer assignment's typing equation that is already being solved above.
    pub(super) fn retry_assignment_types_from(
        &mut self,
        start: usize,
    ) -> Result<VecDeque<Equation>, UnificationError> {
        let mut equations = VecDeque::new();
        for index in start..self.assigned.len() {
            self.meter.node()?;
            let id = self.assigned[index].clone();
            let declaration = self.work.mvars.get_decl(&id).ok_or_else(|| {
                UnificationError::Deferred(UnificationDeferred::UnknownMetavariable(id.clone()))
            })?;
            let value = self.work.mvars.get_assigned_expr(&id).ok_or_else(|| {
                UnificationError::Deferred(UnificationDeferred::UnresolvedAssignmentType(
                    id.clone(),
                ))
            })?;
            // Charge the owned context snapshot before making it. Inference
            // opens binders privately; its fresh locals cannot escape this scope.
            for _ in declaration.lctx.decls() {
                self.meter.node()?;
            }
            let expected = declaration.type_.clone();
            let value = value.clone();
            let locals = declaration.lctx.clone();
            if let Some(equation) = self.assignment_type_equation(&expected, &value, &locals)? {
                equations.push_back(equation);
            }
        }
        Ok(equations)
    }

    /// Infer a necessary type for lambdas, dependent Pis and reducible terms.
    /// This is NOT a typing judgment: neutral application hints do not validate
    /// arguments, and zeta/beta hints may discard subterms. The original assigned
    /// value and the inferred type still pass the ordinary K1 barrier together.
    /// No new declaration, local-context mutation or hole assignment occurs here.
    pub(super) fn assignment_value_type(
        &mut self,
        value: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        // Mirror the pin's `withInferTypeConfig` (`Lean/Meta/InferType.lean:228-254`):
        // type inference runs at `withAtLeastTransparency .default` so projections
        // through semireducible structure aliases (e.g. `NonemptyType := Subtype ...`)
        // still type-check during `Instances`-transparency unification, and never
        // unfolds a `Const` head before reading its declared type.
        let saved_transparency = self.budget.transparency;
        self.budget.transparency = saved_transparency.max(UnificationTransparency::Default);
        let result = self.assignment_value_type_inner(value, locals);
        self.budget.transparency = saved_transparency;
        result
    }

    fn assignment_value_type_inner(
        &mut self,
        value: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<Expr>, UnificationError> {
        for _ in locals.decls() {
            self.meter.node()?;
        }
        let mut context = locals.clone();
        let mut current = value.clone();
        let mut frames = Vec::new();
        'infer: loop {
            self.meter.node()?;
            current = self.instantiate(&current)?;
            while let ExprNode::MData { expr, .. } = current.node() {
                self.meter.node()?;
                current = expr.clone();
            }
            let mut inferred = match current.node() {
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    binder_info,
                    body,
                } => {
                    let id = self.fresh()?;
                    let domain = self.instantiate(binder_type)?;
                    let opened = self.substitute(body, &Expr::fvar(id.clone()))?;
                    let checkpoint = context.len();
                    context.add_param(
                        id.clone(),
                        binder_name.clone(),
                        domain.clone(),
                        *binder_info,
                    );
                    frames.push(TypeFrame::Lambda {
                        id,
                        name: binder_name.clone(),
                        domain,
                        style: *binder_info,
                        checkpoint,
                    });
                    current = opened;
                    continue 'infer;
                }
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    binder_info,
                    body,
                } => {
                    frames.push(TypeFrame::PiDomain {
                        name: binder_name.clone(),
                        domain: binder_type.clone(),
                        body: body.clone(),
                        style: *binder_info,
                    });
                    current = binder_type.clone();
                    continue 'infer;
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    let id = self.fresh()?;
                    let opened = self.substitute(body, &Expr::fvar(id.clone()))?;
                    let checkpoint = context.len();
                    context.add_let(id.clone(), id.0.clone(), type_.clone(), value.clone());
                    frames.push(TypeFrame::Let {
                        id,
                        value: value.clone(),
                        checkpoint,
                    });
                    current = opened;
                    continue 'infer;
                }
                ExprNode::App { f, a } => {
                    frames.push(TypeFrame::Application(a.clone()));
                    current = f.clone();
                    continue 'infer;
                }
                ExprNode::Sort { level } => Expr::sort(
                    Level::succ(level.clone()).map_err(|_| UnificationError::ExpressionScope)?,
                ),
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let Some(receiver) = self.eta_neutral_type(expr, &context)? else {
                        return Ok(None);
                    };
                    let Some(field) =
                        self.eta_projection_type(receiver, struct_name, *idx, expr, &context)?
                    else {
                        return Ok(None);
                    };
                    self.instantiate(&field)?
                }
                _ => {
                    // InferType may open a function or projection receiver at
                    // Default. Leave the result for checkTypesAndAssign to
                    // compare at its own (possibly stricter) transparency.
                    let Some(type_) = self.declared_head_type(&current, &context)? else {
                        return Ok(None);
                    };
                    self.instantiate(&type_)?
                }
            };
            while let Some(frame) = frames.pop() {
                self.meter.node()?;
                match frame {
                    TypeFrame::Lambda {
                        id,
                        name,
                        domain,
                        style,
                        checkpoint,
                    } => {
                        self.scan(&inferred)?;
                        inferred = inferred
                            .abstract_fvar(&id, 0)
                            .map_err(|_| UnificationError::ExpressionScope)?;
                        inferred = Expr::forall_e(name, domain, inferred, style);
                        context.truncate(checkpoint);
                    }
                    TypeFrame::PiDomain {
                        name,
                        domain,
                        body,
                        style,
                    } => {
                        inferred = self.whnf(&inferred, &context)?;
                        let ExprNode::Sort { level } = inferred.node() else {
                            return Ok(None);
                        };
                        let id = self.fresh()?;
                        let opened = self.substitute(&body, &Expr::fvar(id.clone()))?;
                        let checkpoint = context.len();
                        context.add_param(id, name, domain, style);
                        frames.push(TypeFrame::PiBody {
                            domain_level: level.clone(),
                            checkpoint,
                        });
                        current = opened;
                        continue 'infer;
                    }
                    TypeFrame::PiBody {
                        domain_level,
                        checkpoint,
                    } => {
                        inferred = self.whnf(&inferred, &context)?;
                        let ExprNode::Sort { level } = inferred.node() else {
                            return Ok(None);
                        };
                        // Pi is impredicative in Prop: use smart imax (matching
                        // pinned `mkLevelIMax'`), never defaulting an unknown
                        // codomain universe to zero.
                        let level = Level::try_smart_imax(domain_level, level.clone())
                            .map_err(|_| UnificationError::ExpressionScope)?;
                        // Preserve the kernel's nested IMax construction in
                        // the inferred type. Solver-only distribution is valid
                        // for conversion but can change the type's kernel
                        // normal form when an unresolved guard later becomes
                        // the domain universe (including Prop). The pin's own
                        // normal form is taken once, for the whole telescope
                        // (`inferForallType`, `src/Lean/Meta/InferType.lean:185`).
                        let inner = matches!(frames.last(), Some(TypeFrame::PiBody { .. }));
                        inferred = Expr::sort(if inner { level } else { level.normalize() });
                        context.truncate(checkpoint);
                    }
                    TypeFrame::Let {
                        id,
                        value,
                        checkpoint,
                    } => {
                        self.scan(&inferred)?;
                        let body = inferred
                            .abstract_fvar(&id, 0)
                            .map_err(|_| UnificationError::ExpressionScope)?;
                        context.truncate(checkpoint);
                        inferred = self.substitute(&body, &value)?;
                    }
                    TypeFrame::Application(argument) => {
                        let type_ = self.whnf(&inferred, &context)?;
                        let ExprNode::ForallE { body, .. } = type_.node() else {
                            return Ok(None);
                        };
                        inferred = self.substitute(body, &argument)?;
                    }
                }
            }
            self.scan(&inferred)?;
            return Ok(Some(inferred));
        }
    }
}
