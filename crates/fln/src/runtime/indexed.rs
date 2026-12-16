//! Erase supported indices and value parameters from runtime *types*. A
//! supported family has one uniform layout at fixed type parameters: like the
//! pinned compiler, a constructor object stores only its fields. Value-index
//! arguments remain strict computations; Type-index arguments have inert slots
//! in generated folds. Both checkers see every original application.
use super::*;
use fln_core::expr::FVarId;
use fln_core::level::Level;
use fln_env::constants::InductiveVal;
use std::collections::HashMap;

pub(super) mod cache;

/// Stands for an unknown value parameter while a family or constructor
/// telescope is opened. A free variable selects no reduction, so a type still
/// mentioning it after runtime erasure depends on the parameter's actual value
/// and has no uniform representation. It never reaches executable code.
pub(super) fn pending_parameter() -> Expr {
    Expr::fvar(FVarId(name("_fln_runtime_value_parameter")))
}

/// The logical index telescope remains intact for motive checks. Only a
/// validated Type index has an inert native domain; scalar index domains and
/// arguments are unchanged. Keeping its slot preserves the checked index
/// order without making a type expression into an executable value.
pub(super) fn runtime_index_domain(domain: &Expr) -> Expr {
    if matches!(domain.node(), ExprNode::Sort { .. }) {
        proofs::erased_type()
    } else {
        domain.clone()
    }
}

pub(super) fn runtime_index_argument(domain: &Expr, argument: &Expr) -> Expr {
    if matches!(domain.node(), ExprNode::Sort { .. }) {
        proofs::erased_value()
    } else {
        argument.clone()
    }
}

impl Preparation<'_> {
    /// The canonical erased argument of a value parameter in a runtime type.
    /// It is not a term of the logical environment and is never evaluated; a
    /// layout keyed by it serves every value of that parameter.
    pub(super) fn erased_parameter(&self) -> Result<Expr, IngressError> {
        let erased = name("_fln_runtime_erased_parameter");
        if self.environment.contains(&erased) {
            return Err(unsupported("runtime erased parameter name collision"));
        }
        Ok(Expr::const_(erased, vec![]))
    }

    /// Open an admitted family's parameter telescope. A static type parameter
    /// is instantiated with its argument. Every other parameter is a value
    /// parameter; its argument is never inspected, normalized or evaluated
    /// here, and the pending marker stands for it. Returns the per-parameter
    /// value flags and the remaining index telescope.
    fn parameter_telescope(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Option<(Vec<bool>, Expr)>, IngressError> {
        // Nesting changes the recursor's motive group, not this family's
        // parameter telescope. Uniformity is still established by the field
        // and index checks before representation discovery publishes a layout.
        if family.is_unsafe
            || family.base.level_params.len() != levels.len()
            || family.num_params as usize != parameters.len()
        {
            return Ok(None);
        }
        let pending = pending_parameter();
        let mut type_ =
            self.universe_instance(&family.base.type_, &family.base.level_params, levels)?;
        let mut values = Vec::new();
        for parameter in parameters {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            let value = !self.type_parameter(binder_type)?;
            type_ = self.substitution(body, if value { &pending } else { parameter })?;
            reserve(&mut values, self.limits.max_context_depth)?;
            values.push(value);
        }
        Ok(Some((values, type_)))
    }

    /// Value-parameter flags of an admitted *data* family. A proposition keeps
    /// its original syntax: its inhabitants are erased proofs, never layouts.
    pub(super) fn value_parameters(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Option<Vec<bool>>, IngressError> {
        let Some((values, mut type_)) = self.parameter_telescope(family, levels, parameters)?
        else {
            return Ok(None);
        };
        for _ in 0..family.num_indices {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE { body, .. } = normal.node() else {
                return Ok(None);
            };
            type_ = body.clone();
        }
        let sort = self.type_head(&type_)?;
        Ok(
            matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero())
                .then_some(values),
        )
    }

    /// Replace each value-parameter argument of a data family with the erased
    /// marker, without inspecting it. Static propositions and predicates use
    /// the same canonical arguments as function specialization, so a supplied
    /// motive and its specialized recursor retain exactly the same carrier.
    /// Other static type arguments keep their actual representation.
    pub(super) fn runtime_parameters(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Option<Vec<Expr>>, IngressError> {
        let Some(values) = self.value_parameters(family, levels, parameters)? else {
            return Ok(None);
        };
        let erased = self.erased_parameter()?;
        let pending = pending_parameter();
        let mut type_ =
            self.universe_instance(&family.base.type_, &family.base.level_params, levels)?;
        let mut result = Vec::new();
        for (parameter, value) in parameters.iter().zip(values) {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            let parameter = if value {
                erased.clone()
            } else {
                self.erased_proposition_argument_in_scope(binder_type)?
                    .unwrap_or_else(|| parameter.clone())
            };
            // A later predicate may depend on earlier static parameters. A
            // runtime value stays unresolved; it must not fabricate a closed
            // domain for a genuinely value-dependent type argument.
            type_ = self.substitution(body, if value { &pending } else { &parameter })?;
            reserve(&mut result, self.limits.max_application_args)?;
            result.push(parameter);
        }
        Ok(Some(result))
    }

    /// The runtime type selecting a constructor's or recursor's layout. Value
    /// arguments are erased before any normalization, so a computed parameter
    /// is neither unfolded into a layout key nor evaluated. A family that is
    /// not supported data keeps its original application, and its refusal.
    pub(super) fn runtime_family(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Expr, IngressError> {
        let parameters = match self.runtime_parameters(family, levels, parameters)? {
            Some(parameters) => parameters,
            None => parameters.to_vec(),
        };
        let mut source = Expr::const_(family.base.name.clone(), levels.to_vec());
        for parameter in parameters {
            self.tick()?;
            source = Expr::app(source, parameter);
        }
        Ok(source)
    }

    /// Index domains are independent scalars or Type sorts. A domain
    /// depending on an earlier index or a value parameter is
    /// not layout evidence. This discovery is deliberately nonrecursive: it
    /// cannot start discovering the family whose layout is being built. The
    /// original domains are retained for checked motive comparisons.
    pub(super) fn index_domains(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Option<Vec<Expr>>, IngressError> {
        let Some((_, mut type_)) = self.parameter_telescope(family, levels, parameters)? else {
            return Ok(None);
        };
        let mut domains = Vec::new();
        for _ in 0..family.num_indices {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            let domain = self.normalize_type(binder_type)?;
            let type_index =
                matches!(domain.node(), ExprNode::Sort { level } if level.is_never_zero());
            if domain.has_loose_bvars()
                || domain.has_fvar()
                || (!type_index
                    && !matches!(
                        executable_value_type(&domain, &self.value_types),
                        Some((ValueType::Nat | ValueType::Bool | ValueType::String, _))
                    ))
            {
                return Ok(None);
            }
            reserve(&mut domains, self.limits.max_context_depth)?;
            domains.push(domain);
            // Do not substitute a fabricated value. Any dependence on a prior
            // index remains loose and is rejected by the next domain check.
            type_ = body.clone();
        }
        let sort = self.type_head(&type_)?;
        Ok(
            matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero())
                .then_some(domains),
        )
    }

    /// Separate from logical type normalization and proof classification. The
    /// postorder is heap-backed and memoized; erased indices are never traversed
    /// or normalized, so a large index expression cannot expand into a layout.
    pub(super) fn erase_data_indices(&mut self, input: &Expr) -> Result<Expr, IngressError> {
        cache::erase_data_indices(self, input)
    }

    fn erase_data_indices_uncached(&mut self, input: &Expr) -> Result<Expr, IngressError> {
        enum Work {
            Enter(Expr),
            Finish(Expr, Expr),
            Alias(Expr, Expr),
        }
        let mut work = vec![Work::Enter(input.clone())];
        let mut done = HashMap::<Expr, Expr>::new();
        while let Some(task) = work.pop() {
            self.tick()?;
            match task {
                Work::Enter(source) => {
                    if done.contains_key(&source) {
                        continue;
                    }
                    let mut normal = self.type_head(&source)?;
                    let (head, args) = self.spine(&normal)?;
                    let decision = self.decision_representation(&head, &args)?;
                    if let Some(decision) = &decision {
                        normal = decision.clone();
                    }
                    if let Some(carrier) = self.quotient_carrier(&head, &args)? {
                        // A quotient has its carrier's representation. Reenter
                        // the same worklist so nested quotients/data/functions
                        // do not create recursive host calls or visit relations.
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Alias(source, carrier.clone()));
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Enter(carrier));
                        continue;
                    }
                    // Keep the checked Decidable representative selected above;
                    // generic predicate erasure must not replace its carrier.
                    if decision.is_none()
                        && let ExprNode::Const { name, levels } = head.node()
                        && let Some(ConstantInfo::Induct(family)) = self.environment.find(name)
                        && args.len()
                            == (family.num_params as usize)
                                .saturating_add(family.num_indices as usize)
                        && let Some(parameters) = self.runtime_parameters(
                            family,
                            levels,
                            &args[..family.num_params as usize],
                        )?
                    {
                        // Value parameters and supported indices are erased before
                        // their children are visited: neither is traversed or
                        // normalized, so a computed argument never expands here.
                        let erase_indices = family.num_indices != 0
                            && self.index_domains(family, levels, &parameters)?.is_some();
                        if erase_indices
                            || parameters.as_slice() != &args[..family.num_params as usize]
                        {
                            let indices = if erase_indices {
                                &[][..]
                            } else {
                                &args[family.num_params as usize..]
                            };
                            normal = parameters
                                .into_iter()
                                .chain(indices.iter().cloned())
                                .fold(head.clone(), Expr::app);
                        }
                    }
                    // Head reduction can rebuild an unchanged application
                    // spine. Keep its original allocation so an unchanged
                    // nested argument remains shared with its parent.
                    if normal == source {
                        normal = source.clone();
                    }
                    reserve(&mut work, self.limits.max_nodes)?;
                    work.push(Work::Finish(source, normal.clone()));
                    let mut push = |child: &Expr| -> Result<(), IngressError> {
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Enter(child.clone()));
                        Ok(())
                    };
                    match normal.node() {
                        ExprNode::App { f, a } => {
                            push(a)?;
                            push(f)?;
                        }
                        ExprNode::ForallE {
                            binder_type, body, ..
                        }
                        | ExprNode::Lam {
                            binder_type, body, ..
                        } => {
                            push(body)?;
                            push(binder_type)?;
                        }
                        _ => {}
                    }
                }
                Work::Alias(source, carrier) => {
                    let value = done
                        .get(&carrier)
                        .cloned()
                        .ok_or_else(|| unsupported("indexed type alias postorder"))?;
                    done.try_reserve(1)
                        .map_err(|_| IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: done.len().saturating_add(1),
                        })?;
                    done.insert(source, value);
                }
                Work::Finish(source, normal) => {
                    let child = |e: &Expr| {
                        done.get(e)
                            .cloned()
                            .ok_or_else(|| unsupported("indexed type postorder"))
                    };
                    let (value, changed) = match normal.node() {
                        ExprNode::App { f, a } => {
                            let function = child(f)?;
                            let argument = child(a)?;
                            let changed = function != *f || argument != *a;
                            let value = if changed {
                                Expr::app(function, argument)
                            } else {
                                normal.clone()
                            };
                            (value, changed)
                        }
                        ExprNode::ForallE {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let domain = child(binder_type)?;
                            let result = child(body)?;
                            let changed = domain != *binder_type || result != *body;
                            let value = if changed {
                                Expr::forall_e(binder_name.clone(), domain, result, *binder_info)
                            } else {
                                normal.clone()
                            };
                            (value, changed)
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let domain = child(binder_type)?;
                            let result = child(body)?;
                            let changed = domain != *binder_type || result != *body;
                            let value = if changed {
                                Expr::lam(binder_name.clone(), domain, result, *binder_info)
                            } else {
                                normal.clone()
                            };
                            (value, changed)
                        }
                        _ => (normal.clone(), false),
                    };
                    // An earlier type parameter can itself carry an erased
                    // value index. Canonicalizing a later predicate before
                    // visiting that parameter leaves its domain open, so the
                    // predicate cannot yet be replaced by its inert closed
                    // representative. Revisit only a complete data-family
                    // application whose children changed. The heap worklist
                    // closes those domains before selecting a layout; it
                    // never evaluates the removed index or any dictionary
                    // field, and genuinely value-dependent types stay open.
                    if changed && matches!(value.node(), ExprNode::App { .. }) {
                        let (head, args) = self.spine(&value)?;
                        if let ExprNode::Const { name, .. } = head.node()
                            && let Some(ConstantInfo::Induct(family)) = self.environment.find(name)
                            && args.len()
                                == (family.num_params as usize)
                                    .saturating_add(family.num_indices as usize)
                        {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Alias(source, value.clone()));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Enter(value));
                            continue;
                        }
                    }
                    done.try_reserve(1)
                        .map_err(|_| IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: done.len().saturating_add(1),
                        })?;
                    done.insert(source, value);
                }
            }
        }
        done.remove(input)
            .ok_or_else(|| unsupported("indexed type result"))
    }
}

impl Preparation<'_> {
    /// Leading canonical HEq hypotheses may identify a Type-valued index with
    /// the returned type. Retain that relation before proof erasure removes
    /// its endpoints. A computed result such as List A is not an index itself.
    pub(super) fn refined_index_motive(
        &mut self,
        motive: &Expr,
        num_indices: usize,
    ) -> Result<Option<usize>, IngressError> {
        let mut result = motive.clone();
        let mut indices = Vec::new();
        for position in 0..=num_indices {
            self.tick()?;
            let normal = self.type_head(&result)?;
            let ExprNode::Lam {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            if position < num_indices {
                reserve(&mut indices, self.limits.max_context_depth)?;
                indices.push(binder_type.clone());
            }
            result = body.clone();
        }
        let mut hypotheses = Vec::new();
        loop {
            self.tick()?;
            let normal = self.type_head(&result)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                break;
            };
            let (head, arguments) = self.spine(binder_type)?;
            if !matches!(head.node(), ExprNode::Const { name: n, levels }
                if n == &name("HEq") && levels.len() == 1)
                || arguments.len() != 4
            {
                break;
            }
            reserve(&mut hypotheses, self.limits.max_context_depth)?;
            hypotheses.push(arguments);
            result = body.clone();
        }
        let count = hypotheses.len();
        for index in 0..count {
            let index = u32::try_from(index).map_err(|_| unsupported("motive proof arity"))?;
            if result.has_loose_bvar(index) {
                return Ok(None);
            }
        }
        for (proof, arguments) in hypotheses.into_iter().enumerate() {
            for (position, domain) in indices.iter().enumerate() {
                self.tick()?;
                if !matches!(domain.node(), ExprNode::Sort { level } if level.is_never_zero())
                    || arguments[0] != *domain
                    || arguments[2] != *domain
                {
                    continue;
                }
                let index = num_indices.saturating_sub(position).saturating_add(proof);
                let index = u32::try_from(index).map_err(|_| unsupported("motive index arity"))?;
                let index = Expr::bvar(index).map_err(|_| unsupported("motive index scope"))?;
                let other = if arguments[1] == index {
                    &arguments[3]
                } else if arguments[3] == index {
                    &arguments[1]
                } else {
                    continue;
                };
                let depth =
                    u32::try_from(count - proof).map_err(|_| unsupported("motive proof arity"))?;
                if self.lift(other, depth)? != result {
                    continue;
                }
                if !self.heterogeneous_equality_family_checked {
                    if !crate::source_intrinsics::heterogeneous_equality_family_matches(
                        self.environment,
                        &mut self.visited,
                        self.limits,
                    )? {
                        return Err(unsupported("noncanonical heterogeneous equality family"));
                    }
                    self.heterogeneous_equality_family_checked = true;
                }
                return Ok(Some(count));
            }
        }
        Ok(None)
    }

    /// Compare two normalized runtime types structurally while equating
    /// definitionally equal universe levels (for example `max 1 1` and `1`).
    /// Metered, heap-iterative, and keyed by exact syntax (FL-INV-01/07).
    pub(super) fn same_type_up_to_level_norm(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, IngressError> {
        self.tick()?;
        if left == right {
            return Ok(true);
        }
        let mut work = vec![(left.clone(), right.clone())];
        let mut seen = HashSet::new();
        while let Some((a, b)) = work.pop() {
            self.tick()?;
            if a == b {
                continue;
            }
            let key = (a.clone(), b.clone());
            if seen.contains(&key) {
                continue;
            }
            let observed = seen.len().saturating_add(1);
            if observed > self.limits.max_nodes {
                return Err(IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    limit: self.limits.max_nodes,
                    observed,
                });
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: observed,
                })?;
            seen.insert(key);
            let mut push = |x: &Expr, y: &Expr| -> Result<(), IngressError> {
                reserve(&mut work, self.limits.max_nodes)?;
                work.push((x.clone(), y.clone()));
                Ok(())
            };
            match (a.node(), b.node()) {
                (ExprNode::Sort { level: x }, ExprNode::Sort { level: y }) => {
                    if x.normalize_fixpoint() != y.normalize_fixpoint() {
                        return Ok(false);
                    }
                }
                (
                    ExprNode::Const {
                        name: xn,
                        levels: xl,
                    },
                    ExprNode::Const {
                        name: yn,
                        levels: yl,
                    },
                ) => {
                    if xn != yn || xl.len() != yl.len() {
                        return Ok(false);
                    }
                    for (x, y) in xl.iter().zip(yl) {
                        self.tick()?;
                        if x != y && x.normalize_fixpoint() != y.normalize_fixpoint() {
                            return Ok(false);
                        }
                    }
                }
                (ExprNode::App { f: xf, a: xa }, ExprNode::App { f: yf, a: ya }) => {
                    push(xa, ya)?;
                    push(xf, yf)?;
                }
                (
                    ExprNode::Lam {
                        binder_type: xt,
                        body: xb,
                        binder_info: xi,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: yt,
                        body: yb,
                        binder_info: yi,
                        ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        binder_type: xt,
                        body: xb,
                        binder_info: xi,
                        ..
                    },
                    ExprNode::ForallE {
                        binder_type: yt,
                        body: yb,
                        binder_info: yi,
                        ..
                    },
                ) => {
                    if xi != yi {
                        return Ok(false);
                    }
                    push(xb, yb)?;
                    push(xt, yt)?;
                }
                (
                    ExprNode::LetE {
                        type_: xt,
                        value: xv,
                        body: xb,
                        non_dep: xn,
                        ..
                    },
                    ExprNode::LetE {
                        type_: yt,
                        value: yv,
                        body: yb,
                        non_dep: yn,
                        ..
                    },
                ) => {
                    if xn != yn {
                        return Ok(false);
                    }
                    push(xb, yb)?;
                    push(xv, yv)?;
                    push(xt, yt)?;
                }
                (
                    ExprNode::Proj {
                        struct_name: xs,
                        idx: xi,
                        expr: xe,
                    },
                    ExprNode::Proj {
                        struct_name: ys,
                        idx: yi,
                        expr: ye,
                    },
                ) => {
                    if xs != ys || xi != yi {
                        return Ok(false);
                    }
                    push(xe, ye)?;
                }
                (
                    ExprNode::MData { data: xd, expr: xe },
                    ExprNode::MData { data: yd, expr: ye },
                ) => {
                    if xd != yd {
                        return Ok(false);
                    }
                    push(xe, ye)?;
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// A motive may return a checked Type index directly through the private
    /// boxed carrier. Other index dependencies must disappear after runtime
    /// erasure; a type computation over an index cannot select a layout here.
    pub(super) fn indexed_motive(
        &mut self,
        motive: &Expr,
        indices: &[Expr],
        family: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        let refinement = self.refined_index_motive(motive, indices.len())?;
        let mut result = motive.clone();
        for domain in indices.iter().chain(std::iter::once(family)) {
            self.tick()?;
            let normal = self.type_head(&result)?;
            let ExprNode::Lam {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            let erased_domain = self.erase_runtime_type(binder_type)?;
            if !self.same_type_up_to_level_norm(&erased_domain, domain)? {
                return Ok(None);
            }
            result = body.clone();
        }
        if let Some(count) = refinement {
            // Erase proof domains while the original index/major lambda
            // context is still available, then replace only the related
            // returned type. The result's own function domains stay boxed
            // inside the value, rather than becoming branch accumulators.
            let mut erased = self.erase_type_argument(motive, &[])?;
            for _ in 0..=indices.len() {
                self.tick()?;
                let ExprNode::Lam { body, .. } = erased.node() else {
                    return Ok(None);
                };
                erased = body.clone();
            }
            let mut proofs = Vec::new();
            for _ in 0..count {
                self.tick()?;
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = erased.node()
                else {
                    return Ok(None);
                };
                reserve(&mut proofs, self.limits.max_context_depth)?;
                proofs.push((binder_name.clone(), binder_type.clone(), *binder_info));
                erased = body.clone();
            }
            result = self.enable_boxed_type()?;
            for (name, domain, info) in proofs.into_iter().rev() {
                self.tick()?;
                result = Expr::forall_e(name, domain, result, info);
            }
        }
        result = self.erase_runtime_type(&result)?;
        if let ExprNode::BVar { idx } = result.node()
            && let Some(position) = indices.len().checked_sub(*idx as usize)
            && let Some(domain) = indices.get(position)
            && matches!(domain.node(), ExprNode::Sort { level } if level.is_never_zero())
        {
            // The major is #0, so only #1..=#indices can name an index.
            // The complete admitted telescope above established its Type
            // domain. No type or runtime index expression is evaluated.
            return self.enable_boxed_type().map(Some);
        }
        let count = indices.len().saturating_add(1);
        for index in 0..count {
            self.tick()?;
            let index = u32::try_from(index).map_err(|_| unsupported("indexed motive arity"))?;
            if result.has_loose_bvar(index) {
                return Ok(None);
            }
        }
        for _ in 0..count {
            // There is no occurrence to replace; substitution only lowers the
            // remaining outer context by one. No index value is fabricated.
            result = self.substitution(&result, &nat::literal(0))?;
        }
        Ok(Some(result))
    }

    /// Open a constructor's parameter telescope at the supplied family prefix.
    /// Nested recursors retain logical indices inside static type arguments;
    /// erasing those to a layout key would lose the indices of recursive fields.
    /// `values` supplies each value parameter in order (a runtime value the
    /// caller threads), and any one not supplied is the pending marker, so
    /// nothing computed from it can reach executable code.
    pub(super) fn indexed_constructor_telescope(
        &mut self,
        family_type: &Expr,
        ctor: &records::ShapeConstructor,
        values: &[Expr],
    ) -> Result<Expr, IngressError> {
        let (head, args) = self.spine(family_type)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(unsupported("constructor family head"));
        };
        let Some(ConstantInfo::Induct(family)) = self.environment.find(name) else {
            return Err(unsupported("constructor family metadata"));
        };
        let flags = self
            .value_parameters(family, levels, &args)?
            .ok_or_else(|| unsupported("constructor parameter telescope"))?;
        let Some(ConstantInfo::Ctor(original)) = self.environment.find(&ctor.original) else {
            return Err(unsupported("constructor telescope metadata"));
        };
        let pending = pending_parameter();
        let mut supplied = values.iter();
        let mut type_ =
            self.universe_instance(&original.base.type_, &original.base.level_params, levels)?;
        for (arg, value) in args.iter().zip(flags) {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE { body, .. } = normal.node() else {
                return Err(unsupported("constructor parameter telescope"));
            };
            let replacement = if value {
                supplied.next().unwrap_or(&pending)
            } else {
                arg
            };
            type_ = self.substitution(body, replacement)?;
        }
        Ok(type_)
    }

    /// The runtime domains of a family's value parameters, by position. A
    /// child's index may be computed from one (a promoted index is), so a
    /// native recursion threads each as an unchanging runtime argument. A
    /// domain whose representation depends on an earlier value is refused.
    pub(super) fn value_parameter_domains(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
    ) -> Result<Option<Vec<(usize, Expr)>>, IngressError> {
        let Some(flags) = self.value_parameters(family, levels, parameters)? else {
            return Ok(None);
        };
        let pending = pending_parameter();
        let mut type_ =
            self.universe_instance(&family.base.type_, &family.base.level_params, levels)?;
        let mut domains = Vec::new();
        for (position, (parameter, value)) in parameters.iter().zip(flags).enumerate() {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            if value {
                let domain = self.erase_runtime_type(binder_type)?;
                if domain.has_fvar() || domain.has_loose_bvars() {
                    return Err(unsupported("value parameter representation"));
                }
                reserve(&mut domains, self.limits.max_context_depth)?;
                domains.push((position, domain));
            }
            type_ = self.substitution(body, if value { &pending } else { parameter })?;
        }
        Ok(Some(domains))
    }

    /// Recursive calls retain the actual indices from the admitted field type.
    /// Preceding constructor fields have already been rebound to projections.
    pub(super) fn indexed_field_arguments(
        &mut self,
        type_: &Expr,
        family: &Expr,
        domains: &[Expr],
    ) -> Result<Vec<Expr>, IngressError> {
        let normal = self.type_head(type_)?;
        let (head, args) = self.spine(&normal)?;
        let (family_head, parameters) = self.spine(family)?;
        if head != family_head
            || args.len() != parameters.len().saturating_add(domains.len())
            || self.erase_data_indices(&normal)? != *family
        {
            return Err(unsupported("dependent or function-valued indexed child"));
        }
        let mut indices = Vec::new();
        for (domain, index) in domains.iter().zip(&args[parameters.len()..]) {
            self.tick()?;
            // The pending marker is the only free variable in an opened
            // constructor telescope. An index computed from a value parameter
            // the caller does not thread has no runtime value here.
            let argument = runtime_index_argument(domain, index);
            if argument.has_fvar() {
                return Err(unsupported(
                    "index computed from an unthreaded value parameter",
                ));
            }
            reserve(&mut indices, self.limits.max_application_args)?;
            indices.push(argument);
        }
        Ok(indices)
    }
}

#[cfg(test)]
mod tests;
