//! Specialize a known staged callback at a checked call site rather than cast
//! it to a flat ABI. Literal lambdas are values: only their syntax is copied.
//! Every other supplied operand keeps one strict binding in source order.
use super::*;

mod computed;
mod instances;

enum PendingSlot {
    Binding(usize),
    Value { expr: Expr, created_at_depth: usize },
}

fn pending_is_identity(
    pending: &[PendingSlot],
    target_depth: usize,
    batch_start_depth: usize,
) -> bool {
    target_depth == batch_start_depth.saturating_add(pending.len())
        && pending.iter().enumerate().all(|(index, slot)| {
            matches!(slot, PendingSlot::Binding(slot_index) if *slot_index == batch_start_depth + index)
        })
}

impl Preparation<'_> {
    /// A dictionary whose complete construction is inert can be substituted
    /// locally even when its method lambdas capture already-bound values.
    /// Dynamic receivers remain runtime values, and caller-relative expressions
    /// never enter the global specialization cache.
    fn inert_instance_constructor(&mut self, input: &Expr) -> Result<Option<Expr>, IngressError> {
        let Some(value) = self.scoped_instance_factory_value(input)? else {
            return Ok(None);
        };
        let (head, _) = self.spine(&value)?;
        let constructor = matches!(head.node(), ExprNode::Const { name, .. }
            if matches!(self.environment.find(name), Some(ConstantInfo::Ctor(ctor))
                if !ctor.is_unsafe));
        Ok(constructor.then_some(value))
    }

    /// Typed identity lets can hide a literal consumer or callback after
    /// dictionary projection. Expose only lambda construction, its aliases,
    /// and checked administrative field selection. A computed initializer still
    /// takes the ordinary strict path. Retain each checked annotation at the
    /// real lambda's return stages before removing its administrative binding.
    pub(in crate::runtime) fn inert_callable(
        &mut self,
        input: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        let mut value = input.clone();
        let mut bindings = Vec::new();
        loop {
            self.tick()?;
            match value.node() {
                ExprNode::MData { expr, .. } => value = expr.clone(),
                ExprNode::LetE {
                    type_,
                    value: initializer,
                    body,
                    ..
                } => {
                    self.producer_depth(bindings.len().saturating_add(1))?;
                    reserve(&mut bindings, self.limits.max_context_depth)?;
                    bindings.push((type_.clone(), body.clone()));
                    value = initializer.clone();
                }
                ExprNode::Lam { .. } => {
                    let Some((type_, body)) = bindings.pop() else {
                        return Ok(Some(value));
                    };
                    let literal = self.annotate_callable_tail(&value, &type_)?;
                    value = self.substitution(&body, &literal)?;
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let Some(projected) = self.executable_projection(struct_name, *idx, expr)?
                    else {
                        return Ok(None);
                    };
                    value = projected;
                }
                ExprNode::App { .. } => {
                    let (head, arguments) = self.spine(&value)?;
                    let selected = match self.projection_call(&head, &arguments)? {
                        Some(projected) => Some(projected),
                        None => self.static_callable_instance(&head, &arguments)?,
                    };
                    let Some(projected) = selected else {
                        return Ok(None);
                    };
                    value = projected;
                }
                _ => return Ok(None),
            }
        }
    }

    /// A global method applied only to its checked static arguments is still
    /// lambda construction. Expose the existing specialization's literal body
    /// before an administrative alias registers a flat wrapper around it. Any
    /// runtime operand or computed initializer keeps the ordinary strict path.
    fn static_callable_instance(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        if !matches!(self.environment.find(name),
            Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe)
        {
            return Ok(None);
        }
        // A native diagnostic applied only to its static result type is an
        // inert callable too, but its logical continuation body is not its
        // executable implementation. Retain the checked effectful bridge
        // before specialization can copy that logical body into an alias.
        if let Some(diagnostic) = self.diagnostic_call(head, arguments)? {
            return Ok(Some(diagnostic));
        }
        if let Some(thunk) = self.thunk_call(head, arguments)? {
            return Ok(Some(thunk));
        }
        let Some(specialized) = self.specialize_call(head, arguments)? else {
            return Ok(None);
        };
        let (selected, runtime_arguments) = self.spine(&specialized)?;
        if !runtime_arguments.is_empty() {
            return Ok(None);
        }
        let ExprNode::Const {
            name: selected,
            levels,
        } = selected.node()
        else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let Some(definition) = self.specialized_definition(selected) else {
            return Ok(None);
        };
        if definition.safety != DefinitionSafety::Safe
            || !matches!(definition.value.node(), ExprNode::Lam { .. })
        {
            return Ok(None);
        }
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            name,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self.has_extern_attribute(name)? {
            return Ok(None);
        }
        let definition = self.normalize_definition_signature(&definition)?;
        self.annotate_callable_tail(&definition.value, &definition.base.type_)
            .map(Some)
    }

    /// Keep a known higher-order consumer visible until its actual callback
    /// operands are available. Strict producer prefixes remain outside the
    /// substituted literal, in their original order and evaluated once.
    /// This runs before either initializer or body registers local closures.
    pub(in crate::runtime) fn expose_callable_binding(
        &mut self,
        type_: &Expr,
        initializer: &Expr,
        body: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        let mut result = body;
        while let ExprNode::MData { expr, .. } = result.node() {
            self.tick()?;
            result = expr;
        }
        if matches!(result.node(), ExprNode::BVar { idx: 0 }) {
            // This binding is the checked type anchor of a returned closure.
            return Ok(None);
        }
        let mut value = initializer.clone();
        let mut prefix = Vec::new();
        loop {
            self.tick()?;
            if let Some(literal) = self.inert_callable(&value)? {
                value = literal;
                break;
            }
            match value.node() {
                ExprNode::MData { expr, .. } => value = expr.clone(),
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value: init,
                    body,
                    non_dep,
                } => {
                    self.producer_depth(prefix.len().saturating_add(1))?;
                    reserve(&mut prefix, self.limits.max_context_depth)?;
                    prefix.push((decl_name.clone(), type_.clone(), init.clone(), *non_dep));
                    value = body.clone();
                }
                ExprNode::App { .. } => {
                    let (head, args) = self.spine(&value)?;
                    let reduced = match self.projection_call(&head, &args)? {
                        Some(projected) => Some(projected),
                        None => match self.static_apply(&head, &args)? {
                            Some(applied) => Some(applied),
                            None => self.static_callable_instance(&head, &args)?,
                        },
                    };
                    let Some(reduced) = reduced else {
                        return Ok(None);
                    };
                    if reduced == value {
                        return Ok(None);
                    }
                    value = reduced;
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let Some(projected) = self.executable_projection(struct_name, *idx, expr)?
                    else {
                        return Ok(None);
                    };
                    value = projected;
                }
                ExprNode::Lam { .. } => break,
                _ => {
                    return Ok(None);
                }
            }
        }
        let depth = self.producer_depth(prefix.len())?;
        let shifted_type = self.lift(type_, depth)?;
        let mut selected = self.staged_callback(&value, &shifted_type)?;
        if !selected {
            let mut consumer = false;
            let mut remaining = self.type_head(&shifted_type)?;
            let mut lambda = value.clone();
            while let (
                ExprNode::Lam { body: next, .. },
                ExprNode::ForallE {
                    binder_type, body, ..
                },
            ) = (lambda.node(), remaining.node())
            {
                self.tick()?;
                // Ordinary first-order local functions retain shared closure
                // bindings. Only generic templates and actual callable
                // consumers need this call-site exposure.
                if self.type_parameter(binder_type)? {
                    selected = true;
                    break;
                }
                consumer |= !binder_type.has_loose_bvars()
                    && matches!(self.value_type(binder_type)?, Some(ValueType::Closure(_)));
                lambda = next.clone();
                remaining = self.type_head(body)?;
            }
            // A flat callback used as a value needs this outer checked type.
            // Inlining it into an ordinary global call recreates annotate_call's
            // input; inlining it into a local call loses its signature entirely.
            // Expose a consumer only when every runtime occurrence is called.
            selected |= consumer && self.only_callee_uses(body)?;
        }
        if !selected {
            return Ok(None);
        }
        let literal = self.annotate_callable_tail(&value, &shifted_type)?;
        let literal = self.retain_staged_callable_type(literal, &shifted_type)?;
        // Lifting a lambda keeps the bound function slot at zero while
        // shifting every outer capture beneath the retained strict prefix.
        let scoped_body = self.lift(
            &Expr::lam(
                Name::anonymous(),
                type_.clone(),
                body.clone(),
                BinderInfo::Default,
            ),
            depth,
        )?;
        let ExprNode::Lam { body, .. } = scoped_body.node() else {
            return Err(unsupported("known callback binding scope"));
        };
        let mut result = self.substitution(body, &literal)?;
        for (name, type_, value, non_dep) in prefix.into_iter().rev() {
            self.tick()?;
            result = Expr::let_e(name, type_, value, result, non_dep);
        }
        Ok(Some(result))
    }

    /// A staged literal may remain a value after substitution, for example as
    /// an argument to a local consumer. Its returned stages are annotated by
    /// `annotate_callable_tail`, but the outer stage needs its checked type as
    /// well. Keep an identity let which ordinary local registration consumes;
    /// known applications can still inspect the literal via `inert_callable`.
    pub(in crate::runtime) fn retain_staged_callable_type(
        &mut self,
        value: Expr,
        type_: &Expr,
    ) -> Result<Expr, IngressError> {
        if !self.staged_callback(&value, type_)? {
            return Ok(value);
        }
        let type_ = self.normalize_runtime_type(type_)?;
        let Some(result @ ValueType::Closure(_)) = self.value_type(&type_)? else {
            return Ok(value);
        };
        self.typed_callable_result(value, type_, result)
    }

    /// Substituting an inert function argument can forward it to a runtime
    /// consumer whose type is no longer available to expression preparation.
    /// Preserve the checked outer type at such value occurrences, including
    /// ordinary flat callbacks. Direct callee uses still expose their literal
    /// syntax, while staged callbacks retain their existing return annotations.
    pub(in crate::runtime) fn retain_substituted_callable_type(
        &mut self,
        value: Expr,
        type_: &Expr,
        body: &Expr,
    ) -> Result<Expr, IngressError> {
        if !self.type_parameter(type_)? {
            let type_ = self.normalize_runtime_type(type_)?;
            if let Some(result @ ValueType::Closure(_)) = self.value_type(&type_)?
                && !self.only_callee_uses(body)?
            {
                return self.typed_callable_result(value, type_, result);
            }
        }
        self.retain_staged_callable_type(value, type_)
    }

    fn only_callee_uses(&mut self, body: &Expr) -> Result<bool, IngressError> {
        let mut pending = vec![(body.clone(), 0usize, false)];
        let mut seen = std::collections::HashSet::new();
        let mut used = false;
        while let Some((expr, depth, callee)) = pending.pop() {
            self.tick()?;
            // The cached range includes every loose variable, including those
            // in types. If this slot is absent, the subtree cannot change the
            // answer. Still retain the original binder-depth refusals: only an
            // unsaturated structural height can prove every skipped descent
            // fits the checked context and the producer's u32 depth bound.
            let height = expr.approx_depth();
            if usize::try_from(expr.loose_bvar_range()).is_ok_and(|range| range <= depth)
                && height < u8::MAX
                && depth.checked_add(usize::from(height)).is_some_and(|end| {
                    end <= self.limits.max_context_depth && u32::try_from(end).is_ok()
                })
            {
                continue;
            }
            // A shared open subtree has the same answer only at the same
            // lexical depth and use position. Memoizing syntax alone could
            // hide an argument use after seeing that variable as a callee.
            let key = (expr.clone(), depth, callee);
            if seen.contains(&key) {
                continue;
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::Nodes,
                    requested: seen.len().saturating_add(1),
                })?;
            seen.insert(key);
            match expr.node() {
                ExprNode::BVar { idx } if usize::try_from(*idx).ok() == Some(depth) => {
                    if !callee {
                        return Ok(false);
                    }
                    used = true;
                }
                ExprNode::App { f, a } => {
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((a.clone(), depth, false));
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((f.clone(), depth, true));
                }
                ExprNode::Lam { body, .. } => {
                    let nested = depth.saturating_add(1);
                    self.producer_depth(nested)?;
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((body.clone(), nested, false));
                }
                ExprNode::LetE { value, body, .. } => {
                    let nested = depth.saturating_add(1);
                    self.producer_depth(nested)?;
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((body.clone(), nested, callee));
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((value.clone(), depth, false));
                }
                ExprNode::MData { expr, .. } => {
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((expr.clone(), depth, callee));
                }
                ExprNode::Proj { expr, .. } => {
                    reserve(&mut pending, self.limits.max_nodes)?;
                    pending.push((expr.clone(), depth, false));
                }
                // Binder domains and let annotations are checked source types,
                // not runtime value occurrences. Their erasure is unchanged.
                _ => {}
            }
        }
        Ok(used)
    }

    /// A checked polymorphic literal is a template whose type parameters must
    /// reach actual call sites before selecting a runtime closure interface.
    /// Inspect only its existing lambda prefix; computed code never becomes a
    /// literal merely because its result has a generic function type.
    fn generic_callable_literal(
        &mut self,
        input: &Expr,
        type_: &Expr,
    ) -> Result<bool, IngressError> {
        let mut value = input.clone();
        let mut type_ = self.type_head(type_)?;
        let mut depth = 0usize;
        loop {
            self.tick()?;
            if let ExprNode::MData { expr, .. } = value.node() {
                value = expr.clone();
                continue;
            }
            let (
                ExprNode::Lam {
                    binder_type, body, ..
                },
                ExprNode::ForallE {
                    binder_type: domain,
                    body: result,
                    ..
                },
            ) = (value.node(), type_.node())
            else {
                return Ok(false);
            };
            depth = depth.saturating_add(1);
            self.producer_depth(depth)?;
            if self.normalize_runtime_type(binder_type)? != self.normalize_runtime_type(domain)? {
                return Ok(false);
            }
            if self.type_parameter(domain)? {
                return Ok(true);
            }
            value = body.clone();
            type_ = self.type_head(result)?;
        }
    }

    pub(in crate::runtime) fn staged_callback(
        &mut self,
        input: &Expr,
        type_: &Expr,
    ) -> Result<bool, IngressError> {
        let Some(value) = self.inert_callable(input)? else {
            return Ok(false);
        };
        self.staged_callback_literal(value, type_)
    }

    fn staged_callback_literal(
        &mut self,
        mut value: Expr,
        type_: &Expr,
    ) -> Result<bool, IngressError> {
        let mut type_ = self.type_head(type_)?;
        let mut depth = 0usize;
        loop {
            self.tick()?;
            if let ExprNode::MData { expr, .. } = value.node() {
                value = expr.clone();
                continue;
            }
            let (ExprNode::Lam { body, .. }, ExprNode::ForallE { body: result, .. }) =
                (value.node(), type_.node())
            else {
                return Ok(depth != 0 && matches!(type_.node(), ExprNode::ForallE { .. }));
            };
            depth = depth.saturating_add(1);
            self.producer_depth(depth)?;
            value = body.clone();
            type_ = self.type_head(result)?;
        }
    }

    /// Known staged/polymorphic literals and scoped constructor records can
    /// be exposed to a safe consumer before closure conversion. This does
    /// not invent a generic runtime ABI or convert between closure interfaces.
    /// Opaque/dynamic callbacks are never reinterpreted, and strict producers
    /// are not inert lambdas. The normal FIR checker still sees every call.
    pub(super) fn specialize_staged_callback(
        &mut self,
        head: &Expr,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        if args.is_empty() {
            return Ok(None);
        }
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let definition = match self.environment.find(name) {
            Some(ConstantInfo::Defn(definition)) if definition.safety == DefinitionSafety::Safe => {
                Some(definition.clone())
            }
            Some(_) => None,
            None => self
                .specialized_definition(name)
                .filter(|definition| definition.safety == DefinitionSafety::Safe),
        };
        let Some(mut definition) = definition else {
            return Ok(None);
        };
        if definition.base.level_params.len() != levels.len()
            || levels
                .iter()
                .any(|level| level.has_mvar() || level.has_param())
        {
            return Ok(None);
        }
        if args.len() > self.limits.max_application_args {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ApplicationArguments,
                limit: self.limits.max_application_args,
                observed: args.len(),
            });
        }
        let mut candidate = false;
        for argument in args {
            self.tick()?;
            if matches!(
                argument.node(),
                ExprNode::Lam { .. }
                    | ExprNode::Const { .. }
                    | ExprNode::App { .. }
                    | ExprNode::Proj { .. }
                    | ExprNode::LetE { .. }
                    | ExprNode::MData { .. }
            ) {
                candidate = true;
                break;
            }
        }
        if !candidate {
            return Ok(None);
        }
        definition.base.type_ = self.universe_instance(
            &definition.base.type_,
            &definition.base.level_params,
            levels,
        )?;
        // Detect against original source types first. Ordinary flat callbacks
        // keep the existing catalog path and need no body/layout preparation.
        // Only Lam/MData constructors are read from the body here. Their shape
        // is unchanged by universe substitution, which can wait for selection.
        let mut type_ = definition.base.type_.clone();
        let mut pending_substs = Vec::new();
        let mut value = definition.value.clone();
        let mut selected = false;
        let mut cached_instance = None;
        let mut rejected_instances = Vec::new();
        let prof_on = std::env::var_os("FLN_DIAG_PROF").is_some();
        let sc0 = self.visited;
        let mut sc_inert = 0usize;
        let mut sc_vtype = 0usize;
        let mut sc_res_inst = 0usize;
        for (index, argument) in args.iter().enumerate() {
            self.tick()?;
            while let ExprNode::MData { expr, .. } = value.node() {
                self.tick()?;
                value = expr.clone();
            }
            if !matches!(type_.node(), ExprNode::ForallE { .. }) {
                if !pending_substs.is_empty() {
                    type_ = self.substitutions(&type_, &pending_substs)?;
                    pending_substs.clear();
                }
                type_ = self.type_head(&type_)?;
            }
            let (
                ExprNode::Lam { body: next, .. },
                ExprNode::ForallE {
                    binder_type, body, ..
                },
            ) = (value.node(), type_.node())
            else {
                break;
            };
            let binder_type = self.substitutions(binder_type, &pending_substs)?;
            let t0 = self.visited;
            if let Some(literal) = self.inert_callable(argument)? {
                selected = self.staged_callback_literal(literal.clone(), &binder_type)?
                    || self.generic_callable_literal(&literal, &binder_type)?;
            }
            sc_inert += self.visited - t0;
            let t0 = self.visited;
            // A proposition has no runtime value. Its statement alone says so; to look for a
            // representation would normalize everything it is about.
            let vtype_none = !selected
                && (self.rigid_sort_class(&binder_type, 0)? == Some(true)
                    || self.value_type(&binder_type)?.is_none());
            sc_vtype += self.visited - t0;
            if vtype_none {
                let t0 = self.visited;
                if let Some(instance) = self.residual_instance_constructor(argument)? {
                    selected = true;
                    cached_instance = Some((index, instance));
                } else {
                    reserve(&mut rejected_instances, self.limits.max_application_args)?;
                    rejected_instances.push(index);
                }
                sc_res_inst += self.visited - t0;
            }
            if selected {
                break;
            }
            reserve(&mut pending_substs, self.limits.max_application_args)?;
            pending_substs.push(argument.clone());
            type_ = body.clone();
            value = next.clone();
        }
        let sc1 = self.visited;
        if prof_on && sc1 - sc0 >= 50_000 {
            eprintln!(
                "[SC_PROF] detect name={} total={} inert={} vtype={} res_inst={} selected={}",
                name.to_display_string(),
                sc1 - sc0,
                sc_inert,
                sc_vtype,
                sc_res_inst,
                selected,
            );
        }
        if !selected {
            return Ok(None);
        }
        // Inlining removes this constant before executable catalog discovery.
        // Its selected extern policy must still be checked before using the body.
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            name,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self.has_extern_attribute(name)? {
            return Ok(None);
        }
        definition.value =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        definition.base.level_params.clear();
        let definition = self.normalize_definition_signature(&definition)?;
        self.inline_callback_arguments_with_cached(
            definition,
            args,
            cached_instance,
            &rejected_instances,
        )
    }

    fn inline_callback_arguments(
        &mut self,
        definition: DefinitionVal,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.inline_callback_arguments_with_cached(definition, args, None, &[])
    }

    fn materialize_pending(
        &mut self,
        pending: &[PendingSlot],
        target_depth: usize,
    ) -> Result<Vec<Expr>, IngressError> {
        let mut substs = Vec::new();
        for slot in pending {
            self.tick()?;
            let expr = match slot {
                PendingSlot::Binding(slot_index) => {
                    let index = target_depth
                        .checked_sub(slot_index.saturating_add(1))
                        .and_then(|value| u32::try_from(value).ok())
                        .ok_or_else(|| unsupported("callback consumer scope"))?;
                    Expr::bvar(index).map_err(|_| unsupported("callback consumer scope"))?
                }
                PendingSlot::Value {
                    expr,
                    created_at_depth,
                } => {
                    let shift = target_depth
                        .checked_sub(*created_at_depth)
                        .and_then(|value| u32::try_from(value).ok())
                        .ok_or_else(|| unsupported("callback consumer scope"))?;
                    if shift == 0 {
                        expr.clone()
                    } else {
                        self.lift(expr, shift)?
                    }
                }
            };
            reserve(&mut substs, self.limits.max_application_args)?;
            substs.push(expr);
        }
        Ok(substs)
    }

    fn flush_pending(
        &mut self,
        expr: Expr,
        pending: &mut Vec<PendingSlot>,
        target_depth: usize,
        batch_start_depth: usize,
    ) -> Result<Expr, IngressError> {
        if pending.is_empty() || pending_is_identity(pending, target_depth, batch_start_depth) {
            pending.clear();
            return Ok(expr);
        }
        let substs = self.materialize_pending(pending, target_depth)?;
        pending.clear();
        self.substitutions(&expr, &substs)
    }

    fn flush_pending_under_binder(
        &mut self,
        body: Expr,
        pending: &mut Vec<PendingSlot>,
        target_depth: usize,
        batch_start_depth: usize,
    ) -> Result<Expr, IngressError> {
        if pending.is_empty() || pending_is_identity(pending, target_depth, batch_start_depth) {
            pending.clear();
            return Ok(body);
        }
        let substs = self.materialize_pending(pending, target_depth)?;
        pending.clear();
        let wrapped = Expr::lam(
            Name::anonymous(),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        );
        let flushed = self.substitutions(&wrapped, &substs)?;
        let ExprNode::Lam {
            body: flushed_body, ..
        } = flushed.node()
        else {
            return Err(unsupported("callback consumer scope"));
        };
        Ok(flushed_body.clone())
    }

    fn inline_callback_arguments_with_cached(
        &mut self,
        definition: DefinitionVal,
        args: &[Expr],
        mut cached_instance: Option<(usize, instances::InstancePrefix)>,
        rejected_instances: &[usize],
    ) -> Result<Option<Expr>, IngressError> {
        let prof_on = std::env::var_os("FLN_DIAG_PROF").is_some();
        let ic0 = self.visited;
        let ic_name = definition.base.name.to_display_string();
        let mut ic_res_inst = 0usize;
        let mut ic_inert = 0usize;
        let mut ic_retain = 0usize;
        let mut ic_flush = 0usize;
        let mut ic_apply = 0usize;
        let mut ic_other = 0usize;
        let mut value = definition.value;
        let mut type_ = definition.base.type_;
        let mut bindings = Vec::new();
        // Batch peeled binder substitutions across runtime args, instances, and
        // generic lambdas while the unpeeled base is closed (so no variables
        // live above the batch) or no new bindings have been added since the
        // last flush. This turns repeated full-body walks into one simultaneous
        // substitution.
        let mut pending = Vec::new();
        let mut batch_start_depth = 0usize;
        let mut batch_base_closed = !value.has_loose_bvars();
        let mut consumed = 0;
        for argument in args {
            self.tick()?;
            while let ExprNode::MData { expr, .. } = value.node() {
                self.tick()?;
                value = expr.clone();
            }
            if !matches!(value.node(), ExprNode::Lam { .. }) && !pending.is_empty() {
                value =
                    self.flush_pending(value, &mut pending, bindings.len(), batch_start_depth)?;
                batch_start_depth = bindings.len();
                batch_base_closed = !value.has_loose_bvars();
                while let ExprNode::MData { expr, .. } = value.node() {
                    self.tick()?;
                    value = expr.clone();
                }
            }
            let normal = self.type_head(&type_)?;
            let (
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: domain,
                    body: result,
                    ..
                },
            ) = (value.node(), normal.node())
            else {
                break;
            };
            let binder_type = if pending.is_empty()
                || !binder_type.has_loose_bvars()
                || pending_is_identity(&pending, bindings.len(), batch_start_depth)
            {
                binder_type.clone()
            } else {
                let substs = self.materialize_pending(&pending, bindings.len())?;
                self.substitutions(binder_type, &substs)?
            };
            // No representation is guessed for a genuinely dependent runtime
            // parameter or a type argument not handled by monomorphization.
            if (!binder_type.is_alpha_equiv(domain)
                && !self
                    .normalize_runtime_type(&binder_type)?
                    .is_alpha_equiv(&self.normalize_runtime_type(domain)?))
                || domain.has_loose_bvars()
                || result.has_loose_bvars()
            {
                return Ok(None);
            }
            let offset = self.producer_depth(bindings.len())?;
            let argument = self.lift(argument, offset)?;
            if self.value_type(domain)?.is_none() {
                let t0 = self.visited;
                let instance = if cached_instance
                    .as_ref()
                    .is_some_and(|(index, _)| *index == consumed)
                {
                    let (_, instance) = cached_instance.take().expect("matched cached instance");
                    Some(instance.lift(self, offset)?)
                } else if rejected_instances.contains(&consumed) {
                    None
                } else {
                    self.residual_instance_constructor(&argument)?
                };
                ic_res_inst += self.visited - t0;
                if let Some(instance) = instance {
                    // Constructor syntax is now inert, with each ordinary
                    // computation named by a prefix slot. Introduce that prefix
                    // at this argument's position, before any later operand.
                    // Keep the dictionary placeholder while lifting outer captures
                    // across the new slots, then remove only that placeholder.
                    let extra = self.producer_depth(instance.bindings.len())?;
                    if extra == 0 {
                        reserve(&mut pending, self.limits.max_application_args)?;
                        pending.push(PendingSlot::Value {
                            expr: instance.value,
                            created_at_depth: bindings.len(),
                        });
                        value = body.clone();
                        type_ = result.clone();
                        consumed += 1;
                        continue;
                    }
                    if batch_base_closed {
                        self.producer_depth(
                            bindings.len().saturating_add(instance.bindings.len()),
                        )?;
                        for binding in instance.bindings {
                            reserve(&mut bindings, self.limits.max_context_depth)?;
                            bindings.push(binding);
                        }
                        reserve(&mut pending, self.limits.max_application_args)?;
                        pending.push(PendingSlot::Value {
                            expr: instance.value,
                            created_at_depth: bindings.len(),
                        });
                        value = body.clone();
                        type_ = result.clone();
                        consumed += 1;
                        continue;
                    }
                    let body = self.flush_pending_under_binder(
                        body.clone(),
                        &mut pending,
                        bindings.len(),
                        batch_start_depth,
                    )?;
                    let value_template = self.lift(
                        &Expr::lam(
                            Name::anonymous(),
                            Expr::sort(Level::zero()),
                            body,
                            BinderInfo::Default,
                        ),
                        extra,
                    )?;
                    let ExprNode::Lam { body, .. } = value_template.node() else {
                        return Err(unsupported("instance consumer prefix scope"));
                    };
                    self.producer_depth(bindings.len().saturating_add(instance.bindings.len()))?;
                    for binding in instance.bindings {
                        reserve(&mut bindings, self.limits.max_context_depth)?;
                        bindings.push(binding);
                    }
                    value = self.substitution(body, &instance.value)?;
                    type_ = result.clone();
                    batch_start_depth = bindings.len();
                    batch_base_closed = !value.has_loose_bvars();
                    consumed += 1;
                    continue;
                }
            }
            let t0 = self.visited;
            let literal = self.inert_callable(&argument)?;
            let generic = match &literal {
                Some(lambda) => self.generic_callable_literal(lambda, domain)?,
                None => false,
            };
            ic_inert += self.visited - t0;
            if !generic && self.value_type(domain)?.is_none() {
                return Ok(None);
            }
            if let Some(lambda) = literal {
                // A known generic lambda is syntax, not an unrepresentable
                // runtime value. Its actual type arguments are supplied by the
                // copied consumer body, where ordinary static application can
                // specialize them. Every nonliteral operand still has a strict
                // binding, and monomorphic callbacks retain their checked ABI.
                // Checking callee-only uses on the un-flushed body is exact
                // because pending outer substitutions never alter `BVar(0)` or
                // perform beta reduction, allowing one combined substitution.
                let t0 = self.visited;
                let lambda = if generic {
                    lambda
                } else {
                    self.retain_substituted_callable_type(lambda, domain, body)?
                };
                ic_retain += self.visited - t0;
                reserve(&mut pending, self.limits.max_application_args)?;
                pending.push(PendingSlot::Value {
                    expr: lambda,
                    created_at_depth: bindings.len(),
                });
                value = body.clone();
                type_ = result.clone();
            } else if batch_base_closed {
                let slot = bindings.len();
                self.producer_depth(slot.saturating_add(1))?;
                reserve(&mut bindings, self.limits.max_context_depth)?;
                bindings.push(Binder {
                    name: binder_name.clone(),
                    domain: domain.clone(),
                    value: argument,
                });
                reserve(&mut pending, self.limits.max_application_args)?;
                pending.push(PendingSlot::Binding(slot));
                value = body.clone();
                type_ = result.clone();
            } else {
                let body = self.flush_pending_under_binder(
                    body.clone(),
                    &mut pending,
                    bindings.len(),
                    batch_start_depth,
                )?;
                self.producer_depth(bindings.len().saturating_add(1))?;
                reserve(&mut bindings, self.limits.max_context_depth)?;
                bindings.push(Binder {
                    name: binder_name.clone(),
                    domain: domain.clone(),
                    value: argument,
                });
                value = body;
                type_ = result.clone();
                batch_start_depth = bindings.len();
                batch_base_closed = !value.has_loose_bvars();
            }
            consumed += 1;
        }
        let t0 = self.visited;
        value = self.flush_pending(value, &mut pending, bindings.len(), batch_start_depth)?;
        ic_flush += self.visited - t0;
        if consumed < args.len() {
            let t0 = self.visited;
            let Some(applied) =
                self.apply_producer(value, type_, &args[consumed..], bindings.len())?
            else {
                return Ok(None);
            };
            ic_apply += self.visited - t0;
            value = applied;
        } else {
            let t0 = self.visited;
            value = self.annotate_execution_value(value, type_.clone())?;
            let Some(result) = self.value_type(&type_)? else {
                return Ok(None);
            };
            // A partially applied consumer still needs the actual remaining
            // lambda registered as a value, inside the retained arguments.
            value = self.typed_callable_result(value, type_, result)?;
            ic_other += self.visited - t0;
        }
        for binding in bindings.into_iter().rev() {
            self.tick()?;
            value = Expr::let_e(binding.name, binding.domain, binding.value, value, false);
        }
        if prof_on && self.visited - ic0 >= 50_000 {
            eprintln!(
                "[IC_PROF] name={} total={} res_inst={} inert={} retain={} flush={} apply={} other={} consumed={}/{}",
                ic_name,
                self.visited - ic0,
                ic_res_inst,
                ic_inert,
                ic_retain,
                ic_flush,
                ic_apply,
                ic_other,
                consumed,
                args.len(),
            );
        }
        Ok(Some(value))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod uses_tests;

#[cfg(test)]
mod computed_tests;
