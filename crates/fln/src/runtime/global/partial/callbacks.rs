//! Preserve a known callback's real application stages through a recursive
//! Partial consumer. Only its interface is specialized; its value and captures
//! remain ordinary runtime operands. Every self edge must forward those exact
//! parameters, and the cloned body still passes ordinary catalog/FIR checking.
use super::*;

impl Preparation<'_> {
    pub(super) fn partial_callback_stage(
        &mut self,
        origin: &Name,
        entry: Entry,
        interfaces: &[Option<ValueType>],
    ) -> Result<Entry, IngressError> {
        let mut parameters = entry.parameter_types.clone();
        let mut selected = Vec::new();
        for (index, &actual) in interfaces.iter().enumerate() {
            self.tick()?;
            if !matches!(parameters[index], ValueType::Closure(_)) {
                continue;
            }
            let Some(actual @ ValueType::Closure(_)) = actual else {
                continue;
            };
            if actual == parameters[index] {
                continue;
            }
            if !self.same_stage_telescope(actual, parameters[index])? {
                return Err(unsupported("partial callback telescope"));
            }
            reserve(&mut selected, self.limits.max_context_depth)?;
            selected.push(index);
            parameters[index] = actual;
        }
        if selected.is_empty() {
            return Ok(entry);
        }
        let key = (origin.clone(), parameters.clone());
        if let Some(index) = self.partial_stages.callbacks.get(&key) {
            return Ok(self.partial_stages.entries[*index].clone());
        }

        // Static specialization retains the admitted executable provenance.
        // Restrict this extension to one complete recursive member: routing a
        // peer through its old flat ABI would lose the callback's real stages.
        let source = self.partial_callback_origin(origin)?;
        let Some(definition) = self.executable_definition(&source)? else {
            return Err(unsupported("partial callback executable origin"));
        };
        if definition.safety != DefinitionSafety::Partial
            || definition.base.name != source
            || definition.all.as_slice() != std::slice::from_ref(&source)
        {
            return Err(unsupported("partial callback recursive group"));
        }
        let observed = self.partial_stages.entries.len().saturating_add(1);
        if observed > self.limits.fir.max_functions {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ProgramTables,
                limit: self.limits.fir.max_functions,
                observed,
            });
        }
        let serial = u64::try_from(self.partial_stages.entries.len())
            .map_err(|_| unsupported("partial callback identity"))?;
        let name = Name::num(name_of_stages(), serial);
        if self.environment.contains(&name) || self.has_private_callable(&name) {
            return Err(unsupported("partial stage name collision"));
        }
        let mut specialized = entry;
        specialized.name = name.clone();
        specialized.parameter_types = parameters;
        specialized.body = self.partial_callback_body(&specialized, origin, &source, &selected)?;

        // No private executable is published until every recursive forwarding
        // edge and the complete bounded body traversal have succeeded.
        reserve(
            &mut self.partial_stages.entries,
            self.limits.fir.max_functions,
        )?;
        self.partial_stages.callbacks.try_reserve(1).map_err(|_| {
            IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: observed,
            }
        })?;
        self.partial_stages
            .names
            .try_reserve(1)
            .map_err(|_| IngressError::AllocationFailure {
                resource: IngressResource::ProgramTables,
                requested: observed,
            })?;
        let index = self.partial_stages.entries.len();
        self.partial_stages.callbacks.insert(key, index);
        self.partial_stages.names.insert(name, index);
        self.partial_stages.entries.push(specialized.clone());
        Ok(specialized)
    }

    /// Follow only recorded static-specialization edges. Runtime values never
    /// enter those keys and therefore never become embedded callback captures.
    fn partial_callback_origin(&mut self, name: &Name) -> Result<Name, IngressError> {
        let mut current = name.clone();
        let mut seen = HashSet::new();
        loop {
            self.tick()?;
            if self.environment.contains(&current) {
                return Ok(current);
            }
            seen.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: seen.len().saturating_add(1),
                })?;
            if !seen.insert(current.clone()) {
                return Err(unsupported("cyclic partial callback origin"));
            }
            let mut previous = None;
            for ((origin, _, _), selected) in &self.specializations.instances {
                charge_catalog_node(&mut self.visited, self.limits)?;
                if selected == &current && previous.replace(origin.clone()).is_some() {
                    return Err(unsupported("ambiguous partial callback origin"));
                }
            }
            let Some(previous) = previous else {
                return Ok(current);
            };
            current = previous;
        }
    }

    /// Resolve the same checked attribute/static-argument path used at the
    /// original call. A recursive call selecting different static arguments
    /// cannot silently enter the unspecialized callback ABI.
    fn partial_callback_recursion(
        &mut self,
        expression: &Expr,
        origin: &Name,
        source: &Name,
    ) -> Result<Option<Vec<Expr>>, IngressError> {
        let (head, _) = self.spine(expression)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(definition) = self.executable_definition(name)? else {
            return Ok(None);
        };
        if self.partial_callback_origin(&definition.base.name)? != *source {
            return Ok(None);
        }
        let mut expression = expression.clone();
        loop {
            self.tick()?;
            let (head, arguments) = self.spine(&expression)?;
            if matches!(head.node(), ExprNode::Const { name, levels }
                if name == origin && levels.is_empty())
            {
                return Ok(Some(arguments));
            }
            let next = match self.implemented_by_call(&head, &arguments)? {
                Some(next) => Some(next),
                None => self.specialize_call(&head, &arguments)?,
            };
            let Some(next) = next else {
                return Err(unsupported("partial callback recursive specialization"));
            };
            if next == expression {
                return Err(unsupported("partial callback recursive specialization"));
            }
            expression = next;
        }
    }

    /// Expose checked higher-order helpers before inspecting their minors. A
    /// matcher may rebind an unchanged callback before forwarding it recursively.
    /// Use only the ordinary safe-body and inert-beta paths: no recursive stage
    /// is prepared or published while this entry is still being validated.
    fn partial_callback_expose(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.check_initialized_head(head)?;
        if let Some(replacement) = self.implemented_by_call(head, arguments)? {
            return Ok(Some(replacement));
        }
        if let Some(applied) = self.static_apply(head, arguments)? {
            return Ok(Some(applied));
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let safe = match self.environment.find(name) {
            Some(ConstantInfo::Defn(definition)) => definition.safety == DefinitionSafety::Safe,
            Some(_) => false,
            None => self
                .specialized_definition(name)
                .is_some_and(|definition| definition.safety == DefinitionSafety::Safe),
        };
        if !safe {
            return Ok(None);
        }
        // Check before static specialization removes the original helper name.
        // Even a supported native extern keeps its ordinary executable path;
        // this inspection must never substitute its stored logical body.
        source_intrinsics::check_selected_extern_attribute(
            self.environment,
            name,
            &mut self.externs,
            &mut self.visited,
            self.limits,
        )?;
        if self
            .externs
            .as_ref()
            .is_some_and(|table| table.get(name).is_some())
        {
            return Ok(None);
        }
        if let Some(specialized) = self.specialize_call(head, arguments)? {
            return Ok(Some(specialized));
        }
        self.specialize_staged_callback(head, arguments)
    }

    /// Whether `argument` is the callback bound at `slot`: the variable itself, or a function that
    /// only hands its own parameters on to it. Proof erasure leaves `fun i h => f i (… : i < n + 1)`,
    /// with which `Nat.fold` calls itself, in that form. All parameters have to belong to the first
    /// stage of the callback, or work that it does between two of them would happen at another time.
    fn forwards_callback(
        &mut self,
        entry: &Entry,
        position: usize,
        argument: &Expr,
        slot: usize,
    ) -> Result<bool, IngressError> {
        let mut count = 0usize;
        let mut body = argument;
        loop {
            self.tick()?;
            match body.node() {
                ExprNode::MData { expr, .. } => body = expr,
                ExprNode::Lam { body: inner, .. } => {
                    count = count.saturating_add(1);
                    body = inner;
                }
                _ => break,
            }
        }
        let ValueType::Closure(stage) = entry.parameter_types[position] else {
            return Ok(false);
        };
        let width = self
            .interfaces
            .get(stage.get() as usize)
            .map_or(0, |stage| stage.parameters.len());
        let (head, arguments) = self.spine(body)?;
        Ok(count <= width
            && arguments.len() == count
            && slot
                .checked_add(count)
                .is_some_and(|slot| proofs::is_local(&head, slot))
            && arguments
                .iter()
                .rev()
                .enumerate()
                .all(|(own, argument)| proofs::is_local(argument, own)))
    }

    /// The body of a match made for these branches, if it gets a callback bound at one of `slots`.
    /// It hands that on to the branches, which would take it as a parameter of their own.
    fn callback_in_match(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
        slots: &[usize],
    ) -> Result<Option<Expr>, IngressError> {
        self.tick()?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let is_callback =
            |argument: &Expr| slots.iter().any(|slot| proofs::is_local(argument, *slot));
        let is_branch = |argument: &Expr| matches!(argument.node(), ExprNode::Lam { .. });
        if !arguments.iter().any(is_callback) || !arguments.iter().any(is_branch) {
            return Ok(None);
        }
        match self.specialized_definition(name) {
            Some(match_) => self.static_apply(&match_.value, arguments),
            // One of the library, or the `casesOn` in it.
            None => self.lazy_eliminator(head, arguments),
        }
    }

    /// A match on `n` takes everything whose type depends on `n` and hands it back to its branches:
    /// `(Nat.rec … (fun m _ f' => …) n) f`. If that is the callback bound at `slot`, the branches
    /// can use that variable themselves. They have to: the type of `f'` does not have the stages
    /// of this callback. `None` if the application is not of that form.
    fn callback_in_minors(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
        slot: usize,
    ) -> Result<Option<Vec<Expr>>, IngressError> {
        self.tick()?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Rec(rec)) = self.environment.find(name) else {
            return Ok(None);
        };
        if rec.num_motives != 1 {
            return Ok(None);
        }
        let motive = rec.num_params as usize;
        let major = rec.num_indices as usize;
        let last_minor = motive.saturating_add(rec.num_minors as usize);
        let arity = last_minor.saturating_add(major).saturating_add(2);
        let mut kept = Vec::new();
        let mut handed = Vec::new();
        for (index, argument) in arguments.iter().enumerate() {
            self.tick()?;
            if index >= arity && proofs::is_local(argument, slot) {
                reserve(&mut handed, self.limits.max_application_args)?;
                handed.push(index - arity);
            } else {
                reserve(&mut kept, self.limits.max_application_args)?;
                kept.push(argument.clone());
            }
        }
        if handed.is_empty() {
            return Ok(None);
        }
        let mut type_ = rec.base.type_.clone();
        for (index, argument) in kept.iter_mut().enumerate().take(last_minor + 1) {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = type_.node()
            else {
                return Err(unsupported("partial callback eliminator telescope"));
            };
            let is_motive = index == motive;
            if index >= motive {
                // What a branch gets first are the fields of the constructor and the results of
                // the recursion. The motive gets the indices and the value that is matched on.
                let mut own = major.saturating_add(1);
                if !is_motive {
                    own = 0;
                    let mut premise = binder_type;
                    while let ExprNode::ForallE { body, .. } = premise.node() {
                        self.tick()?;
                        own = own.saturating_add(1);
                        premise = body;
                    }
                }
                for position in handed.iter().rev() {
                    let Some(without) =
                        self.without_parameter(argument, own, *position, is_motive, slot)?
                    else {
                        return Ok(None);
                    };
                    *argument = without;
                }
            }
            type_ = body.clone();
        }
        Ok(Some(kept))
    }

    /// `function` without the parameter that comes `position` places after its first `own` ones.
    /// It uses the variable at `slot` instead. If this `is_type`, the later parameters are those of
    /// the function type that it computes, and nothing may depend on the one that goes. `None` if
    /// there are other computations in between.
    fn without_parameter(
        &mut self,
        function: &Expr,
        own: usize,
        position: usize,
        is_type: bool,
        slot: usize,
    ) -> Result<Option<Expr>, IngressError> {
        let count = own.saturating_add(position);
        let mut binders = Vec::new();
        let mut body = function.clone();
        let mut value = loop {
            self.tick()?;
            let in_type = is_type && binders.len() >= own;
            let (name, domain, inner, info) = match body.node() {
                ExprNode::MData { expr, .. } => {
                    body = expr.clone();
                    continue;
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if !in_type => (binder_name, binder_type, body, binder_info),
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } if in_type => (binder_name, binder_type, body, binder_info),
                _ if in_type => {
                    let exposed = self.type_head(&body)?;
                    if exposed == body {
                        return Ok(None);
                    }
                    body = exposed;
                    continue;
                }
                // A function with its type stated, or one that already has some local variables.
                ExprNode::LetE { .. } => match self.inert_callable(&body)? {
                    Some(literal) => {
                        body = literal;
                        continue;
                    }
                    None => return Ok(None),
                },
                ExprNode::App { .. } => {
                    let (mut head, arguments) = self.spine(&body)?;
                    for argument in &arguments {
                        self.tick()?;
                        let (ExprNode::Lam { body, .. }, ExprNode::BVar { .. }) =
                            (head.node(), argument.node())
                        else {
                            return Ok(None);
                        };
                        head = body.clone();
                    }
                    body = self.substitutions(&head, &arguments)?;
                    continue;
                }
                _ => return Ok(None),
            };
            if binders.len() == count {
                let mut inner = inner.clone();
                if is_type && !self.local_absent(&inner)? {
                    // A `let` that nothing uses does not make the type depend on it.
                    inner = self.type_head(&inner)?;
                    if !self.local_absent(&inner)? {
                        return Ok(None);
                    }
                }
                let same = slot
                    .checked_add(count)
                    .and_then(|slot| u32::try_from(slot).ok())
                    .and_then(|slot| Expr::bvar(slot).ok())
                    .ok_or_else(|| unsupported("partial callback forwarding scope"))?;
                break self.substitution(&inner, &same)?;
            }
            reserve(&mut binders, self.limits.max_context_depth)?;
            binders.push((name.clone(), domain.clone(), *info));
            body = inner.clone();
        };
        for (index, (name, domain, info)) in binders.into_iter().enumerate().rev() {
            self.tick()?;
            value = if is_type && index >= own {
                Expr::forall_e(name, domain, value, info)
            } else {
                Expr::lam(name, domain, value, info)
            };
        }
        Ok(Some(value))
    }

    fn partial_callback_body(
        &mut self,
        entry: &Entry,
        origin: &Name,
        source: &Name,
        selected: &[usize],
    ) -> Result<Expr, IngressError> {
        enum Work {
            Visit(Expr, usize),
            Apply(usize, bool),
            Lam(Name, Expr, BinderInfo),
            Let(Name, Expr, bool),
            Proj(Name, u64),
            Metadata(KVMap),
        }
        let mut work = vec![Work::Visit(entry.body.clone(), 0)];
        let mut values = Vec::new();
        while let Some(task) = work.pop() {
            self.tick()?;
            match task {
                Work::Visit(expression, depth) => {
                    if matches!(
                        expression.node(),
                        ExprNode::App { .. } | ExprNode::Const { .. }
                    ) && let Some(mut arguments) =
                        self.partial_callback_recursion(&expression, origin, source)?
                    {
                        for &position in selected {
                            self.tick()?;
                            let expected = entry
                                .parameters
                                .len()
                                .checked_sub(position.saturating_add(1))
                                .and_then(|slot| slot.checked_add(depth))
                                .ok_or_else(|| unsupported("partial callback forwarding scope"))?;
                            let changed = || unsupported("partial callback recursive forwarding");
                            let argument = arguments.get(position).cloned().ok_or_else(changed)?;
                            if !self.forwards_callback(entry, position, &argument, expected)? {
                                return Err(changed());
                            }
                            arguments[position] = u32::try_from(expected)
                                .ok()
                                .and_then(|slot| Expr::bvar(slot).ok())
                                .ok_or_else(changed)?;
                        }
                        reserve(&mut work, self.limits.max_nodes)?;
                        work.push(Work::Apply(arguments.len(), true));
                        for argument in arguments.into_iter().rev() {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(argument, depth));
                        }
                        continue;
                    }
                    match expression.node() {
                        ExprNode::App { .. } => {
                            let (head, mut arguments) = self.spine(&expression)?;
                            let mut slots = Vec::new();
                            for &position in selected {
                                let slot = (entry.parameters.len() - position - 1)
                                    .checked_add(depth)
                                    .ok_or_else(|| {
                                        unsupported("partial callback forwarding scope")
                                    })?;
                                reserve(&mut slots, self.limits.max_application_args)?;
                                slots.push(slot);
                            }
                            let mut exposed = self.partial_callback_expose(&head, &arguments)?;
                            if exposed.is_none() {
                                exposed = self.callback_in_match(&head, &arguments, &slots)?;
                            }
                            if let Some(exposed) = exposed {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Work::Visit(exposed, depth));
                                continue;
                            }
                            for slot in slots {
                                if let Some(without) =
                                    self.callback_in_minors(&head, &arguments, slot)?
                                {
                                    arguments = without;
                                }
                            }
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Apply(arguments.len(), false));
                            for argument in arguments.into_iter().rev() {
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Work::Visit(argument, depth));
                            }
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(head, depth));
                        }
                        ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } => {
                            let nested = depth.saturating_add(1);
                            self.producer_depth(nested)?;
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Lam(
                                binder_name.clone(),
                                binder_type.clone(),
                                *binder_info,
                            ));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(body.clone(), nested));
                        }
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            // A bound variable already denotes an evaluated
                            // value. Removing only this alias preserves strict
                            // work and exposes the original callback slot; a
                            // computed initializer must retain its let and ABI.
                            let mut alias = value;
                            while let ExprNode::MData { expr, .. } = alias.node() {
                                self.tick()?;
                                alias = expr;
                            }
                            if matches!(alias.node(), ExprNode::BVar { .. }) {
                                let exposed = self.substitution(body, value)?;
                                reserve(&mut work, self.limits.max_nodes)?;
                                work.push(Work::Visit(exposed, depth));
                                continue;
                            }
                            let nested = depth.saturating_add(1);
                            self.producer_depth(nested)?;
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Let(decl_name.clone(), type_.clone(), *non_dep));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(body.clone(), nested));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(value.clone(), depth));
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Proj(struct_name.clone(), *idx));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(expr.clone(), depth));
                        }
                        ExprNode::MData { data, expr } => {
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Metadata(data.clone()));
                            reserve(&mut work, self.limits.max_nodes)?;
                            work.push(Work::Visit(expr.clone(), depth));
                        }
                        _ => {
                            reserve(&mut values, self.limits.max_nodes)?;
                            values.push(expression);
                        }
                    }
                }
                Work::Apply(count, recursive) => {
                    let width = count.saturating_add(usize::from(!recursive));
                    let start = values
                        .len()
                        .checked_sub(width)
                        .ok_or_else(|| unsupported("partial callback application stack"))?;
                    let mut parts = values.drain(start..);
                    let value = if recursive {
                        let mut arguments = Vec::new();
                        arguments.try_reserve_exact(count).map_err(|_| {
                            IngressError::AllocationFailure {
                                resource: IngressResource::ProgramTables,
                                requested: count,
                            }
                        })?;
                        arguments.extend(parts);
                        self.apply_partial_stage(entry, &arguments)?
                            .ok_or_else(|| unsupported("partial callback recursive application"))?
                    } else {
                        let head = parts
                            .next()
                            .ok_or_else(|| unsupported("partial callback application head"))?;
                        parts.fold(head, Expr::app)
                    };
                    reserve(&mut values, self.limits.max_nodes)?;
                    values.push(value);
                }
                Work::Lam(name, type_, info) => {
                    let body = pop(&mut values)?;
                    values.push(Expr::lam(name, type_, body, info));
                }
                Work::Let(name, type_, non_dep) => {
                    let body = pop(&mut values)?;
                    let value = pop(&mut values)?;
                    values.push(Expr::let_e(name, type_, value, body, non_dep));
                }
                Work::Proj(name, index) => {
                    let value = pop(&mut values)?;
                    values.push(Expr::proj(name, index, value));
                }
                Work::Metadata(data) => {
                    let value = pop(&mut values)?;
                    values.push(Expr::mdata(data, value));
                }
            }
        }
        if values.len() != 1 {
            return Err(unsupported("partial callback body stack"));
        }
        pop(&mut values)
    }
}
