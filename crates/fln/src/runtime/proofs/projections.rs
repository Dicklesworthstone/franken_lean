//! Recover the original field type, not its erased runtime representation.
//! Dependent proof predicates use syntactic projections of the original receiver;
//! no receiver is evaluated here. Classification must precede representation.
use super::*;

impl Preparation<'_> {
    /// A class projection only inlines via `known_instance_method` when its
    /// projected field can be a callable (`Lam` or `ForallE`-typed primitive).
    /// A rigid `Sort` or `Induct` head (e.g., `Decidable.decide : ... → Bool`,
    /// `OfNat.ofNat Nat ... : Nat`, parent-class projections like
    /// `Monad.toApplicative : ... → Applicative m`) can never have a callable
    /// inhabitant, so evaluating the runtime receiver as an inert factory would
    /// only unfold arbitrary runtime computations and discard the result.
    fn rigid_noncallable_type(&mut self, type_: &Expr) -> Result<bool, IngressError> {
        let mut head = type_;
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr,
                ExprNode::App { f, .. } => head = f,
                ExprNode::Sort { .. } => return Ok(true),
                ExprNode::Const { name, .. } => {
                    return Ok(matches!(
                        self.environment.find(name),
                        Some(ConstantInfo::Induct(_))
                    ));
                }
                _ => return Ok(false),
            }
        }
    }

    fn class_projection_field_is_noncallable(
        &mut self,
        definition: &DefinitionVal,
        levels: &[Level],
        parameters: usize,
        arguments: &[Expr],
        raw_field_type: &Expr,
    ) -> Result<bool, IngressError> {
        if self.rigid_noncallable_type(raw_field_type)? {
            return Ok(true);
        }
        let mut type_ = self.universe_instance(
            &definition.base.type_,
            &definition.base.level_params,
            levels,
        )?;
        for _ in 0..parameters {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(false);
            };
            type_ = body.clone();
        }
        type_ = self.substitutions(&type_, &arguments[..parameters])?;
        let ExprNode::ForallE { body, .. } = type_.node() else {
            return Ok(false);
        };
        let head = self.type_head(body)?;
        self.rigid_noncallable_type(&head)
    }

    /// The pin inlines generated projection functions before visiting operands
    /// (ToLCNF.visitProjFn). Only their datatype parameters disappear: the
    /// receiver occurs once, and an overapplied callable field keeps every arg.
    /// Partial application retains the remaining typed lambda telescope.
    pub(in crate::runtime) fn inline_generated_projection(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.inline_generated_projection_with_barrier(head, arguments, false)
    }

    pub(in crate::runtime) fn inline_generated_projection_for_execution(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        self.inline_generated_projection_with_barrier(head, arguments, true)
    }

    /// Imported homogeneous instances can implement a heterogeneous operator
    /// by forwarding both arguments through a second class projection. Resolve
    /// only the closed method, never the two caller expressions. The scoped
    /// factory checks every discarded operand and respects executable overrides.
    fn forwarded_nat_method(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let [a, b, result, _, left, right] = arguments else {
            return Ok(None);
        };
        let ExprNode::Const { name: operator, .. } = head.node() else {
            return Ok(None);
        };
        if !matches!(a.node(), ExprNode::Const { name: ty, levels }
            if levels.is_empty() && *ty == name("Nat"))
            || a != b
            || a != result
        {
            return Ok(None);
        }
        let Some((_, primitive)) = [
            ("HAdd.hAdd", "Nat.add"),
            ("HSub.hSub", "Nat.sub"),
            ("HMul.hMul", "Nat.mul"),
        ]
        .into_iter()
        .find(|(class, _)| *operator == name(class)) else {
            return Ok(None);
        };
        let prefix = arguments[..4].iter().cloned().fold(head.clone(), Expr::app);
        if !specialize::closed(&prefix) {
            return Ok(None);
        }
        let Some(method) = self.scoped_instance_factory_value(&prefix)? else {
            return Ok(None);
        };
        // Only eta-contract (fun x y => f x y) with closed f. A permutation,
        // duplication, computed argument or capture must keep its own body.
        let ExprNode::Lam { body, .. } = method.node() else {
            return Ok(None);
        };
        let ExprNode::Lam { body, .. } = body.node() else {
            return Ok(None);
        };
        let ExprNode::App { f, a: y } = body.node() else {
            return Ok(None);
        };
        let ExprNode::App { f, a: x } = f.node() else {
            return Ok(None);
        };
        if !matches!(x.node(), ExprNode::BVar { idx: 1 })
            || !matches!(y.node(), ExprNode::BVar { idx: 0 })
            || !specialize::closed(f)
        {
            return Ok(None);
        }
        let Some(target) = self.scoped_instance_factory_value(f)? else {
            return Ok(None);
        };
        if !matches!(target.node(), ExprNode::Const { name: callee, levels }
            if levels.is_empty() && *callee == name(primitive))
            || !self.inert_native_function(&target)?
        {
            return Ok(None);
        }
        Ok(Some(Expr::app(
            Expr::app(target, left.clone()),
            right.clone(),
        )))
    }

    fn inline_generated_projection_with_barrier(
        &mut self,
        head: &Expr,
        arguments: &[Expr],
        prepare_method: bool,
    ) -> Result<Option<Expr>, IngressError> {
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let environment = self.environment;
        let Some(ConstantInfo::Defn(definition)) = environment.find(name) else {
            return Ok(None);
        };
        if arguments.is_empty() || definition.base.level_params.len() != levels.len() {
            return Ok(None);
        }
        if let Some(call) = self.forwarded_nat_method(head, arguments)? {
            return Ok(Some(call));
        }
        let Some(parameters) =
            fln_elab::records::generated_projection_parameters(environment, definition, || {
                self.tick()
            })?
        else {
            return Ok(None);
        };
        if self.has_implementation(name)? {
            return Ok(None);
        }
        // A dynamic class receiver still needs its catalog-backed calling
        // interface. A known factory can instead expose its actual method
        // before specialization creates a value-dependent dictionary function.
        let mut type_ = &definition.base.type_;
        for _ in 0..parameters {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = body;
        }
        let class_receiver = matches!(
            type_.node(),
            ExprNode::ForallE {
                binder_info: BinderInfo::InstImplicit,
                ..
            }
        );
        let generic_field = match type_.node() {
            ExprNode::ForallE { body, .. } => self.polymorphic_callback_type(body)?,
            _ => false,
        };
        if parameters == 0 && !class_receiver && !generic_field {
            return Ok(None);
        }
        // An explicit extern owns the executable semantics, even for a
        // generated field. Do not turn its logical body into a fallback.
        source_intrinsics::check_selected_extern_attribute(
            environment,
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
        if class_receiver || generic_field {
            if arguments.len() <= parameters {
                return Ok(None);
            }
            if class_receiver
                && !generic_field
                && let ExprNode::ForallE {
                    body: raw_field_type,
                    ..
                } = type_.node()
                && self.class_projection_field_is_noncallable(
                    definition,
                    levels,
                    parameters,
                    arguments,
                    raw_field_type,
                )?
            {
                return Ok(None);
            }
            let mut body =
                self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
            for (index, argument) in arguments[..=parameters].iter().enumerate() {
                self.tick()?;
                if index < parameters && !self.inert_projection_argument(argument)? {
                    return Ok(None);
                }
                let ExprNode::Lam { body: next, .. } = body.node() else {
                    return Err(unsupported("generated callable projection telescope"));
                };
                body = next.clone();
            }
            body = self.substitutions(&body, &arguments[..=parameters])?;
            let ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } = body.node()
            else {
                return Ok(None);
            };
            // Generic fields have no single callable ABI. Expose only a known
            // checked constructor, naming any live computations once before
            // selecting the method. Monomorphic class projections retain the
            // existing inert-only path and ordinary runtime catalog fallback.
            let prefix = if generic_field {
                self.residual_instance_constructor(expr)?
            } else {
                None
            };
            let receiver = prefix.as_ref().map_or(expr, |prefix| &prefix.value);
            let Some(method) = self.known_instance_method(struct_name, *idx, receiver)? else {
                return Ok(None);
            };
            // A factory can expose a polymorphic lambda rather than a named
            // callable. Instantiate its leading type binders before projection
            // layout discovery visits the body. Runtime arguments stay applied
            // exactly once, with their original evaluation order.
            let mut method = method;
            let extra = match &prefix {
                Some(prefix) => prefix.depth(self)?,
                None => 0,
            };
            let mut type_arguments = Vec::new();
            let mut runtime_arguments = Vec::new();
            for argument in &arguments[parameters + 1..] {
                self.tick()?;
                let argument = if extra == 0 {
                    argument.clone()
                } else {
                    self.lift(argument, extra)?
                };
                if runtime_arguments.is_empty() {
                    if !matches!(method.node(), ExprNode::Lam { .. }) && !type_arguments.is_empty()
                    {
                        method = self.substitutions(&method, &type_arguments)?;
                        type_arguments.clear();
                    }
                    if let ExprNode::Lam {
                        binder_type, body, ..
                    } = method.node()
                    {
                        let is_type = if self.syntactic_sort_terminal(binder_type)?.is_some() {
                            true
                        } else if self.rigid_non_sort_head(binder_type)? {
                            false
                        } else {
                            let domain = self.substitutions(binder_type, &type_arguments)?;
                            self.type_parameter(&domain)?
                        };
                        if is_type {
                            reserve(&mut type_arguments, self.limits.max_application_args)?;
                            type_arguments.push(argument);
                            method = body.clone();
                            continue;
                        }
                    }
                }
                reserve(&mut runtime_arguments, self.limits.max_application_args)?;
                runtime_arguments.push(argument);
            }
            if !type_arguments.is_empty() {
                method = self.substitutions(&method, &type_arguments)?;
            }
            if prepare_method {
                // The selected method can come from an unfolded dictionary
                // definition after the caller's initial proof-erasure and
                // projection-lowering passes have already run. Reapply the
                // representation barrier to the instantiated method before
                // reattaching caller runtime operands and scheduling it for
                // execution, matching `executable_projection`.
                method = self.erase_proofs(&method, None)?;
                method = self.lower_projections(&method)?;
            }
            for argument in runtime_arguments {
                self.tick()?;
                method = Expr::app(method, argument);
            }
            if let Some(prefix) = prefix {
                method = prefix.bind(self, method)?;
            }
            return Ok(Some(method));
        }
        let mut body =
            self.universe_instance(&definition.value, &definition.base.level_params, levels)?;
        let bound = arguments.len().min(parameters.saturating_add(1));
        for _ in 0..bound {
            self.tick()?;
            let ExprNode::Lam { body: next, .. } = body.node() else {
                return Err(unsupported("generated projection telescope"));
            };
            body = next.clone();
        }
        body = self.substitutions(&body, &arguments[..bound])?;
        for argument in &arguments[bound..] {
            self.tick()?;
            body = Expr::app(body, argument.clone());
        }
        Ok(Some(body))
    }

    /// Use the same administrative evaluator for parameters and dictionary
    /// fields. Bound locals remain values; a computed unused operand refuses.
    fn inert_projection_argument(&mut self, expression: &Expr) -> Result<bool, IngressError> {
        Ok(self.scoped_instance_factory_value(expression)?.is_some())
    }

    /// Select a method only through administrative factory reductions. Every
    /// discarded argument and constructor operand must be inert. Computed
    /// initializers, native allocations and external implementations stay on
    /// their ordinary execution paths; no receiver computation runs here.
    fn known_instance_method(
        &mut self,
        family: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        if self.st_ref_record_forbidden(family)?
            || self.array_record_forbidden(family)?
            || self.thunk_record_forbidden(family)?
            || self.task_record_forbidden(family)?
            || self.word_record_forbidden(family)?
        {
            return Ok(None);
        }
        let Some(value) = self.scoped_instance_factory_value(receiver)? else {
            return Ok(None);
        };
        let Some(method) = self.instance_factory_field(family, index, &value)? else {
            return Ok(None);
        };
        let (head, arguments) = self.spine(&method)?;
        if !arguments.is_empty() {
            return Ok(None);
        }
        let callable = if matches!(head.node(), ExprNode::Lam { .. }) {
            true
        } else if self.inert_native_function(&head)?
            && let Some(type_) = self.callable_type(&head)?
        {
            matches!(self.type_head(&type_)?.node(), ExprNode::ForallE { .. })
        } else {
            false
        };
        Ok(callable.then_some(method))
    }

    pub(in crate::runtime) fn original_projection_type(
        &mut self,
        receiver_type: &Expr,
        structure: &Name,
        index: u64,
        receiver: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        // Recover only the admitted family head. Its original value and proof
        // parameters must survive verbatim: normalizing their children here
        // can unfold large runtime computations merely to classify a field.
        // The constructor telescope below supplies the exact dependent type.
        let source = self.type_head(receiver_type)?;
        let (head, parameters) = self.spine(&source)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.environment.find(name) else {
            return Ok(None);
        };
        if family.is_unsafe
            || family.is_rec
            || family.num_indices != 0
            || family.ctors.len() != 1
            || family.num_params as usize != parameters.len()
            || family.base.level_params.len() != levels.len()
        {
            return Ok(None);
        }
        // A second preparation pass may see a private projection key, but it
        // must be bound to this exact previously discovered source family.
        // Layouts are keyed by the runtime type, in which value parameters
        // are erased; the original parameters are still used below.
        if name != structure {
            let key = self.erase_data_indices(&source)?;
            if self.data_shapes.get(&key).map(|shape| &shape.name) != Some(structure) {
                return Err(unsupported("projection receiver family mismatch"));
            }
        }
        let Some(ConstantInfo::Ctor(ctor)) = self.environment.find(&family.ctors[0]) else {
            return Ok(None);
        };
        if ctor.is_unsafe
            || ctor.induct != *name
            || ctor.num_params != family.num_params
            || ctor.base.level_params != family.base.level_params
        {
            return Ok(None);
        }
        if index >= u64::from(ctor.num_fields) {
            return Err(unsupported(
                "projection field outside constructor telescope",
            ));
        }
        let mut type_ =
            self.universe_instance(&ctor.base.type_, &ctor.base.level_params, levels)?;
        for parameter in &parameters {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE { body, .. } = normal.node() else {
                return Ok(None);
            };
            type_ = self.substitution(body, parameter)?;
        }
        for field in 0..=index {
            self.tick()?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Ok(None);
            };
            if field == index {
                return Ok(Some(binder_type.clone()));
            }
            let projection = Expr::proj(name.clone(), field, receiver.clone());
            type_ = self.substitution(body, &projection)?;
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests;
