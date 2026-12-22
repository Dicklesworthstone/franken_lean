//! Compile Partial functions at their real lambda-prefix arity.
//!
//! A stable private global returns the suffix closure. Calls bind that result
//! before applying later arguments, so recursive prefix work is neither copied
//! during compilation nor delayed beneath invented lambdas. These entries
//! remain compiler inputs and pass the ordinary catalog and FIR checks.
//! Fully applied recursive consumers can also retain a known callback's real
//! stages, using the same checked recursive-forwarding specialization.
use super::*;
use std::collections::HashMap;

mod callbacks;

#[derive(Clone)]
struct Parameter {
    name: Name,
    type_: Expr,
    info: BinderInfo,
}

#[derive(Clone)]
struct Entry {
    name: Name,
    type_: Expr,
    parameters: Vec<Parameter>,
    parameter_types: Vec<ValueType>,
    suffix: Expr,
    result: ValueType,
    body: Expr,
}

/// Prefix operands are lifted into their final strict-let scopes before any
/// child is prepared. Their exact local interfaces select the private callee;
/// the finished call body is then wrapped without revisiting those operands.
pub(in crate::runtime) struct PartialCallPlan {
    origin: Name,
    entry: Entry,
    arguments: Vec<Expr>,
    prepared: Vec<Expr>,
    interfaces: Vec<Option<ValueType>>,
}

#[derive(Default)]
pub(in crate::runtime) struct Store {
    entries: Vec<Entry>,
    origins: HashMap<Name, usize>,
    names: HashMap<Name, usize>,
    callbacks: HashMap<(Name, Vec<ValueType>), usize>,
}

impl Preparation<'_> {
    pub(in crate::runtime) fn is_partial_stage(&self, name: &Name) -> bool {
        self.partial_stages.names.contains_key(name)
    }

    pub(in crate::runtime) fn partial_stage_type(&self, name: &Name) -> Option<Expr> {
        let index = *self.partial_stages.names.get(name)?;
        Some(self.partial_stages.entries[index].type_.clone())
    }

    pub(crate) fn partial_stage_signature(
        &mut self,
        name: &Name,
    ) -> Result<Option<ExecutableSignature>, IngressError> {
        self.tick()?;
        let Some(&index) = self.partial_stages.names.get(name) else {
            return Ok(None);
        };
        let entry = &self.partial_stages.entries[index];
        Ok(Some(ExecutableSignature {
            parameters: entry.parameter_types.clone(),
            result: entry.result,
            result_ownership: result_ownership(entry.result),
            body: entry.body.clone(),
        }))
    }

    fn has_staged_callback_argument(
        &mut self,
        definition_type: &Expr,
        arguments: &[Expr],
    ) -> Result<bool, IngressError> {
        let mut computed_candidate = false;
        for argument in arguments {
            if self.inert_callable(argument)?.is_some() {
                return Ok(true);
            }
            computed_candidate |= matches!(
                argument.node(),
                ExprNode::App { .. } | ExprNode::LetE { .. } | ExprNode::MData { .. }
            );
        }
        if !computed_candidate {
            return Ok(false);
        }
        let mut parameter_type = definition_type.clone();
        for argument in arguments {
            self.tick()?;
            let normal = self.type_head(&parameter_type)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                break;
            };
            // The entry below requires this same nondependent
            // telescope. Do not substitute runtime operands into
            // types merely to discover an ineligible callback.
            if binder_type.has_loose_bvars() || body.has_loose_bvars() {
                break;
            }
            if matches!(
                argument.node(),
                ExprNode::App { .. } | ExprNode::LetE { .. } | ExprNode::MData { .. }
            ) && matches!(
                self.type_head(binder_type)?.node(),
                ExprNode::ForallE { .. }
            ) && !self.type_parameter(binder_type)?
                && self.computed_callback_is_staged(argument, binder_type)?
            {
                return Ok(true);
            }
            parameter_type = body.clone();
        }
        Ok(false)
    }

    fn partial_stage(
        &mut self,
        name: &Name,
        arguments: &[Expr],
    ) -> Result<Option<Entry>, IngressError> {
        self.tick()?;
        if self.is_partial_stage(name) {
            return Ok(None);
        }
        if let Some(&index) = self.partial_stages.origins.get(name) {
            return Ok(Some(self.partial_stages.entries[index].clone()));
        }
        match self.environment.find(name) {
            Some(ConstantInfo::Defn(value)) if value.safety == DefinitionSafety::Partial => {}
            Some(_) => return Ok(None),
            None => {
                if !self
                    .specialized_definition(name)
                    .is_some_and(|value| value.safety == DefinitionSafety::Partial)
                {
                    return Ok(None);
                }
            }
        }
        let Some(definition) = self.executable_definition(name)? else {
            return Ok(None);
        };
        if definition.safety != DefinitionSafety::Partial
            || !definition.base.level_params.is_empty()
            || definition.base.name != *name
        {
            // Executable-head selection must already have resolved the logical
            // parent's attributes and complete companion linkage. This also
            // keeps a native parent from reaching its ignored companion here.
            return Ok(None);
        }
        let mut body = definition.value.clone();
        let mut type_ = definition.base.type_.clone();
        let mut depth = 0usize;
        loop {
            self.tick()?;
            if let ExprNode::MData { expr, .. } = body.node() {
                body = expr.clone();
                continue;
            }
            let ExprNode::Lam { body: next, .. } = body.node() else {
                break;
            };
            depth = depth.saturating_add(1);
            self.producer_depth(depth)?;
            let normal = self.type_head(&type_)?;
            let ExprNode::ForallE { body: result, .. } = normal.node() else {
                return Ok(None);
            };
            type_ = result.clone();
            body = next.clone();
        }
        let producer = matches!(self.type_head(&type_)?.node(), ExprNode::ForallE { .. });
        if !producer && !self.has_staged_callback_argument(&definition.base.type_, arguments)? {
            // Ordinary fully lambda-bound globals keep their flat ABI. Only a
            // known callback can justify building a different recursive entry.
            // A strict producer can expose the same checked staged callback as
            // a literal: recognize its interface without copying or evaluating
            // its prefix. PartialCallPlan retains the operand's strict binding;
            // neither runtime values nor captures enter the specialization key.
            return Ok(None);
        }
        let mut definition = self.normalize_definition_signature(&definition)?;
        if !specialize::closed(&definition.base.type_) {
            return Ok(None);
        }
        let mut type_ = definition.base.type_.clone();
        let mut body = definition.value.clone();
        let mut parameters = Vec::new();
        loop {
            self.tick()?;
            if let ExprNode::MData { expr, .. } = body.node() {
                body = expr.clone();
                continue;
            }
            let ExprNode::Lam {
                binder_name,
                binder_type,
                body: next,
                binder_info,
            } = body.node()
            else {
                break;
            };
            let ExprNode::ForallE {
                binder_type: domain,
                body: result,
                ..
            } = type_.node()
            else {
                return Ok(None);
            };
            if !binder_type.is_alpha_equiv(domain)
                || domain.has_loose_bvars()
                || result.has_loose_bvars()
            {
                return Ok(None);
            }
            self.producer_depth(parameters.len().saturating_add(1))?;
            reserve(&mut parameters, self.limits.max_context_depth)?;
            parameters.push(Parameter {
                name: binder_name.clone(),
                type_: domain.clone(),
                info: *binder_info,
            });
            type_ = result.clone();
            body = next.clone();
        }
        // Proof erasure and dead-let elimination inside
        // `normalize_definition_signature` can erase an unused let prefix that
        // previously stood before a trailing lambda, turning a raw `producer`
        // into a fully lambda-bound function. Still allow callback-stage
        // specialization on that normalized body when the call passes a staged
        // callback; otherwise keep the flat ABI.
        let normalized_producer = matches!(type_.node(), ExprNode::ForallE { .. });
        if normalized_producer && !producer {
            return Ok(None);
        }
        let producer = normalized_producer;
        if !producer && !self.has_staged_callback_argument(&definition.base.type_, arguments)? {
            return Ok(None);
        }
        let Some(result) = self.value_type(&type_)? else {
            return Ok(None);
        };
        if producer && !matches!(result, ValueType::Closure(_)) {
            return Ok(None);
        }
        // This annotation reaches real return lambdas inside strict lets and
        // case branches. It neither constructs nor invokes the returned value.
        body = self.typed_callable_result(body, type_.clone(), result)?;
        let mut value = body.clone();
        for parameter in parameters.iter().rev() {
            self.tick()?;
            value = Expr::lam(
                parameter.name.clone(),
                parameter.type_.clone(),
                value,
                parameter.info,
            );
        }
        definition.value = value;
        let parameter_types = if parameters.is_empty() {
            // A zero-argument producer runs before returning its closure too.
            // The catalog supports this directly; local lambda registration
            // intentionally requires at least one actual lambda instead.
            Vec::new()
        } else {
            let Some(signature) = self.prepared_signature(&definition, false)? else {
                return Ok(None);
            };
            if signature.parameters.len() != parameters.len() || signature.result != result {
                return Ok(None);
            }
            signature.parameters
        };
        if !producer {
            // This is only a candidate. The callback pass publishes an entry
            // after proving that the interfaces differ solely in return stages
            // and every recursive edge forwards the same callback parameters.
            // If no interface differs, the original call is left untouched.
            return Ok(Some(Entry {
                name: name.clone(),
                type_: definition.base.type_,
                parameters,
                parameter_types,
                suffix: type_,
                result,
                body,
            }));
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
            .map_err(|_| unsupported("partial stage identity"))?;
        let entry_name = Name::num(name_of_stages(), serial);
        if self.environment.contains(&entry_name) || self.has_private_callable(&entry_name) {
            return Err(unsupported("partial stage name collision"));
        }
        let entry = Entry {
            name: entry_name.clone(),
            type_: definition.base.type_,
            parameters,
            parameter_types,
            suffix: type_,
            result,
            body,
        };
        reserve(
            &mut self.partial_stages.entries,
            self.limits.fir.max_functions,
        )?;
        for map in [
            &mut self.partial_stages.origins,
            &mut self.partial_stages.names,
        ] {
            map.try_reserve(1)
                .map_err(|_| IngressError::AllocationFailure {
                    resource: IngressResource::ProgramTables,
                    requested: observed,
                })?;
        }
        let index = self.partial_stages.entries.len();
        self.partial_stages.origins.insert(name.clone(), index);
        self.partial_stages.names.insert(entry_name, index);
        self.partial_stages.entries.push(entry.clone());
        Ok(Some(entry))
    }

    pub(in crate::runtime) fn partial_stage_plan(
        &mut self,
        head: &Expr,
        args: &[Expr],
    ) -> Result<Option<Box<PartialCallPlan>>, IngressError> {
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        if args.len() > self.limits.max_application_args {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ApplicationArguments,
                limit: self.limits.max_application_args,
                observed: args.len(),
            });
        }
        let Some(entry) = self.partial_stage(name, args)? else {
            return Ok(None);
        };
        let mut arguments = Vec::new();
        for argument in args {
            self.tick()?;
            reserve(&mut arguments, self.limits.max_application_args)?;
            arguments.push(argument.clone());
        }
        // Keep this larger continuation off the ordinary work-frame enum.
        // The same fallible allocation moves through every prefix operand.
        let plan = Box::try_new(PartialCallPlan {
            origin: name.clone(),
            entry,
            arguments,
            prepared: Vec::new(),
            interfaces: Vec::new(),
        })
        .map_err(|_| IngressError::AllocationFailure {
            resource: IngressResource::PendingTasks,
            requested: 1,
        })?;
        Ok(Some(plan))
    }

    /// Schedule one initializer at a time. Its final scope already includes
    /// every earlier prefix binding, but no missing parameter or surplus
    /// operand. This is the ordinary typed-let initializer path on raw syntax.
    pub(in crate::runtime) fn next_partial_stage(
        &mut self,
        mut plan: Box<PartialCallPlan>,
    ) -> Result<(Task, Expr), IngressError> {
        self.tick()?;
        let index = plan.prepared.len();
        let supplied = plan.arguments.len().min(plan.entry.parameters.len());
        if index < supplied {
            let offset = self.producer_depth(index)?;
            let value = self.lift(&plan.arguments[index], offset)?;
            let value = self.administrative_callable_value(&value)?;
            let value = self.annotate_callable_tail(&value, &plan.entry.parameters[index].type_)?;
            return Ok((Task::PartialOperand(plan), value));
        }
        plan.entry = self.partial_callback_stage(&plan.origin, plan.entry, &plan.interfaces)?;
        let body = self
            .partial_stage_body(&plan.entry, &plan.arguments)?
            .ok_or_else(|| unsupported("partial stage application"))?;
        Ok((Task::PartialBody(plan), body))
    }

    pub(in crate::runtime) fn accept_partial_operand(
        &mut self,
        plan: &mut PartialCallPlan,
        value: Expr,
    ) -> Result<(), IngressError> {
        self.tick()?;
        let index = plan.prepared.len();
        let parameter = plan
            .entry
            .parameters
            .get(index)
            .ok_or_else(|| unsupported("partial stage operand stack"))?;
        let value = self.local_function(&value, &parameter.type_)?;
        let interface = if matches!(plan.entry.parameter_types[index], ValueType::Closure(_)) {
            // Read only prepared metadata. Late closed-tail forwarding and
            // internal captured aliases now agree with the value the compiler
            // receives. Captures outside this operand stay unknown; ordinary
            // ingress still checks every exact argument and return interface.
            self.refine_expression_captures(&value)?;
            self.staged_result(&value, &[])?
        } else {
            // Scalar and Array operands need no closure-table traversal.
            None
        };
        reserve(&mut plan.prepared, self.limits.max_context_depth)?;
        reserve(&mut plan.interfaces, self.limits.max_context_depth)?;
        plan.prepared.push(value);
        plan.interfaces.push(interface);
        Ok(())
    }

    #[allow(clippy::boxed_local)]
    pub(in crate::runtime) fn finish_partial_stage(
        &mut self,
        plan: Box<PartialCallPlan>,
        mut body: Expr,
    ) -> Result<Expr, IngressError> {
        for (parameter, value) in plan.entry.parameters.iter().zip(plan.prepared).rev() {
            self.tick()?;
            body = Expr::let_e(
                parameter.name.clone(),
                parameter.type_.clone(),
                value,
                body,
                false,
            );
        }
        Ok(body)
    }

    /// Unit-level driver for the same work frames used by runtime traversal.
    /// It is never called from production preparation, which keeps every
    /// operand and continuation on its one explicit work stack.
    #[cfg(test)]
    pub(super) fn partial_stage_call(
        &mut self,
        head: &Expr,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let Some(mut plan) = self.partial_stage_plan(head, args)? else {
            return Ok(None);
        };
        loop {
            let (continuation, input) = self.next_partial_stage(plan)?;
            match continuation {
                Task::PartialOperand(mut next) => {
                    let value = self.expression_worklist(input)?;
                    self.accept_partial_operand(&mut next, value)?;
                    plan = next;
                }
                Task::PartialBody(next) => {
                    if next.entry.name == next.origin {
                        return Ok(None);
                    }
                    let body = self.expression_worklist(input)?;
                    return self.finish_partial_stage(next, body).map(Some);
                }
                _ => return Err(unsupported("partial stage test continuation")),
            }
        }
    }

    /// One strict binding per supplied prefix operand, followed by the prefix
    /// result and then any surplus operands. Callback-specialized recursive
    /// entries use this same staging operation as the ordinary Partial path.
    fn apply_partial_stage(
        &mut self,
        entry: &Entry,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let supplied = args.len().min(entry.parameters.len());
        let Some(mut value) = self.partial_stage_body(entry, args)? else {
            return Ok(None);
        };
        for (index, (parameter, argument)) in entry.parameters[..supplied]
            .iter()
            .zip(args)
            .enumerate()
            .rev()
        {
            self.tick()?;
            let offset = self.producer_depth(index)?;
            value = Expr::let_e(
                parameter.name.clone(),
                parameter.type_.clone(),
                self.lift(argument, offset)?,
                value,
                false,
            );
        }
        Ok(Some(value))
    }

    /// Build the call below its prefix bindings. Supplied arguments belong
    /// outside any missing-parameter lambdas; surplus arguments remain raw
    /// until apply_producer places them after the strict prefix result.
    fn partial_stage_body(
        &mut self,
        entry: &Entry,
        args: &[Expr],
    ) -> Result<Option<Expr>, IngressError> {
        let prefix = entry.parameters.len();
        let supplied = args.len().min(prefix);
        let mut value = Expr::const_(entry.name.clone(), Vec::new());
        for index in (0..prefix).rev() {
            self.tick()?;
            value = Expr::app(value, variable(index)?);
        }
        value = if args.len() > prefix {
            let Some(applied) =
                self.apply_producer(value, entry.suffix.clone(), &args[prefix..], prefix)?
            else {
                return Ok(None);
            };
            applied
        } else {
            self.typed_callable_result(value, entry.suffix.clone(), entry.result)?
        };
        if supplied < prefix {
            for parameter in entry.parameters[supplied..].iter().rev() {
                self.tick()?;
                value = Expr::lam(
                    parameter.name.clone(),
                    parameter.type_.clone(),
                    value,
                    parameter.info,
                );
            }
            let mut remaining = entry.type_.clone();
            for _ in 0..supplied {
                let ExprNode::ForallE { body, .. } = remaining.node() else {
                    return Err(unsupported("partial stage supplied telescope"));
                };
                remaining = body.clone();
            }
            let Some(callback @ ValueType::Closure(_)) = self.value_type(&remaining)? else {
                return Err(unsupported("partial stage remaining representation"));
            };
            value = self.typed_callable_result(value, remaining, callback)?;
        }
        Ok(Some(value))
    }
}

fn name_of_stages() -> Name {
    Name::from_components(["_fln_runtime_partial_stage"])
}

#[cfg(test)]
mod tests;
