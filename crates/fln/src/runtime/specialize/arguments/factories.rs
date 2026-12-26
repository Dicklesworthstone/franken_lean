//! Bounded administrative evaluation of closed instance factories.
//!
//! Lambda bodies remain code until applied. Every supplied argument, local
//! initializer and constructor operand must independently be inert, even when
//! the result would discard it. Intrinsics, recursors, executable axioms, unsafe
//! bodies never become compile-time dictionary evidence. Ordinary specialization
//! accepts closed inputs only; method projection additionally permits already-bound
//! locals as inert values. Completed subexpressions are reused only within one
//! invocation, whose bound variables all remain relative to that caller. No
//! caller-relative result is published in the global specialization cache.
use super::*;
use std::collections::{HashMap, VecDeque};

mod projections;

enum Task {
    Value(Expr),
    Remember(Expr),
    Constructor(Expr, usize),
    Application(usize),
    Continue(VecDeque<Expr>),
    Let(Expr),
    Projection(Name, u64),
}

fn push(tasks: &mut Vec<Task>, task: Task, limit: usize) -> Result<(), IngressError> {
    reserve(tasks, limit)?;
    tasks.push(task);
    Ok(())
}

impl Preparation<'_> {
    /// Return an inert value, not a kernel normal form. This private result is
    /// substituted only for a static instance or polymorphic callback after
    /// admission. The key retains the caller's exact original argument.
    pub(in crate::runtime) fn instance_factory_value(
        &mut self,
        input: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        self.instance_factory_value_in_scope(input, false)
    }

    pub(in crate::runtime) fn scoped_instance_factory_value(
        &mut self,
        input: &Expr,
    ) -> Result<Option<Expr>, IngressError> {
        self.instance_factory_value_in_scope(input, true)
    }

    fn instance_factory_value_in_scope(
        &mut self,
        input: &Expr,
        allow_bound_locals: bool,
    ) -> Result<Option<Expr>, IngressError> {
        self.tick()?;
        if !allow_bound_locals && !closed(input) {
            return Ok(None);
        }
        // The scoped path also enforces executable noncomputable/native-carrier
        // guards. Never inherit an entry from the closed metadata evaluator,
        // nor publish an expression whose de Bruijn indices belong to a caller.
        // Completed closed scoped evaluations may reuse their own separate table
        // within the same canonical-definition generation.
        let generation = self.canonical_definition_generation();
        if !allow_bound_locals {
            if let Some(value) = self.specializations.factory_values.get(input) {
                return Ok(Some(value.clone()));
            }
        } else if closed(input)
            && let Some((entry_gen, value)) = self.specializations.scoped_factory_values.get(input)
            && *entry_gen == generation
        {
            return Ok(Some(value.clone()));
        }
        let mut tasks = vec![Task::Value(input.clone())];
        let mut values = Vec::new();
        // Beta/zeta expansion can copy a validated dictionary into several
        // fields, and the enclosing factory then evaluates those fields again.
        // Remember completed administrative work by exact syntax, not allocation
        // identity. This table cannot cross caller scopes or evaluator policies.
        let mut completed: HashMap<Expr, Expr> = HashMap::new();
        let mut completed_closed: Vec<(Expr, Expr)> = Vec::new();
        let limit = self.limits.max_nodes;
        while let Some(task) = tasks.pop() {
            self.tick()?;
            reserve(&mut values, limit)?;
            match task {
                Task::Value(expression) => {
                    if matches!(
                        expression.node(),
                        ExprNode::App { .. } | ExprNode::LetE { .. } | ExprNode::Proj { .. }
                    ) {
                        if let Some(value) = completed.get(&expression) {
                            values.push(value.clone());
                            continue;
                        }
                        if allow_bound_locals
                            && closed(&expression)
                            && let Some((entry_gen, value)) =
                                self.specializations.scoped_factory_values.get(&expression)
                            && *entry_gen == generation
                        {
                            values.push(value.clone());
                            continue;
                        }
                        if !allow_bound_locals
                            && let Some(value) =
                                self.specializations.factory_values.get(&expression)
                        {
                            values.push(value.clone());
                            continue;
                        }
                        push(&mut tasks, Task::Remember(expression.clone()), limit)?;
                    }
                    let (head, arguments) = self.spine(&expression)?;
                    // The checked IO world index is inert type metadata. Its
                    // opaque carrier must not be evaluated while selecting a
                    // monad-lifting dictionary, just as runtime type erasure
                    // preserves the same admitted phantom index.
                    if self.preserve_io_world_type(&head, &arguments)? {
                        values.push(expression);
                        continue;
                    }
                    if let ExprNode::Const { name, levels } = head.node() {
                        // A logical dictionary body must not supply executable
                        // fields after implemented_by selected a different
                        // value. Keep it on the ordinary runtime path instead
                        // of substituting either body into the type telescope.
                        if self.has_implementation(name)? {
                            // A recursive declaration may also own the selected
                            // native extern. Keep just the function reference
                            // when ordinary executable selection validates the
                            // companion but retains its native parent. Never
                            // unfold either body or evaluate a primitive here.
                            if allow_bound_locals
                                && arguments.is_empty()
                                && levels.is_empty()
                                && self.has_recursive_companion(name)?
                                && !self
                                    .runtime_initializers
                                    .is_some_and(|set| set.contains(name))
                                && self.has_extern_attribute(name)?
                                && self.executable_replacement(name)?.is_none()
                                && self
                                    .native_intrinsic_binding(name)?
                                    .is_some_and(|binding| !binding.arguments.is_empty())
                                && self.recursive_companion_target(name)?.is_none()
                            {
                                values.push(expression);
                                continue;
                            }
                            return Ok(None);
                        }
                        // Native Array values own runtime storage. Keep
                        // construction and access on their checked execution
                        // path instead of exposing the logical List field.
                        if crate::source_intrinsics::arrays::Operation::from_name(name).is_some()
                            && self.array_record_forbidden(&Name::from_components(["Array"]))?
                        {
                            return Ok(None);
                        }
                        // A cached Thunk is a runtime allocation, not an inert
                        // dictionary. Unfolding pure/get here could duplicate
                        // that allocation or expose its nonmemoized field.
                        if crate::source_intrinsics::thunks::Operation::from_name(name).is_some()
                            && self.thunk_record_forbidden(&Name::from_components(["Thunk"]))?
                        {
                            return Ok(None);
                        }
                        // Native Tasks also allocate a runtime carrier. Their
                        // logical constructor field is accessible only through
                        // the checked native getter, never static projection.
                        if crate::source_intrinsics::tasks::Operation::from_name(name).is_some()
                            && self.task_record_forbidden(&Name::from_components(["Task"]))?
                        {
                            return Ok(None);
                        }
                        // A verified primitive is inert as a function value,
                        // whether its logical declaration is an axiom or a
                        // definition. Keep its name in dictionary fields so
                        // executable calls still reach the exact intrinsic
                        // contract, including the checked helper dependencies.
                        if arguments.is_empty() && self.inert_native_function(&head)? {
                            values.push(expression);
                            continue;
                        }
                        match self.environment.find(name) {
                            Some(ConstantInfo::Thm(theorem))
                                if levels.len() == theorem.base.level_params.len() =>
                            {
                                // A checked theorem is erased proof syntax,
                                // including its arguments. Unfolding a factory
                                // may expose it after the caller's erasure pass.
                                // Retain it without reading or executing its body.
                                values.push(expression);
                                continue;
                            }
                            Some(ConstantInfo::Axiom(axiom))
                                if !axiom.is_unsafe
                                    && levels.len() == axiom.base.level_params.len() =>
                            {
                                let type_ = self.universe_instance(
                                    &axiom.base.type_,
                                    &axiom.base.level_params,
                                    levels,
                                )?;
                                // Opaque types such as String are inert type
                                // metadata, not executable axioms. A constant
                                // producing a runtime value or proof is refused.
                                if self.type_parameter(&type_)? {
                                    values.push(expression);
                                    continue;
                                }
                            }
                            Some(ConstantInfo::Induct(family))
                                if !family.is_unsafe
                                    && levels.len() == family.base.level_params.len() =>
                            {
                                // A checked type value does not evaluate its
                                // indices. Its original syntax remains a type.
                                values.push(expression);
                                continue;
                            }
                            Some(ConstantInfo::Ctor(constructor))
                                if !constructor.is_unsafe
                                    && levels.len() == constructor.base.level_params.len() =>
                            {
                                if allow_bound_locals
                                    && (self.has_extern_attribute(name)?
                                        || self.st_ref_record_forbidden(&constructor.induct)?
                                        || self.array_record_forbidden(&constructor.induct)?
                                        || self.thunk_record_forbidden(&constructor.induct)?
                                        || self.task_record_forbidden(&constructor.induct)?
                                        || self.word_record_forbidden(&constructor.induct)?)
                                {
                                    return Ok(None);
                                }
                                let arity = (constructor.num_params as usize)
                                    .checked_add(constructor.num_fields as usize)
                                    .ok_or_else(|| unsupported("instance constructor arity"))?;
                                if arguments.len() > arity {
                                    return Ok(None);
                                }
                                // Partial constructor applications are inert
                                // functions too. Projection still requires full
                                // saturation. Check parameters as well as fields:
                                // a value parameter is not an erased type argument.
                                push(&mut tasks, Task::Constructor(head, arguments.len()), limit)?;
                                for argument in arguments.into_iter().rev() {
                                    self.tick()?;
                                    push(&mut tasks, Task::Value(argument), limit)?;
                                }
                                continue;
                            }
                            _ => {}
                        }
                    }
                    if !arguments.is_empty() {
                        push(&mut tasks, Task::Application(arguments.len()), limit)?;
                        for argument in arguments.into_iter().rev() {
                            self.tick()?;
                            push(&mut tasks, Task::Value(argument), limit)?;
                        }
                        // Function and arguments are checked before beta can
                        // drop a parameter. A computed unused argument refuses.
                        push(&mut tasks, Task::Value(head), limit)?;
                        continue;
                    }
                    match head.node() {
                        ExprNode::Lam { .. }
                        | ExprNode::ForallE { .. }
                        | ExprNode::Sort { .. }
                        | ExprNode::Lit { .. } => values.push(head),
                        ExprNode::BVar { .. } if allow_bound_locals => values.push(head),
                        ExprNode::Const { name, levels } => {
                            // The native-function fast path above preserves a
                            // verified callable. Any other explicit extern
                            // must retain its runtime head, never its body.
                            if self.has_extern_attribute(name)? {
                                return Ok(None);
                            }
                            let Some(definition) = self.definition(name) else {
                                return Ok(None);
                            };
                            if definition.safety != DefinitionSafety::Safe
                                || definition.base.level_params.len() != levels.len()
                            {
                                return Ok(None);
                            }
                            if allow_bound_locals
                                && self.is_noncomputable_name(name)?
                                && !self.type_parameter(&definition.base.type_)?
                                && !self.proposition_type(&definition.base.type_, &[])?
                            {
                                self.check_noncomputable_head(&head)?;
                            }
                            let body = self.universe_instance(
                                &definition.value,
                                &definition.base.level_params,
                                levels,
                            )?;
                            push(&mut tasks, Task::Value(body), limit)?;
                        }
                        ExprNode::Proj {
                            struct_name,
                            idx,
                            expr,
                        } => {
                            push(
                                &mut tasks,
                                Task::Projection(struct_name.clone(), *idx),
                                limit,
                            )?;
                            push(&mut tasks, Task::Value(expr.clone()), limit)?;
                        }
                        ExprNode::LetE { value, body, .. } => {
                            push(&mut tasks, Task::Let(body.clone()), limit)?;
                            push(&mut tasks, Task::Value(value.clone()), limit)?;
                        }
                        _ => return Ok(None),
                    }
                }
                Task::Remember(input) => {
                    let value = values
                        .last()
                        .ok_or_else(|| unsupported("instance factory completed value"))?;
                    let additional = usize::from(!completed.contains_key(&input));
                    let observed = completed.len().saturating_add(additional);
                    if observed > limit {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::Nodes,
                            limit,
                            observed,
                        });
                    }
                    completed.try_reserve(additional).map_err(|_| {
                        IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: observed,
                        }
                    })?;
                    // Every operand, including an unselected field or unused
                    // initializer, has completed before this task is reached.
                    // An error or resource stop never inserts a partial value.
                    if allow_bound_locals && additional == 1 && closed(&input) && closed(value) {
                        reserve(&mut completed_closed, limit)?;
                        completed_closed.push((input.clone(), value.clone()));
                    }
                    completed.insert(input, value.clone());
                }
                Task::Constructor(mut head, count) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| unsupported("instance constructor values"))?;
                    for argument in values.drain(start..) {
                        self.tick()?;
                        head = Expr::app(head, argument);
                    }
                    values.push(head);
                }
                Task::Application(count) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| unsupported("instance application values"))?;
                    if start == 0 {
                        return Err(unsupported("instance application function"));
                    }
                    let mut arguments = VecDeque::new();
                    arguments
                        .try_reserve(count)
                        .map_err(|_| IngressError::AllocationFailure {
                            resource: IngressResource::ApplicationArguments,
                            requested: count,
                        })?;
                    for argument in values.drain(start..) {
                        self.tick()?;
                        arguments.push_back(argument);
                    }
                    push(&mut tasks, Task::Continue(arguments), limit)?;
                }
                Task::Continue(mut arguments) => {
                    let Some(argument) = arguments.pop_front() else {
                        continue;
                    };
                    let function = values
                        .pop()
                        .ok_or_else(|| unsupported("instance factory function"))?;
                    if matches!(function.node(), ExprNode::Lam { .. }) {
                        let mut applied = Vec::new();
                        let mut cursor = &function;
                        let mut next_arg = Some(argument);
                        while let Some(arg) = next_arg {
                            let ExprNode::Lam { body, .. } = cursor.node() else {
                                arguments.push_front(arg);
                                break;
                            };
                            self.tick()?;
                            reserve(&mut applied, self.limits.max_application_args)?;
                            applied.push(arg);
                            cursor = body;
                            next_arg = arguments.pop_front();
                        }
                        let body = self.substitutions(cursor, &applied)?;
                        push(&mut tasks, Task::Continue(arguments), limit)?;
                        push(&mut tasks, Task::Value(body), limit)?;
                    } else {
                        let (head, _) = self.spine(&function)?;
                        let ExprNode::Const { name, .. } = head.node() else {
                            return Ok(None);
                        };
                        if !matches!(
                            self.environment.find(name),
                            Some(ConstantInfo::Ctor(_) | ConstantInfo::Induct(_))
                        ) {
                            return Ok(None);
                        }
                        let mut value = Expr::app(function, argument);
                        for argument in arguments {
                            self.tick()?;
                            value = Expr::app(value, argument);
                        }
                        // Reuse the same saturation and operand checks for an
                        // indirectly obtained constructor or type constructor.
                        push(&mut tasks, Task::Value(value), limit)?;
                    }
                }
                Task::Projection(family, index) => {
                    let value = values
                        .pop()
                        .ok_or_else(|| unsupported("instance factory projection receiver"))?;
                    let field = match self.instance_factory_field(&family, index, &value)? {
                        Some(field) => field,
                        None if allow_bound_locals
                            && self.inert_bound_record_projection(&family, index, &value)? =>
                        {
                            Expr::proj(family, index, value)
                        }
                        None => return Ok(None),
                    };
                    values.push(field);
                }
                Task::Let(body) => {
                    let value = values
                        .pop()
                        .ok_or_else(|| unsupported("instance factory initializer"))?;
                    let body = self.substitution(&body, &value)?;
                    push(&mut tasks, Task::Value(body), limit)?;
                }
            }
        }
        if values.len() != 1 {
            return Err(unsupported("instance factory result"));
        }
        let value = values
            .pop()
            .ok_or_else(|| unsupported("instance factory result"))?;
        if self.canonical_definition_generation() == generation {
            if !allow_bound_locals {
                if closed(input) && closed(&value) {
                    self.tick()?;
                    let entries = &mut self.specializations.factory_values;
                    let additional = usize::from(!entries.contains_key(input));
                    let observed = entries.len().saturating_add(additional);
                    if observed > self.limits.max_nodes {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::Nodes,
                            limit: self.limits.max_nodes,
                            observed,
                        });
                    }
                    entries.try_reserve(additional).map_err(|_| {
                        IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: observed,
                        }
                    })?;
                    // This cache records completed administrative evaluation, not a
                    // kernel reduction or runtime result. The immutable environment
                    // and canonical private definitions keep its full input identity
                    // stable; every operand was checked before a successful insertion.
                    entries.insert(input.clone(), value.clone());
                }
            } else {
                if closed(input) && closed(&value) {
                    self.tick()?;
                    let entries = &mut self.specializations.scoped_factory_values;
                    let additional = usize::from(!entries.contains_key(input));
                    let observed = entries.len().saturating_add(additional);
                    if observed > self.limits.max_nodes {
                        return Err(IngressError::ResourceLimit {
                            resource: IngressResource::Nodes,
                            limit: self.limits.max_nodes,
                            observed,
                        });
                    }
                    entries.try_reserve(additional).map_err(|_| {
                        IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: observed,
                        }
                    })?;
                    entries.insert(input.clone(), (generation, value.clone()));
                }
                let entries = &mut self.specializations.scoped_factory_values;
                // Publish completed closed subexpressions in deterministic
                // completion order only after the full evaluation succeeds.
                for (sub_input, sub_value) in completed_closed {
                    if entries.contains_key(&sub_input) {
                        continue;
                    }
                    let observed = entries.len().saturating_add(1);
                    if observed > self.limits.max_nodes {
                        break;
                    }
                    entries
                        .try_reserve(1)
                        .map_err(|_| IngressError::AllocationFailure {
                            resource: IngressResource::Nodes,
                            requested: observed,
                        })?;
                    entries.insert(sub_input, (generation, sub_value));
                }
            }
        }
        Ok(Some(value))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod cache_tests;
