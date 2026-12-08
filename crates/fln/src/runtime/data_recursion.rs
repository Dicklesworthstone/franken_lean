//! Eliminate admitted self-recursive families through native closures.
//! Constructor branches are lazy; each used induction hypothesis is shared in
//! an ordinary let, while an unused hypothesis never traverses its subtree.
use super::*;
use fln_core::expr::FVarId;
use fln_core::level::Level;

pub(super) struct Recursion {
    pub name: Name,
    pub self_type: Expr,
    pub domains: Vec<Expr>,
    pub parameters: Vec<ValueType>,
    pub case: variants::Case,
    pub arguments: Vec<Expr>,
    pub adapter: Option<Expr>,
}

/// A positive recursive field may return a family after taking ordinary runtime
/// arguments. The field itself stays an owned closure; no child is selected or
/// evaluated while building its layout or induction-hypothesis closure.
pub(super) struct RecursiveField {
    pub target: usize,
    binders: Vec<(Name, Expr, BinderInfo)>,
}

fn variable(index: usize) -> Result<Expr, IngressError> {
    let index = u32::try_from(index).map_err(|_| unsupported("recursive data binder count"))?;
    Expr::bvar(index).map_err(|_| unsupported("recursive data binder scope"))
}

impl Preparation<'_> {
    pub(super) fn recursive_field(
        &mut self,
        type_: &Expr,
        families: &[Expr],
    ) -> Result<Option<RecursiveField>, IngressError> {
        let mut result = type_;
        let mut binders = Vec::new();
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = result.node()
        {
            self.tick()?;
            if body.has_loose_bvars() {
                return Ok(None);
            }
            reserve(&mut binders, self.limits.max_context_depth)?;
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            result = body;
        }
        for (target, family) in families.iter().enumerate() {
            self.tick()?;
            if result == family {
                return Ok(Some(RecursiveField { target, binders }));
            }
        }
        Ok(None)
    }

    pub(super) fn recursive_hypothesis(
        &mut self,
        recursive: &RecursiveField,
        callee: Expr,
        field: Expr,
        result_type: &Expr,
        indices: &[Expr],
    ) -> Result<(Expr, Expr), IngressError> {
        if recursive.binders.is_empty() {
            let mut callee = callee;
            for index in indices {
                self.tick()?;
                callee = Expr::app(callee, index.clone());
            }
            return Ok((Expr::app(callee, field), result_type.clone()));
        }
        let mut binders = recursive.binders.clone();
        let mut result = result_type;
        // The native callable interface is flat. Give this generated closure
        // real binders for every accumulator too, rather than registering a
        // longer signature against a shorter lambda spine. This does not eta
        // expand arbitrary user closures or evaluate the child early.
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = result.node()
        {
            self.tick()?;
            if body.has_loose_bvars() {
                return Err(unsupported("dependent recursive child result"));
            }
            reserve(&mut binders, self.limits.max_context_depth)?;
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            result = body;
        }
        let count = binders.len();
        let extra = count - recursive.binders.len();
        let depth = u32::try_from(count).map_err(|_| unsupported("recursive child arity"))?;
        let mut child = self.lift(&field, depth)?;
        for argument in (extra..count).rev() {
            self.tick()?;
            child = Expr::app(child, variable(argument)?);
        }
        let mut body = self.lift(&callee, depth)?;
        // These indices are scoped inside the child argument telescope. The
        // accumulator binders are inserted after it, so lift by only `extra`,
        // not by the entire generated closure depth. Prior constructor fields
        // and callback arguments remain ordinary runtime values.
        let extra_depth =
            u32::try_from(extra).map_err(|_| unsupported("child accumulator arity"))?;
        for index in indices {
            self.tick()?;
            body = Expr::app(body, self.lift(index, extra_depth)?);
        }
        let mut body = Expr::app(body, child);
        for argument in (0..extra).rev() {
            self.tick()?;
            body = Expr::app(body, variable(argument)?);
        }
        let mut type_ = self.lift(result, depth)?;
        for (name, domain, info) in binders.iter().rev() {
            self.tick()?;
            body = Expr::lam(name.clone(), domain.clone(), body, *info);
            type_ = Expr::forall_e(name.clone(), domain.clone(), type_, *info);
        }
        Ok((body, type_))
    }

    /// Recover the actual child indices under its checked function telescope.
    /// Do not substitute dummy arguments or evaluate a child to infer its type.
    /// Indices stay under these binders until the generated IH is called.
    pub(super) fn indexed_recursive_field_arguments(
        &mut self,
        recursive: &RecursiveField,
        type_: &Expr,
        family: &Expr,
        count: usize,
    ) -> Result<Vec<Expr>, IngressError> {
        let mut result = type_.clone();
        for (_, domain, _) in &recursive.binders {
            self.tick()?;
            let normal = self.type_head(&result)?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = normal.node()
            else {
                return Err(unsupported("indexed child argument telescope"));
            };
            if self.erase_runtime_type(binder_type)? != *domain {
                return Err(unsupported(
                    "dependent indexed child argument representation",
                ));
            }
            result = body.clone();
        }
        self.indexed_field_arguments(&result, family, count)
    }

    pub(super) fn data_recursion(
        &mut self,
        name: &Name,
        levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<Recursion>, IngressError> {
        let Some(ConstantInfo::Rec(rec)) = self.environment.find(name) else {
            return Ok(None);
        };
        if rec.is_unsafe
            || rec.num_motives != 1
            || rec.num_minors == 0
            || rec.all.len() != 1
            || rec.rules.len() != rec.num_minors as usize
            || levels.len() != rec.base.level_params.len()
            || args.len()
                < rec
                    .rules
                    .len()
                    .saturating_add(rec.num_params as usize)
                    .saturating_add(rec.num_indices as usize)
                    .saturating_add(2)
        {
            return Ok(None);
        }
        let Some(shape) = self.recursor_shape(rec, levels, args)? else {
            return Ok(None);
        };
        if (!shape.recursive && rec.num_indices == 0) || shape.constructors.len() != rec.rules.len()
        {
            return Ok(None);
        }
        let family = shape.source.clone();
        // Nonrecursive matches on recursive data need no fixpoint or flattened
        // result-argument ABI. The later variant path retains lazy branches.
        if rec.num_indices == 0 && rec.num_minors >= 2 {
            let offset = rec.num_params as usize + 1;
            if self
                .case_only_minors(&shape, &args[offset..offset + rec.rules.len()])?
                .is_some()
            {
                return Ok(None);
            }
        }
        let parameter_arguments = &args[..rec.num_params as usize];
        let args = &args[rec.num_params as usize..];
        let (family_head, family_parameters) = self.spine(&family)?;
        let ExprNode::Const {
            name: family_name,
            levels: family_levels,
        } = family_head.node()
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(info)) = self.environment.find(family_name) else {
            return Ok(None);
        };
        let Some(index_domains) = self.index_domains(info, family_levels, &family_parameters)?
        else {
            return Ok(None);
        };
        let Some(motive) = self.indexed_motive(&args[0], &index_domains, &family)? else {
            return Ok(None);
        };
        // A child's index may be computed from a value parameter (a promoted
        // index is). Such a parameter is not stored in the object, so an
        // indexed recursion threads it as a leading, unchanging argument,
        // evaluated once at this call. Without indices nothing needs it.
        let threaded = if rec.num_indices == 0 {
            Vec::new()
        } else {
            self.value_parameter_domains(info, family_levels, &family_parameters)?
                .ok_or_else(|| unsupported("value parameter representation"))?
        };
        let mut domains = Vec::new();
        let mut parameters = Vec::new();
        for (domain, kind) in threaded
            .iter()
            .map(|(_, domain)| (domain.clone(), "value parameter representation"))
            .chain(index_domains.iter().map(|domain| {
                (
                    indexed::runtime_index_domain(domain),
                    "index representation",
                )
            }))
        {
            reserve(&mut domains, self.limits.max_context_depth)?;
            reserve(&mut parameters, self.limits.max_context_depth)?;
            parameters.push(self.value_type(&domain)?.ok_or_else(|| unsupported(kind))?);
            domains.push(domain);
        }
        reserve(&mut domains, self.limits.max_context_depth)?;
        reserve(&mut parameters, self.limits.max_context_depth)?;
        domains.push(family.clone());
        parameters.push(ValueType::Constructor);
        let first_extra = domains.len();
        let mut result_type = &motive;
        loop {
            self.tick()?;
            match result_type.node() {
                ExprNode::MData { expr, .. } => result_type = expr,
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    let parameter = self
                        .value_type(binder_type)?
                        .ok_or_else(|| unsupported("dependent recursive data parameter"))?;
                    reserve(&mut domains, self.limits.max_context_depth)?;
                    reserve(&mut parameters, self.limits.max_context_depth)?;
                    domains.push(binder_type.clone());
                    parameters.push(parameter);
                    result_type = body;
                }
                _ => break,
            }
        }
        let result = self
            .value_type(result_type)?
            .ok_or_else(|| unsupported("dependent recursive data result"))?;
        let extra = parameters.len() - first_extra;
        let depth = parameters.len().saturating_add(2); // self, runtime arguments, branch major
        if depth > self.limits.max_context_depth {
            return Err(IngressError::ResourceLimit {
                resource: IngressResource::ContextDepth,
                limit: self.limits.max_context_depth,
                observed: depth,
            });
        }
        let lift = u32::try_from(depth).map_err(|_| unsupported("recursive data scope"))?;
        let id = self.next_variant;
        self.next_variant = id
            .checked_add(1)
            .ok_or_else(|| unsupported("recursive data identity"))?;
        let case_name = Name::num(super::name("_fln_runtime_variant_case"), id);
        if self.environment.contains(&case_name) {
            return Err(unsupported("runtime variant name collision"));
        }
        let mut hypothesis_type = result_type.clone();
        for domain in domains[first_extra..].iter().rev() {
            self.tick()?;
            hypothesis_type = Expr::forall_e(
                Name::anonymous(),
                domain.clone(),
                hypothesis_type,
                BinderInfo::Default,
            );
        }
        let mut self_type = hypothesis_type.clone();
        for domain in domains[..first_extra].iter().rev() {
            self.tick()?;
            self_type = Expr::forall_e(
                Name::anonymous(),
                domain.clone(),
                self_type,
                BinderInfo::Default,
            );
        }
        let boxed_result = self.value_types.boxed.as_ref() == Some(result_type);
        let adapter = if boxed_result {
            // The recursive engine has a uniform boxed result. Its caller
            // still owns the checked concrete motive (including a returned
            // callback). Recover that interface from the actual indices and
            // major, without executing any of those runtime operands.
            let mut caller = args[0].clone();
            for argument in args[rec.rules.len() + 1..]
                .iter()
                .take(index_domains.len().saturating_add(1))
            {
                self.tick()?;
                caller =
                    self.minor_apply(caller, argument.clone(), nat::MinorApplication::Strict)?;
            }
            let mut caller = self.erase_runtime_type(&caller)?;
            for domain in domains[..first_extra].iter().rev() {
                self.tick()?;
                caller = Expr::forall_e(
                    Name::anonymous(),
                    domain.clone(),
                    caller,
                    BinderInfo::Default,
                );
            }
            self.erased_adapter(&self_type, &caller)?
        } else {
            None
        };
        let major = variable(0)?;
        // In a branch, threaded parameter `j` is the `j`th closure domain.
        let mut values = Vec::new();
        for position in 0..threaded.len() {
            reserve(&mut values, self.limits.max_context_depth)?;
            values.push(variable(parameters.len() - position)?);
        }
        let mut branches = Vec::new();
        let mut constructors = Vec::new();
        for (index, (ctor, rule)) in shape.constructors.iter().zip(&rec.rules).enumerate() {
            self.tick()?;
            if rule.ctor != ctor.original || rule.nfields as usize != ctor.fields.len() {
                return Ok(None);
            }
            let mut body = args[index + 1]
                .lift_loose(0, lift)
                .map_err(|_| unsupported("recursive data minor scope"))?;
            let mut hypotheses = Vec::new();
            let mut logical_fields =
                self.indexed_constructor_telescope(&shape.source, ctor, &values)?;
            for (field_index, field_type) in ctor.fields.iter().enumerate() {
                self.tick()?;
                let field = Expr::proj(
                    shape.projection(ctor),
                    ctor.physical_field(field_index),
                    major.clone(),
                );
                body = self.constructor_minor_apply(body, ctor, field_index, field.clone())?;
                let logical = self.type_head(&logical_fields)?;
                let ExprNode::ForallE {
                    binder_type: logical_type,
                    body: next_field,
                    ..
                } = logical.node()
                else {
                    return Err(unsupported("indexed constructor field telescope"));
                };
                logical_fields = self.substitution(next_field, &field)?;
                if let Some(recursive) =
                    self.recursive_field(field_type, std::slice::from_ref(&family))?
                {
                    debug_assert_eq!(recursive.target, 0);
                    let marker = FVarId(Name::num(
                        Name::num(case_name.clone(), index as u64),
                        field_index as u64,
                    ));
                    reserve(&mut hypotheses, self.limits.max_context_depth)?;
                    let callee = variable(parameters.len() + 1)?;
                    let indices = if rec.num_indices == 0 {
                        Vec::new()
                    } else {
                        // Threaded parameters pass through unchanged. Like
                        // the child's indices, they are scoped inside its
                        // argument telescope.
                        let depth = u32::try_from(recursive.binders.len())
                            .map_err(|_| unsupported("recursive child arity"))?;
                        let mut indices = Vec::new();
                        for value in &values {
                            reserve(&mut indices, self.limits.max_application_args)?;
                            indices.push(self.lift(value, depth)?);
                        }
                        let child_indices = self.indexed_recursive_field_arguments(
                            &recursive,
                            logical_type,
                            &family,
                            rec.num_indices as usize,
                        )?;
                        for (domain, index) in index_domains.iter().zip(&child_indices) {
                            reserve(&mut indices, self.limits.max_application_args)?;
                            indices.push(indexed::runtime_index_argument(domain, index));
                        }
                        indices
                    };
                    let (hypothesis, type_) = self.recursive_hypothesis(
                        &recursive,
                        callee,
                        field,
                        &hypothesis_type,
                        &indices,
                    )?;
                    hypotheses.push((marker, hypothesis, type_));
                }
            }
            // The admitted recursor puts IHs after all constructor fields.
            for (marker, _, _) in &hypotheses {
                self.tick()?;
                body = self.minor_apply(
                    body,
                    Expr::fvar(marker.clone()),
                    nat::MinorApplication::Strict,
                )?;
            }
            for argument in (0..extra).rev() {
                body =
                    self.minor_apply(body, variable(argument + 1)?, nat::MinorApplication::Strict)?;
            }
            for (marker, hypothesis, type_) in hypotheses.into_iter().rev() {
                self.tick()?;
                let abstracted = body
                    .lift_loose(0, 1)
                    .and_then(|lifted| lifted.abstract_fvar(&marker, 0))
                    .map_err(|_| unsupported("recursive data hypothesis scope"))?;
                // Every preexisting loose index was lifted; a new loose #0
                // can only be this marker. Check individually so an ignored
                // child is not forced merely because another child is used.
                if abstracted.has_loose_bvar(0) {
                    body = Expr::let_e(marker.0, type_, hypothesis, abstracted, false);
                }
            }
            reserve(&mut branches, self.limits.max_lambda_bindings)?;
            branches.push(Expr::lam(
                Name::num(case_name.clone(), index as u64),
                family.clone(),
                body,
                BinderInfo::Default,
            ));
            reserve(&mut constructors, self.limits.fir.max_constructors)?;
            constructors.push(ctor.name.clone());
        }
        reserve(&mut self.variant_cases, self.limits.fir.max_functions)?;
        self.variant_cases.push(ConstructorCaseBinding {
            name: case_name.clone(),
            constructors,
            result,
        });
        let mut arguments = Vec::new();
        for (position, _) in &threaded {
            reserve(&mut arguments, self.limits.max_application_args)?;
            arguments.push(parameter_arguments[*position].clone());
        }
        for (position, arg) in args[rec.rules.len() + 1..].iter().enumerate() {
            reserve(&mut arguments, self.limits.max_application_args)?;
            arguments.push(match index_domains.get(position) {
                Some(domain) => indexed::runtime_index_argument(domain, arg),
                None => arg.clone(),
            });
        }
        Ok(Some(Recursion {
            name: Name::num(super::name("_fln_runtime_data_rec"), id),
            self_type,
            domains,
            parameters,
            case: variants::Case {
                name: case_name,
                major: variable(extra)?,
                branches,
                result,
                boxed_result,
            },
            arguments,
            adapter,
        }))
    }
}

#[cfg(test)]
mod tests;
