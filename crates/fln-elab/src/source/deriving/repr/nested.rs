//! The pin derives a nested family's printer as a partial helper with a local
//! recursive Repr instance (Deriving/Util.lean and Deriving/Repr.lean). Its
//! logical interface remains opaque: only the separately admitted executable
//! companion may inspect the receiver or call the printer recursively.
use super::*;
use fln_env::constants::OpaqueVal;

fn helper_at(
    context: &mut Context,
    reference: &LocalDecl,
    arguments: &[Expr],
    dictionaries: &[LocalDecl],
) -> Result<Typed, NatDefinitionElabError> {
    let mut helper = value(reference);
    for argument in arguments {
        let argument = typed(context, argument.clone())?;
        helper = context.match_apply(helper, argument)?;
    }
    for dictionary in dictionaries {
        helper = context.match_apply(helper, value(dictionary))?;
    }
    Ok(helper)
}

/// Install the same local instance that `mkLocalInstanceLetDecls` builds. The
/// family indices stay universally quantified, so a constructor may refine
/// them without fixing recursive dictionary search to the original receiver.
fn recursive_dictionary(
    context: &mut Context,
    reference: &LocalDecl,
    header: &[LocalDecl],
    indices: &[LocalDecl],
    target: &Expr,
    num_parameters: usize,
) -> Result<LocalDecl, NatDefinitionElabError> {
    let count = num_parameters + indices.len();
    let arguments: Vec<_> = header[..count]
        .iter()
        .map(|parameter| Expr::fvar(parameter.id.clone()))
        .collect();
    let printer = helper_at(context, reference, &arguments, &header[count..])?;
    let carrier = typed(context, target.clone())?;
    let dictionary = call(context, "Repr.mk", &[carrier, printer])?;
    let dictionary = bind(context, dictionary, indices)?;
    let id = FVarId(context.fresh_name()?);
    Ok(context
        .txn
        .lctx
        .add_let(id, named("localinst"), dictionary.type_, dictionary.value)
        .clone())
}

struct Body<'a> {
    family: &'a InductiveVal,
    parameters: &'a [LocalDecl],
    indices: &'a [LocalDecl],
    target: &'a Expr,
    header: &'a [LocalDecl],
    reference: &'a LocalDecl,
}

impl Body<'_> {
    fn elaborate(
        &self,
        context: &mut Context,
        receiver: &LocalDecl,
        precedence: &LocalDecl,
    ) -> Result<Typed, NatDefinitionElabError> {
        let family = self.family;
        let cases = Name::str(family.base.name.clone(), "casesOn");
        if !context.is_auxiliary_recursor(&cases)? {
            return Err(unsupported(&family.base.name));
        }
        let mut function = context.constant(&cases)?;
        for parameter in self.parameters {
            function = context.match_apply(function, value(parameter))?;
        }
        let result_type = Expr::forall_e(
            named("prec"),
            nat_const(),
            Expr::const_(named("Std.Format"), Vec::new()),
            BinderInfo::Default,
        );
        let mut motive = Expr::lam(
            Name::anonymous(),
            self.target.clone(),
            result_type.clone(),
            BinderInfo::Default,
        );
        for index in self.indices.iter().rev() {
            context.tick()?;
            motive = Expr::lam(
                index.user_name.clone(),
                index.type_.clone(),
                motive
                    .abstract_fvar(&index.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                index.binder_info,
            );
        }
        let motive = typed(context, motive)?;
        function = context.match_apply(function, motive)?;
        for index in self.indices {
            function = context.match_apply(function, value(index))?;
        }
        function = context.match_apply(function, value(receiver))?;
        for name in &family.ctors {
            context.tick()?;
            let Some(ConstantInfo::Ctor(constructor)) = context.txn.env.find(name).cloned() else {
                return Err(unsupported(&family.base.name));
            };
            if constructor.is_unsafe
                || constructor.induct != family.base.name
                || constructor.num_params != family.num_params
            {
                return Err(unsupported(&family.base.name));
            }
            if constructor.num_fields as usize > crate::records::RecordBudget::default().max_binders
            {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let function_type = context.whnf(&function.type_)?;
            let ExprNode::ForallE { binder_type, .. } = function_type.node() else {
                return Err(unsupported(&family.base.name));
            };
            let saved = context.txn.lctx.clone();
            let mut cursor = binder_type.clone();
            let mut fields = Vec::new();
            for _ in 0..constructor.num_fields {
                fields.push(open_binder(context, &mut cursor)?);
            }
            // The pin explicitly calls this helper for a direct recursive
            // field. Containers and aliases instead use their actual Repr
            // dictionary, with the local recursive dictionary in scope.
            let mut printers = Vec::new();
            for field in &fields {
                let domain = context.instantiate(&field.type_)?;
                let mut head = &domain;
                let mut argument_count = 0usize;
                while let ExprNode::App { f, .. } = head.node() {
                    context.tick()?;
                    argument_count = argument_count.saturating_add(1);
                    head = f;
                }
                if matches!(head.node(), ExprNode::Const { name, .. } if name == &family.base.name)
                {
                    let count = self.parameters.len() + self.indices.len();
                    if argument_count != count {
                        return Err(unsupported(&family.base.name));
                    }
                    // Allocate only the already bounded family telescope.
                    // Other field types need ordinary dictionary search and
                    // never allocate an irrelevant application argument list.
                    let mut arguments = Vec::with_capacity(count);
                    let mut cursor = &domain;
                    while let ExprNode::App { f, a } = cursor.node() {
                        context.tick()?;
                        arguments.push(a.clone());
                        cursor = f;
                    }
                    arguments.reverse();
                    let helper =
                        helper_at(context, self.reference, &arguments, &self.header[count..])?;
                    printers.push(Some(context.match_apply(helper, value(field))?));
                } else {
                    printers.push(None);
                }
            }
            context.constrain_type(&cursor, &result_type)?;
            let prec = open_binder(context, &mut cursor)?;
            let format = inductive_format(
                context,
                &constructor,
                self.parameters,
                &fields,
                &printers,
                &prec,
            )?;
            context.constrain_type(&format.type_, &cursor)?;
            fields.push(prec);
            let branch = bind(context, format, &fields)?;
            function = context.match_apply(function, branch)?;
            context.txn.lctx = saved;
        }
        context.match_apply(function, value(precedence))
    }
}

pub(super) fn elaborate(
    context: &mut Context,
    family: &InductiveVal,
    parameters: &[LocalDecl],
    indices: &[LocalDecl],
    target: &Expr,
    header: &[LocalDecl],
    instance: Name,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let helper = Name::str(instance.clone(), "repr");
    let executable = Name::str(helper.clone(), "_unsafe_rec");
    let receiver = local(context, named("x"), target.clone(), BinderInfo::Default)?;
    let precedence = local(context, named("prec"), nat_const(), BinderInfo::Default)?;
    let mut helper_header = header.to_vec();
    helper_header.extend([receiver.clone(), precedence.clone()]);
    let nil = context.constant(&named("Std.Format.nil"))?;
    let helper_type = close(context, nil, &helper_header)?.type_;
    // Find the witness before installing the recursive dictionary. The
    // executable function must never justify its own logical inhabitance.
    let witness = context.partial_inhabitant(&helper_type)?;
    let reference = local(
        context,
        Name::anonymous(),
        helper_type.clone(),
        BinderInfo::Default,
    )?;
    let dictionary = recursive_dictionary(
        context,
        &reference,
        header,
        indices,
        target,
        parameters.len(),
    )?;
    let mut body = Body {
        family,
        parameters,
        indices,
        target,
        header,
        reference: &reference,
    }
    .elaborate(context, &receiver, &precedence)?;
    body.value = Expr::let_e(
        dictionary.user_name,
        dictionary.type_,
        dictionary
            .value
            .ok_or_else(|| failure(SourceInferenceError::Scope))?,
        body.value
            .abstract_fvar(&dictionary.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?,
        false,
    );
    let mut implementation = bind(context, body, &helper_header)?;
    context.constrain_type(&implementation.type_, &helper_type)?;
    let levels: Vec<_> = family
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let abstracted = implementation
        .value
        .abstract_fvar(&reference.id, 0)
        .map_err(|_| failure(SourceInferenceError::Scope))?;
    implementation.value = context.substitute(
        &abstracted,
        &Expr::const_(executable.clone(), levels.clone()),
    )?;
    context.require_resolved(&[implementation.value.clone(), implementation.type_.clone()])?;
    if implementation.value.has_fvar() || implementation.value.has_loose_bvars() {
        return Err(failure(SourceInferenceError::Scope));
    }
    let mut printer = Typed {
        value: Expr::const_(helper.clone(), levels),
        type_: helper_type.clone(),
    };
    for parameter in header {
        printer = context.match_apply(printer, value(parameter))?;
    }
    let carrier = typed(context, target.clone())?;
    let dictionary = call(context, "Repr.mk", &[carrier, printer])?;
    let instance_term = close(context, dictionary, header)?;
    let helper_base = ConstantVal {
        name: helper.clone(),
        level_params: family.base.level_params.clone(),
        type_: helper_type,
    };
    Ok(DerivedInstance {
        declarations: vec![
            Declaration::Opaque(OpaqueVal {
                base: helper_base.clone(),
                value: witness,
                is_unsafe: false,
                all: vec![helper],
            }),
            Declaration::Mutual(vec![DefinitionVal {
                base: ConstantVal {
                    name: executable.clone(),
                    ..helper_base
                },
                value: implementation.value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Partial,
                all: vec![executable],
            }]),
            Declaration::Defn(DefinitionVal {
                base: ConstantVal {
                    name: instance.clone(),
                    level_params: family.base.level_params.clone(),
                    type_: instance_term.type_,
                },
                value: instance_term.value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![instance.clone()],
            }),
        ],
        instance,
    })
}
