//! Source mutual blocks share local family assumptions, never provisional globals.
//! All headers precede all bodies. The sole output is one candidate authority unit
//! for the ordinary kernel and independent-checker admission path.
use super::*;
use crate::inductive::mutual_inductive_with_promoted_parameters;
use fln_core::name::LeafView;
use std::collections::HashSet;

fn header_error(error: MutualHeaderError) -> NatDefinitionElabError {
    failure(SourceInferenceError::MutualHeader(error))
}

/// A member's universe names as the pin's mismatch message lists them: the declared
/// `.{…}` names, then the section's `universe` names, each reversed (`expandDeclId`
/// conses each onto `levelNames`). Measured at the pin: `universe w x` with
/// `Forest.{v}` prints `` `v`, `x`, `w` ``.
fn printed_levels(header: &Header<'_>, scope: &SourceScope) -> Vec<Name> {
    let declared = &header.context.level_params[..header.context.explicit_levels];
    declared
        .iter()
        .rev()
        .chain(scope.universes.iter().rev())
        .cloned()
        .collect()
}

/// A binder name this elaborator generated (`Context::fresh_name`) for an anonymous
/// binder. It stands for the macro-scoped name the pin generates there.
fn generated(name: &Name) -> bool {
    name.has_macro_scopes()
        || (matches!(name.leaf_view(), LeafView::Num(_))
            && name.parent() == Name::from_components(["_fln_source"]))
}

pub(super) fn family_type(
    header: &Header<'_>,
    level: &Level,
    budget: RecordBudget,
) -> Result<Expr, NatDefinitionElabError> {
    let mut closer = Builder {
        remaining: budget.max_nodes,
    };
    let result = closer
        .close(&header.indices, Expr::sort(level.clone()), false, false)
        .map_err(|e| failure(SourceInferenceError::Inductive(e.into())))?;
    closer
        .close(&header.parameters, result, false, false)
        .map_err(|e| failure(SourceInferenceError::Inductive(e.into())))
}

/// Elaborate two to eight uniform, positive families as one indivisible
/// candidate. This is source elaboration, not admission. Unsupported nested
/// families, negative occurrences and nonuniform parameters are refused by the
/// shared native inductive generator; no member is installed speculatively.
pub(in crate::source) fn elaborate_mutual(
    syntax: &[Syntax],
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    elaborate_mutual_core(syntax, env, kernel, budget, scope, false)
        .map(|result| result.declaration)
}

pub(in crate::source) fn elaborate_mutual_with_effects(
    syntax: &[Syntax],
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
) -> Result<SourceInductive, NatDefinitionElabError> {
    elaborate_mutual_core(syntax, env, kernel, budget, scope, true)
}

fn elaborate_mutual_core(
    syntax: &[Syntax],
    env: &Environment,
    kernel: Budget,
    budget: RecordBudget,
    scope: &SourceScope,
    allow_auxiliary_declarations: bool,
) -> Result<SourceInductive, NatDefinitionElabError> {
    if !(2..=8).contains(&syntax.len()) {
        return Err(invalid());
    }
    // The pin's checkClass rejects classes in every multi-family block,
    // independently of whether the kernel could admit the mutual inductives.
    if syntax.iter().any(is_class_inductive) {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "mutual inductive blocks without classes",
        });
    }
    // The pin elaborates all headers before all constructors under the first
    // family's withDeclName scope. Keep that one generator and the checked
    // quotation predecessor across otherwise isolated local contexts.
    let mut headers = Vec::with_capacity(syntax.len());
    let mut auxiliary_environment = env.clone();
    let mut auxiliary_declarations = Vec::new();
    let mut aux_names = None;
    for syntax in syntax {
        let mut parsed = header(
            syntax,
            &auxiliary_environment,
            kernel,
            budget,
            scope,
            HeaderSetup {
                allow_auxiliary_declarations,
                aux_names,
                ..Default::default()
            },
        )?;
        aux_names = parsed.context.aux_names.clone();
        auxiliary_environment = parsed.context.txn.env.clone();
        auxiliary_declarations.append(&mut parsed.context.auxiliary_declarations);
        headers.push(parsed);
    }
    for header in &mut headers {
        header.context.txn.env = auxiliary_environment.clone();
    }
    let mut names = HashSet::new();
    for h in &headers {
        if !names.insert(h.name.clone()) {
            return Err(invalid());
        }
    }
    // The pin's header checks, in its order: universe names, then the parameter count
    // over every member, then each later member's parameters against the first's (below,
    // binder annotation, name, type), and the result sort last.
    let first_levels = printed_levels(&headers[0], scope);
    for h in &headers[1..] {
        let levels = printed_levels(h, scope);
        if levels != first_levels {
            return Err(header_error(MutualHeaderError::UniverseParameters {
                declaration: h.short_name.clone(),
                names: levels,
                first: headers[0].short_name.clone(),
                first_names: first_levels,
            }));
        }
    }
    for h in &headers[1..] {
        if h.parameters.len() != headers[0].parameters.len() {
            return Err(header_error(MutualHeaderError::ParameterCount {
                declaration: h.short_name.clone(),
                count: h.parameters.len(),
                first: headers[0].short_name.clone(),
                first_count: headers[0].parameters.len(),
            }));
        }
    }
    // A universe hole in a member's parameters or indices (`α : Type _`, an auto-bound
    // implicit) becomes a level parameter `u_1`, … as in a single family. Members generalize
    // separately, before their parameters are compared, so equal headers name the same
    // parameter; a constructor can no longer constrain the hole, which only refuses more.
    for h in &mut headers {
        let roots: Vec<Expr> = h
            .parameters
            .iter()
            .chain(&h.indices)
            .map(|local| local.type_.clone())
            .collect();
        h.context.generalize_declaration_universes(&roots)?;
    }
    // Every member declares the same names (checked above).
    let declared_levels =
        headers[0].context.level_params[..headers[0].context.explicit_levels].to_vec();
    let mut levels = declared_levels.clone();
    for h in &headers {
        for level in &h.context.level_params {
            if !levels.contains(level) {
                levels.push(level.clone());
            }
        }
    }
    let mut common = Vec::<LocalDecl>::new();
    for (family, h) in headers.iter_mut().enumerate() {
        let replacements: Vec<_> = h
            .parameters
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let id = FVarId(Name::num(
                    Name::from_components(["_fln_mutual_param"]),
                    i as u64,
                ));
                (p.id.clone(), Expr::fvar(id))
            })
            .collect();
        // Validate every original parameter before conversion can discard an
        // ascription. A sibling must not borrow the first family's validity.
        for p in &h.parameters {
            checked_type(&mut h.context, p.type_.clone(), budget)?;
        }
        for (i, p) in h.parameters.iter_mut().enumerate() {
            let ty = h.context.instantiate(&p.type_)?;
            h.context.require_resolved(std::slice::from_ref(&ty))?;
            p.type_ = rename(&mut h.context, ty, &replacements)?;
            let ExprNode::FVar { id } = replacements[i].1.node() else {
                unreachable!()
            };
            p.id = id.clone();
        }
        // Indices get block-unique identities too: promotion renames a
        // sibling's constructor fields onto the first family's indices, and
        // locals from different members' contexts may share a name.
        let mut index_replacements = Vec::new();
        for (j, index) in h.indices.iter_mut().enumerate() {
            let ty = h.context.instantiate(&index.type_)?;
            h.context.require_resolved(std::slice::from_ref(&ty))?;
            let ty = rename(&mut h.context, ty, &replacements)?;
            index.type_ = rename(&mut h.context, ty, &index_replacements)?;
            let id = FVarId(Name::num(
                Name::num(Name::from_components(["_fln_mutual_index"]), family as u64),
                j as u64,
            ));
            index_replacements.push((index.id.clone(), Expr::fvar(id.clone())));
            index.id = id;
        }
        // Canonicalize written parameters without discarding the lexical
        // section context used by their domains and by later constructor fields.
        h.context.txn.lctx = scope.variables.locals().clone();
        for (i, p) in h.parameters.iter_mut().enumerate() {
            if family == 0 {
                common.push(p.clone());
            } else {
                if p.binder_info != common[i].binder_info {
                    return Err(header_error(MutualHeaderError::BinderAnnotation {
                        parameter: p.user_name.clone(),
                    }));
                }
                let anonymous_instances = p.binder_info == BinderInfo::InstImplicit
                    && generated(&p.user_name)
                    && generated(&common[i].user_name);
                if p.user_name != common[i].user_name && !anonymous_instances {
                    return Err(header_error(MutualHeaderError::ParameterNames {
                        found: p.user_name.clone(),
                        expected: common[i].user_name.clone(),
                    }));
                }
                h.context
                    .txn
                    .unify(&p.type_, &common[i].type_, UnificationBudget::new(kernel))
                    .map_err(|e| failure(SourceInferenceError::Unification(Box::new(e))))?;
                p.type_ = common[i].type_.clone();
            }
            h.context.txn.lctx.add_param(
                p.id.clone(),
                p.user_name.clone(),
                p.type_.clone(),
                p.binder_info,
            );
        }
        h.context.level_params = levels.clone();
        h.context.explicit_levels = declared_levels.len();
    }
    let mut explicit = None::<Level>;
    // The offset of a result some member wrote with a hole, as `Type _`. Each member's hole is
    // its own, so only `?r + k` can be told to be one sort for the whole block.
    let mut open = None::<u32>;
    for h in &headers {
        if let Some(level) = &h.explicit {
            if level.has_mvar() {
                let offset = level.get_offset();
                if !is_hole(level.get_level_offset()) || open.is_some_and(|k| k != offset) {
                    return Err(failure(SourceInferenceError::Inductive(
                        InductiveError::UnsupportedSort,
                    )));
                }
                open = Some(offset);
                continue;
            }
            // The bootstrap option changes only the source heuristic. All
            // members still need the same result universe, and the mutual
            // generator retains Prop-only elimination when it may be zero.
            if !check_resulting_universe(scope, level)
                || explicit
                    .as_ref()
                    .is_some_and(|other| other.normalize_fixpoint() != level.normalize_fixpoint())
            {
                return Err(failure(SourceInferenceError::Inductive(
                    InductiveError::UnsupportedSort,
                )));
            }
            explicit = Some(level.clone());
        }
    }
    let ids: Vec<_> = (0..headers.len())
        .map(|i| {
            FVarId(Name::num(
                Name::from_components(["_fln_mutual_family"]),
                i as u64,
            ))
        })
        .collect();
    let mut provisionals = Vec::new();
    let family_names: Vec<_> = headers.iter().map(|h| h.name.clone()).collect();
    let protected_families: Vec<_> = headers
        .iter()
        .filter(|h| h.is_protected)
        .map(|h| h.name.clone())
        .collect();
    let mut all_bodies = Vec::new();
    let mut base = LocalContext::new();
    for i in 0..headers.len() {
        // The siblings share a result sort, but each elaborator owns its
        // own universe store. Never export a hole to the next context.
        let provisional = match (&explicit, &headers[i].explicit) {
            (Some(level), _) | (None, Some(level)) => level.clone(),
            (None, None) => headers[i]
                .context
                .level()?
                .add_offset(open.unwrap_or(0))
                .map_err(|_| invalid())?,
        };
        let initial_types = headers
            .iter()
            .map(|h| family_type(h, &provisional, budget))
            .collect::<Result<Vec<_>, _>>()?;
        let h = &mut headers[i];
        h.context.txn.env = auxiliary_environment.clone();
        h.context.aux_names = aux_names.clone();
        h.context.protected_declarations = protected_families.clone();
        for ((id, name), ty) in ids.iter().zip(&family_names).zip(&initial_types) {
            h.context.tick()?;
            h.context
                .txn
                .lctx
                .add_param(id.clone(), name.clone(), ty.clone(), BinderInfo::Default);
        }
        if i == 0 {
            base = h.context.txn.lctx.clone();
        }
        let result = bodies(
            &mut h.context,
            &h.parameters,
            &h.indices,
            &ids[i],
            h.ctors,
            budget,
        )?;
        auxiliary_environment = h.context.txn.env.clone();
        aux_names = h.context.aux_names.clone();
        auxiliary_declarations.append(&mut h.context.auxiliary_declarations);
        // A member's constructors can fix the shared result; later members then start from it.
        let settled = instantiate_level(&h.context, &provisional)?;
        if !settled.has_mvar() {
            explicit = Some(settled);
        }
        provisionals.push(provisional);
        for name in &h.context.level_params {
            if !levels.contains(name) {
                levels.push(name.clone());
            }
        }
        all_bodies.push(result);
    }
    // One result universe serves the whole block, so every member's fields bound it before any
    // member's own holes are fitted to it.
    let result_level = if let Some(level) = explicit {
        for (h, provisional) in headers.iter_mut().zip(&provisionals) {
            settle_result_sort(&mut h.context, provisional, &level)?;
            if let Some(written) = &h.explicit {
                settle_result_sort(&mut h.context, written, &level)?;
            }
        }
        level
    } else {
        let mut holes = Vec::with_capacity(headers.len());
        for ((h, body), provisional) in headers.iter().zip(&mut all_bodies).zip(&provisionals) {
            instantiate_levels(&h.context, &mut body.field_universes)?;
            let written = instantiate_level(&h.context, provisional)?;
            holes.push(result_hole(&written)?.ok_or_else(invalid)?);
        }
        let top = holes.iter().map(|(_, offset)| *offset).max().unwrap_or(0);
        let proofs = top == 0
            && prop_candidate(
                &mut headers[0].context,
                &all_bodies
                    .iter()
                    .map(|body| {
                        (
                            body.constructors.as_slice(),
                            body.field_universes.as_slice(),
                        )
                    })
                    .collect::<Vec<_>>(),
                &ids,
            )?;
        let value = if proofs {
            Level::zero()
        } else {
            let mut bounds = ResultBounds::default();
            for ((h, body), (hole, own)) in headers.iter_mut().zip(&all_bodies).zip(&holes) {
                bounds.collect(&mut h.context, (hole, *own), top, &body.field_universes)?;
            }
            bounds.solve(&raise(&holes[0].0, top)?, top)?
        };
        for (h, (hole, own)) in headers.iter_mut().zip(&holes) {
            assign_universe(&mut h.context, hole, raise(&value, top - own)?)?;
        }
        raise(&value, top)?
    };
    if !check_resulting_universe(scope, &result_level) {
        return Err(failure(SourceInferenceError::Inductive(
            InductiveError::UnsupportedSort,
        )));
    }
    for (h, body) in headers.iter_mut().zip(&mut all_bodies) {
        propagate_universes(&mut h.context, &result_level, &body.field_universes)?;
        finish_field_universes(&mut h.context, &mut body.field_universes)?;
    }
    for header in &mut headers {
        header.context.txn.env = auxiliary_environment.clone();
    }
    for (h, body) in headers.iter_mut().zip(&mut all_bodies) {
        for ctor in &mut body.constructors {
            for field in &mut ctor.fields {
                field.type_ = h.context.instantiate(&field.type_)?;
                h.context
                    .require_resolved(std::slice::from_ref(&field.type_))?;
            }
            for index in &mut ctor.result_indices {
                *index = h.context.instantiate(index)?;
            }
        }
    }
    // The pin promotes a prefix of indices fixed across the whole block to
    // parameters (`fixedIndicesToParams` over every member): measured at the pin,
    // `Tree`/`Forest : Nat → Type` whose constructors all take and return `(n : Nat)`
    // print `number of parameters: 1`. The family types are unchanged; every
    // member's promoted parameters are the first member's indices.
    let count = {
        let families: Vec<_> = headers
            .iter()
            .zip(&all_bodies)
            .zip(&ids)
            .map(|((h, body), id)| (h.indices.clone(), id.clone(), body.constructors.clone()))
            .collect();
        let families: Vec<_> = families
            .iter()
            .map(|(indices, id, constructors)| PromotionFamily {
                indices,
                id,
                constructors,
            })
            .collect();
        let parameters = headers[0].parameters.clone();
        promotable_indices(&mut headers[0].context, &base, &parameters, &families)?
    };
    let mut promoted: Vec<Vec<Vec<LocalDecl>>> = all_bodies
        .iter()
        .map(|body| vec![Vec::new(); body.constructors.len()])
        .collect();
    if count > 0 {
        let lead: Vec<LocalDecl> = headers[0].indices[..count].to_vec();
        for ((h, body), own_binders) in headers.iter_mut().zip(&mut all_bodies).zip(&mut promoted) {
            let own: Vec<LocalDecl> = h.indices.drain(..count).collect();
            let to_lead: Vec<_> = own
                .iter()
                .zip(&lead)
                .map(|(own, lead)| (own.id.clone(), Expr::fvar(lead.id.clone())))
                .collect();
            for index in &mut h.indices {
                index.type_ = rename(&mut h.context, index.type_.clone(), &to_lead)?;
            }
            *own_binders = promote_constructors(
                &mut h.context,
                &lead,
                &mut body.constructors,
                Some(&mut body.field_universes),
            )?;
            // A member keeps its own binder name in its own type; the identity,
            // domain and binder style are the first member's, as the block shares them.
            h.parameters
                .extend(own.into_iter().zip(&lead).map(|(mut own, lead)| {
                    own.id = lead.id.clone();
                    own.type_ = lead.type_.clone();
                    own.binder_info = lead.binder_info;
                    own
                }));
        }
    }
    let final_types = headers
        .iter()
        .map(|h| family_type(h, &result_level, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let mut roots = final_types.clone();
    for (body, own_binders) in all_bodies.iter().zip(&promoted) {
        roots.extend(own_binders.iter().flatten().map(|b| b.type_.clone()));
        for ctor in &body.constructors {
            roots.extend(ctor.fields.iter().map(|f| f.type_.clone()));
            roots.extend(ctor.result_indices.iter().cloned());
        }
    }
    for (h, body) in headers.iter_mut().zip(&mut all_bodies) {
        h.context.level_params = levels.clone();
        for (annotation, locals) in std::mem::take(&mut body.annotations) {
            let mut final_context = LocalContext::new();
            for local in locals.decls() {
                h.context.tick()?;
                let ty = ids
                    .iter()
                    .position(|id| id == &local.id)
                    .map_or_else(|| local.type_.clone(), |i| final_types[i].clone());
                if let Some(value) = &local.value {
                    final_context.add_let(
                        local.id.clone(),
                        local.user_name.clone(),
                        ty,
                        value.clone(),
                    );
                } else {
                    final_context.add_param(
                        local.id.clone(),
                        local.user_name.clone(),
                        ty,
                        local.binder_info,
                    );
                }
            }
            h.context.txn.lctx = final_context;
            checked_type(&mut h.context, annotation, budget)?;
        }
    }
    // All members share one uniform section telescope, including dependencies
    // used only by a sibling. Provisional local family types intentionally had
    // only written parameters; supply the captured prefix at every replacement.
    let context = &mut headers[0].context;
    let section = section_prefix(context, &mut roots)?;
    let level_params = context.declaration_levels(&roots)?;
    let mut replacements = Vec::new();
    for (id, name) in ids.into_iter().zip(&family_names) {
        context.tick()?;
        let mut value = Expr::const_(
            name.clone(),
            level_params.iter().cloned().map(Level::param).collect(),
        );
        for parameter in &section {
            context.tick()?;
            value = Expr::app(value, Expr::fvar(parameter.id.clone()));
        }
        replacements.push((id, value));
    }
    let mut specs = Vec::new();
    for ((mut h, mut body), own_binders) in headers.into_iter().zip(all_bodies).zip(&mut promoted) {
        for binder in own_binders.iter_mut().flatten() {
            binder.type_ = rename(&mut h.context, binder.type_.clone(), &replacements)?;
        }
        for ctor in &mut body.constructors {
            for field in &mut ctor.fields {
                field.type_ = rename(&mut h.context, field.type_.clone(), &replacements)?;
            }
            for index in &mut ctor.result_indices {
                *index = rename(&mut h.context, index.clone(), &replacements)?;
            }
        }
        h.parameters.splice(0..0, section.iter().cloned());
        specs.push(InductiveSpec {
            name: h.name,
            level_params: level_params.clone(),
            parameters: h.parameters,
            indices: h.indices,
            constructors: body.constructors,
            result_level: result_level.clone(),
        });
    }
    let declaration = if let Some(declaration) = crate::inductive::nested_inductive_declaration(
        &auxiliary_environment,
        &specs,
        budget,
        &promoted,
    )
    .map_err(|e| failure(SourceInferenceError::Inductive(e)))?
    {
        declaration
    } else {
        mutual_inductive_with_promoted_parameters(&specs, budget, &promoted)
            .map_err(|e| failure(SourceInferenceError::Inductive(e)))?
    };
    Ok(SourceInductive {
        declaration,
        auxiliary_declarations,
    })
}
