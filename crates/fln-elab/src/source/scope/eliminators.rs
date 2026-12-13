//! Source requests for `cases_eliminator`, `induction_eliminator` and `elab_as_elim`.
//! Syntax describes a request only; registration validates the admitted declaration's
//! actual type against the checked environment.
use super::*;
use crate::custom_eliminators::{CustomEliminator, CustomEliminatorEntry, CustomEliminatorError};
use crate::eliminator_tags::EliminatorTagError;

const MAX_ATTRIBUTE_ITEMS: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Cases,
    Induction,
    ElabAsElim,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Global,
    Local,
    Scoped,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub target: Target,
    pub kind: Kind,
}

fn refused(expected: &'static str) -> NatDefinitionElabError {
    NatDefinitionElabError::UnexpectedSyntax { expected }
}

pub(in crate::source) fn custom_error(error: CustomEliminatorError) -> NatDefinitionElabError {
    match error {
        CustomEliminatorError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::CustomEliminator(error)),
    }
}

pub(in crate::source) fn tag_error(error: EliminatorTagError) -> NatDefinitionElabError {
    match error {
        EliminatorTagError::Limit => failure(SourceInferenceError::ResourceLimit),
        error => failure(SourceInferenceError::EliminatorTags(error)),
    }
}

pub(in crate::source) fn attribute(
    syntax: &Syntax,
) -> Result<Option<Request>, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &parts[1] else {
        return Ok(None);
    };
    if kind != &parser_kind(&["Attr", "simple"]) {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
        return Ok(None);
    };
    let target = if val == &Name::from_components(["cases_eliminator"]) {
        Target::Cases
    } else if val == &Name::from_components(["induction_eliminator"]) {
        Target::Induction
    } else if val == &Name::from_components(["elab_as_elim"]) {
        Target::ElabAsElim
    } else {
        return Ok(None);
    };
    expect_empty_null(argument, "eliminator attribute without arguments")?;
    let scope = expect_node(
        &parts[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute kind",
    )?;
    let kind = match expect_null_args(&scope[0], "eliminator attribute kind")? {
        [] => Kind::Global,
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "local"]),
                1,
                "local attribute",
            )?;
            expect_atom(&parts[0], "local", "local attribute keyword")?;
            if target == Target::ElabAsElim {
                return Err(refused("global elab_as_elim attribute"));
            }
            Kind::Local
        }
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped attribute",
            )?;
            expect_atom(&parts[0], "scoped", "scoped attribute keyword")?;
            if target == Target::ElabAsElim {
                return Err(refused("global elab_as_elim attribute"));
            }
            Kind::Scoped
        }
        _ => return Err(refused("global, local or scoped eliminator attribute")),
    };
    Ok(Some(Request { target, kind }))
}

pub fn registrations(syntax: &Syntax) -> Result<Vec<Request>, NatDefinitionElabError> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(Vec::new());
    };
    if kind != &parser_kind(&["Command", "declaration"]) {
        return Ok(Vec::new());
    }
    let [modifiers, declaration] = args.as_slice() else {
        return Err(refused("a declaration"));
    };
    let modifiers = expect_node(
        modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    let mut rows = Vec::new();
    for syntax in visibility::attributes(&modifiers[1])? {
        if rows.len() >= MAX_ATTRIBUTE_ITEMS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if let Some(request) = attribute(syntax)? {
            rows.push(request);
        }
    }
    if !rows.is_empty()
        && ![
            "definition",
            "abbrev",
            "opaque",
            "axiom",
            "theorem",
            "instance",
        ]
        .iter()
        .any(|kind| declaration.kind() == Some(&parser_kind(&["Command", kind])))
    {
        return Err(refused("eliminator attribute on one admitted constant"));
    }
    Ok(rows)
}

pub fn command(syntax: &Syntax) -> Result<(Vec<Request>, Vec<Name>), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "attribute"]),
        5,
        "attribute command",
    )?;
    expect_atom(&parts[0], "attribute", "attribute keyword")?;
    expect_atom(&parts[1], "[", "attribute opener")?;
    expect_atom(&parts[3], "]", "attribute closer")?;
    let entries = expect_null_args(&parts[2], "attribute list")?;
    if entries.len() > MAX_ATTRIBUTE_ITEMS * 2 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if entries.is_empty() || entries.len() % 2 == 0 {
        return Err(refused("a nonempty attribute list"));
    }
    let mut requests = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if index % 2 == 0 {
            // None of the three eliminator attributes support erasure at the pin.
            requests.push(attribute(entry)?.ok_or_else(|| refused("an eliminator attribute"))?);
        } else {
            expect_atom(entry, ",", "attribute separator")?;
        }
    }
    let declarations = expect_null_args(&parts[4], "attribute declarations")?;
    if declarations.len() > MAX_ATTRIBUTE_ITEMS {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if declarations.is_empty() {
        return Err(refused("attribute declarations"));
    }
    let declarations = declarations
        .iter()
        .map(|syntax| {
            let Syntax::Ident { val, .. } = syntax else {
                return Err(refused("an attribute declaration name"));
            };
            Ok(val.clone())
        })
        .collect::<Result<_, _>>()?;
    Ok((requests, declarations))
}

/// Apply all requested eliminator attributes in source order atomically.
/// Returns the successor environment and any `local` custom-eliminator rows.
pub fn apply(
    environment: &Environment,
    scope: &mut SourceScope,
    declaration: &Name,
    requests: &[Request],
    imported_target: bool,
) -> Result<(Environment, Vec<CustomEliminator>), NatDefinitionElabError> {
    let mut next = environment.clone();
    let mut scopes = scope.custom_eliminator_scopes.clone();
    let mut locals = Vec::new();
    for request in requests {
        match request.target {
            Target::ElabAsElim => {
                if request.kind != Kind::Global {
                    return Err(refused("global elab_as_elim attribute"));
                }
                if imported_target {
                    return Err(refused("elab_as_elim on a current-module declaration"));
                }
                next = crate::eliminator_tags::register_source_elab_as_elim(&next, declaration)
                    .map_err(tag_error)?;
            }
            Target::Cases | Target::Induction => {
                let induction = request.target == Target::Induction;
                let eliminator = crate::custom_eliminators::extract_custom_eliminator(
                    &next,
                    declaration,
                    induction,
                )
                .map_err(custom_error)?;
                match request.kind {
                    Kind::Local => {
                        scopes
                            .register_local(&next, eliminator.clone())
                            .map_err(custom_error)?;
                        locals.push(eliminator);
                    }
                    Kind::Scoped => {
                        if scope.namespace.is_anonymous() {
                            return Err(refused("scoped eliminator attribute inside a namespace"));
                        }
                        next = crate::custom_eliminators::register(
                            &next,
                            CustomEliminatorEntry {
                                eliminator,
                                namespace: Some(scope.namespace.clone()),
                            },
                        )
                        .map_err(custom_error)?;
                    }
                    Kind::Global => {
                        next = crate::custom_eliminators::register(
                            &next,
                            CustomEliminatorEntry {
                                eliminator,
                                namespace: None,
                            },
                        )
                        .map_err(custom_error)?;
                    }
                }
            }
        }
    }
    scope.custom_eliminator_scopes = scopes;
    Ok((next, locals))
}
