//! Native deriving handlers produce ordinary, untrusted declarations. The source
//! command caller admits the entire family and handler batch before publication.
//! Inhabited follows the pin's two passes over constructors: first without new
//! hypotheses, then assuming inhabited parameters and retaining only used ones.
use super::*;
use fln_env::constants::{ConstantInfo, InductiveVal};
mod beq;
mod decidable_eq;
mod delta;
mod hashable;
mod lawful_beq;
mod nonempty;
mod ord;
mod repr;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DerivingError {
    UnsupportedHandler(Name),
    UnsupportedFamily(Name),
    CannotDerive(Name),
    CannotDeriveBEq(Name),
    CannotDeriveReflBEq(Name),
    CannotDeriveLawfulBEq(Name),
    CannotDeriveDecidableEq(Name),
    CannotDeriveHashable(Name),
    CannotDeriveNonempty(Name),
    CannotDeriveOrd(Name),
    CannotDeriveRepr(Name),
    UninferableParameter(Name),
    InstanceDiamond { class: Name, target: Name },
}

impl std::fmt::Display for DerivingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UninferableParameter(name) => write!(
                f,
                "failed to delta derive instance: parameter `{}` cannot be inferred from the result or instance hypotheses",
                name.to_display_string()
            ),
            Self::InstanceDiamond { class, target } => write!(
                f,
                "failed to delta derive `{}` for `{}`: instance diamond between the target and underlying dictionaries",
                class.to_display_string(),
                target.to_display_string()
            ),
            Self::UnsupportedHandler(name) => write!(
                f,
                "unsupported deriving handler `{}`",
                name.to_display_string()
            ),
            Self::UnsupportedFamily(name) => {
                write!(
                    f,
                    "unsupported deriving telescope for `{}`",
                    name.to_display_string()
                )
            }
            Self::CannotDerive(name) => {
                write!(
                    f,
                    "failed to generate `Inhabited` instance for `{}`",
                    name.to_display_string()
                )
            }
            Self::CannotDeriveRepr(name) => write!(
                f,
                "failed to generate Repr instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveBEq(name) => write!(
                f,
                "failed to generate BEq instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveReflBEq(name) => write!(
                f,
                "failed to generate ReflBEq instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveLawfulBEq(name) => write!(
                f,
                "failed to generate LawfulBEq instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveDecidableEq(name) => write!(
                f,
                "failed to generate DecidableEq instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveHashable(name) => write!(
                f,
                "failed to generate Hashable instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveNonempty(name) => write!(
                f,
                "failed to generate Nonempty instance for {}",
                name.to_display_string()
            ),
            Self::CannotDeriveOrd(name) => write!(
                f,
                "failed to generate Ord instance for {}",
                name.to_display_string()
            ),
        }
    }
}

impl std::error::Error for DerivingError {}

/// A named inductive handler or a delta-deriving class term. Delta terms are
/// elaborated in the target's selected world, with their actual local context;
/// their class head need not be a syntactic identifier (for example, a forall).
#[derive(Debug, Clone)]
pub enum DerivingHandler {
    Named {
        name: Name,
        expose: bool,
    },
    Applied {
        syntax: Syntax,
        /// MutualDef.processDeriving opens the stored leading lambdas before
        /// entering the shared delta handler. Standalone commands do not.
        suffix: bool,
        expose: bool,
    },
}

impl DerivingHandler {
    pub fn named(name: Name) -> Self {
        Self::Named {
            name,
            expose: false,
        }
    }

    pub fn has_expose(&self) -> bool {
        match self {
            Self::Named { expose, .. } | Self::Applied { expose, .. } => *expose,
        }
    }
}

/// The family syntax with its suffix consumed by a caller that owns derivation.
/// The low-level single-declaration elaborators still refuse an unconsumed suffix.
#[derive(Debug)]
pub struct DerivingRequest {
    pub syntax: Syntax,
    pub type_name: Name,
    pub handlers: Vec<DerivingHandler>,
    pub is_record: bool,
}

/// An existing, resolved inductive type selected by a standalone command.
/// Record metadata, rather than the number of constructors, determines whether
/// its deriving handler should retain field names and registered defaults.
#[derive(Debug, Clone)]
pub struct DerivingTarget {
    pub name: Name,
    pub is_record: bool,
}

/// A standalone command's checked lookup results, without any publication
/// authority. Each proposed helper and dictionary still needs ordinary admission.
#[derive(Debug, Clone)]
pub struct ExistingDeriving {
    pub handlers: Vec<DerivingHandler>,
    pub targets: Vec<DerivingTarget>,
    pub scope: SourceScope,
}

/// An atomic mutual family's stripped members and its ordered suffix requests.
/// Each class is requested only for the members that actually named it.
pub struct MutualDeriving {
    pub syntax: Vec<Syntax>,
    pub groups: Vec<ExistingDeriving>,
}

pub fn prepare_mutual(
    members: &[Syntax],
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Option<MutualDeriving>, NatDefinitionElabError> {
    if !members.iter().all(super::is_inductive) {
        return Ok(None);
    }
    let mut context = Context::scoped(environment, kernel, scope)?;
    let mut requests = Vec::new();
    let mut targets = Vec::new();
    for member in members {
        context.tick()?;
        let request = prepare(member)?.ok_or_else(|| failure(SourceInferenceError::Scope))?;
        let name = scope
            .for_declaration(member)?
            .declaration_name(&request.type_name)
            .map_err(|error| failure(SourceInferenceError::NameScope(error)))?;
        targets.push(DerivingTarget {
            name,
            is_record: request.is_record,
        });
        requests.push(request);
    }
    let same_spelling = |left: &DerivingHandler, right: &DerivingHandler| match (left, right) {
        (DerivingHandler::Named { name: left, .. }, DerivingHandler::Named { name: right, .. }) => {
            left == right
        }
        (
            DerivingHandler::Applied { syntax: left, .. },
            DerivingHandler::Applied { syntax: right, .. },
        ) => left == right,
        _ => false,
    };
    let mut processed = std::collections::HashSet::new();
    let mut groups = Vec::new();
    // MutualInductive.applyDerivingHandlers visits first-seen resolved classes,
    // but selects their targets by the original class spelling. In particular,
    // Repr and _root_.Repr do not silently request both instances at the pin.
    for request in &requests {
        for handler in &request.handlers {
            context.tick()?;
            if let DerivingHandler::Named { name, .. } = handler {
                let resolved = context
                    .resolve_source_name(name)?
                    .unwrap_or_else(|| name.clone());
                if !processed.insert(resolved) {
                    continue;
                }
            }
            let mut selected = Vec::new();
            for (candidate, target) in requests.iter().zip(&targets) {
                context.tick()?;
                if candidate
                    .handlers
                    .iter()
                    .any(|candidate| same_spelling(candidate, handler))
                {
                    selected.push(target.clone());
                }
            }
            let mut selected_scope = scope.clone();
            let private = selected
                .iter()
                .any(|target| SourceScope::is_private_name(&target.name));
            selected_scope.public_declarations = !private;
            // The pin changes isPublic, not the surrounding module mode.
            // Legacy mutual suffixes still generate ordinary instance names
            // when one requested family was explicitly private; module files
            // already carry their private_module and retain private helpers.
            groups.push(ExistingDeriving {
                handlers: vec![handler.clone()],
                targets: selected,
                scope: selected_scope,
            });
        }
    }
    Ok(Some(MutualDeriving {
        syntax: requests.into_iter().map(|request| request.syntax).collect(),
        groups,
    }))
}

pub fn is_command(syntax: &Syntax) -> bool {
    syntax.kind() == Some(&parser_kind(&["Command", "deriving"]))
}

/// The pin's generated declaration visibility, never admission authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandlerPublication {
    Exposed,
    HiddenHashHelper,
    /// The selected structure constructor decides whether its default helper
    /// has an exported body. The module driver resolves this after admission
    /// of the base family, including an implicit private structure constructor.
    Inhabited,
    /// `SizeOf` hides `_sizeOf_<k>` bodies and private-constructor `sizeOf_spec`
    /// theorems when any constructor in the mutual family is private, while still
    /// exposing `_sizeOf_inst` (vendored `Lean/Meta/SizeOf.lean:495-531`).
    SizeOf,
    Proof,
}

/// SizeOf needs staged admission: its constructor proofs use the instance
/// registered by the first stage. Dispatch on the resolved class identity.
pub fn is_size_of_handler(
    handler: &Name,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<bool, NatDefinitionElabError> {
    Ok(
        Context::scoped(environment, kernel, scope)?.resolve_source_name(handler)?
            == Some(named("SizeOf")),
    )
}

/// Only named inductive handlers use SizeOf's staged producer. A delta term
/// acquires its actual class by elaboration, never by inspecting its spelling.
pub fn is_size_of_class_handler(
    handler: &DerivingHandler,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<bool, NatDefinitionElabError> {
    match handler {
        DerivingHandler::Named { name, .. } => is_size_of_handler(name, environment, kernel, scope),
        DerivingHandler::Applied { .. } => Ok(false),
    }
}

/// Resolve aliases exactly as the handler dispatcher does before selecting
/// which generated bodies need a checked private implementation. Hashable
/// deliberately hides its auxiliary function even in an exposed section.
pub fn handler_publication(
    handler: &Name,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<HandlerPublication, NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    let handler = context.resolve_source_name(handler)?;
    Ok(
        if handler.as_ref() == Some(&named("Nonempty"))
            || handler.as_ref() == Some(&named("ReflBEq"))
            || handler.as_ref() == Some(&named("LawfulBEq"))
        {
            HandlerPublication::Proof
        } else if handler.as_ref() == Some(&named("Hashable")) {
            HandlerPublication::HiddenHashHelper
        } else if handler.as_ref() == Some(&named("Inhabited")) {
            HandlerPublication::Inhabited
        } else if handler.as_ref() == Some(&named("SizeOf")) {
            HandlerPublication::SizeOf
        } else {
            HandlerPublication::Exposed
        },
    )
}

/// Delta publication follows the selected alias's exposure in the module
/// driver. Inductive helpers retain their handler-specific publication policy.
pub fn class_handler_publication(
    handler: &DerivingHandler,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<HandlerPublication, NatDefinitionElabError> {
    match handler {
        DerivingHandler::Named { name, .. } => {
            handler_publication(name, environment, kernel, scope)
        }
        DerivingHandler::Applied { .. } => Ok(HandlerPublication::Exposed),
    }
}

fn command_parts(syntax: &Syntax) -> Result<(&[Syntax], &[Syntax]), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "deriving"]),
        6,
        "standalone deriving command",
    )?;
    expect_atom(&parts[0], "deriving", "deriving keyword")?;
    expect_empty_null(&parts[1], "a computable deriving command")?;
    expect_atom(&parts[2], "instance", "deriving instance keyword")?;
    expect_atom(&parts[4], "for", "deriving target keyword")?;
    let handlers = expect_null_args(&parts[3], "deriving handlers")?;
    let targets = expect_null_args(&parts[5], "deriving targets")?;
    if handlers.is_empty()
        || handlers.len().is_multiple_of(2)
        || targets.is_empty()
        || targets.len().is_multiple_of(2)
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "nonempty separated deriving handlers and type names",
        });
    }
    Ok((handlers, targets))
}

/// Parse the optional `@[expose]` prefix in `Command.derivingClass`
/// (`optional ("@[" >> nonReservedSymbol "expose" >> "]")`).
fn parse_deriving_expose(attr: &Syntax) -> Result<bool, NatDefinitionElabError> {
    let args = expect_null_args(attr, "unsupported deriving attributes")?;
    if args.is_empty() {
        return Ok(false);
    }
    let slice = match args {
        [inner] => expect_null_args(inner, "unsupported deriving attributes")?,
        other => other,
    };
    if let [
        Syntax::Atom { val: open, .. },
        Syntax::Atom { val: kw, .. },
        Syntax::Atom { val: close, .. },
    ] = slice
        && open == "@["
        && kw == "expose"
        && close == "]"
    {
        return Ok(true);
    }
    Err(NatDefinitionElabError::UnexpectedSyntax {
        expected: "unsupported deriving attributes",
    })
}

fn handler_request(
    syntax: &Syntax,
    context: Option<&mut Context>,
    suffix: bool,
    delta: bool,
    expose: bool,
) -> Result<DerivingHandler, NatDefinitionElabError> {
    if delta || !matches!(syntax, Syntax::Ident { .. }) {
        return Ok(DerivingHandler::Applied {
            syntax: syntax.clone(),
            suffix,
            expose,
        });
    }
    let Syntax::Ident { val: written, .. } = syntax else {
        unreachable!("non-identifiers retain their term syntax")
    };
    let name = if let Some(context) = context {
        context.tick()?;
        let resolved = context
            .resolve_identifier_name(syntax)?
            .0
            .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(written.clone())))?;
        named("_root_").append_core(&resolved)
    } else {
        written.clone()
    };
    Ok(DerivingHandler::Named { name, expose })
}

fn resolve_deriving_target(
    context: &mut Context,
    syntax: &Syntax,
) -> Result<Name, NatDefinitionElabError> {
    context.tick()?;
    let Syntax::Ident { val, .. } = syntax else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a global deriving target name",
        });
    };
    context
        .resolve_identifier_name(syntax)?
        .0
        .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(val.clone())))
}

/// Resolve all types before selecting the command's public/private world, as
/// `Lean.Elab.Deriving.Basic.elabDeriving` does. A private member makes the
/// entire group private. Section variables are not global deriving targets.
pub fn prepare_existing(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<ExistingDeriving, NatDefinitionElabError> {
    let (classes, types) = command_parts(syntax)?;
    let mut context = Context::scoped(environment, kernel, scope)?;
    // Targets and named inductive handlers use global lookup. Delta class
    // terms are retained below and elaborate in a fresh scoped context later.
    context.txn.lctx = LocalContext::new();
    let structures = crate::records::imported::ImportedStructures::read(environment)
        .map_err(|error| failure(SourceInferenceError::Record(error)))?;
    let mut targets = Vec::new();
    let mut private = false;
    for (index, target) in types.iter().enumerate() {
        if index % 2 == 1 {
            expect_atom(target, ",", "deriving target separator")?;
            continue;
        }
        let name = resolve_deriving_target(&mut context, target)?;
        if !matches!(
            environment.find(&name),
            Some(ConstantInfo::Induct(_) | ConstantInfo::Defn(_))
        ) {
            return Err(unsupported(&name));
        }
        let mut prefix = name.clone();
        while !prefix.is_anonymous() {
            private |= prefix == named("_private");
            prefix = prefix.parent();
        }
        targets.push(DerivingTarget {
            is_record: structures.get(&name).is_some(),
            name,
        });
    }
    // The pin selects one deriving protocol for the whole target group.
    if let Some(first) = targets.first() {
        let delta = matches!(environment.find(&first.name), Some(ConstantInfo::Defn(_)));
        if targets.iter().any(|target| {
            matches!(environment.find(&target.name), Some(ConstantInfo::Defn(_))) != delta
        }) {
            return Err(unsupported(&first.name));
        }
        // Definition targets choose visibility individually at the pin. This
        // command-level publication path supports a uniform visibility group;
        // do not silently make a public alias's dictionary private.
        if delta
            && private
            && targets
                .iter()
                .any(|target| !SourceScope::is_private_name(&target.name))
        {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "delta deriving targets with the same visibility",
            });
        }
    }
    let delta = targets.first().is_some_and(|target| {
        matches!(environment.find(&target.name), Some(ConstantInfo::Defn(_)))
    });
    let mut handlers = Vec::new();
    for (index, class) in classes.iter().enumerate() {
        if index % 2 == 1 {
            expect_atom(class, ",", "deriving separator")?;
            continue;
        }
        let class = expect_node(
            class,
            &parser_kind(&["Command", "derivingClass"]),
            2,
            "deriving handler",
        )?;
        let expose = parse_deriving_expose(&class[0])?;
        handlers.push(handler_request(
            &class[1],
            Some(&mut context),
            false,
            delta,
            expose,
        )?);
    }
    let mut scope = scope.clone();
    scope.public_declarations = !private;
    scope.expose_definitions = !private;
    if private && scope.private_module.is_none() {
        scope.private_module = scope.source_module.clone();
        if scope.private_module.is_none() {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a module identity for private derived instances",
            });
        }
    }
    Ok(ExistingDeriving {
        handlers,
        targets,
        scope,
    })
}

pub fn prepare(syntax: &Syntax) -> Result<Option<DerivingRequest>, NatDefinitionElabError> {
    let is_record = super::is_record(syntax);
    let is_definition = matches!(syntax,
        Syntax::Node { args, .. }
            if args.get(1).and_then(Syntax::kind)
                == Some(&parser_kind(&["Command", "definition"])));
    if !is_record && !super::is_inductive(syntax) && !is_definition {
        return Ok(None);
    }
    let root = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "derived declaration",
    )?;
    let (is_class_inductive, parts) = if is_record {
        (
            false,
            expect_node(
                &root[1],
                &parser_kind(&["Command", "structure"]),
                6,
                "derived family",
            )?,
        )
    } else if is_definition {
        (
            false,
            expect_node(
                &root[1],
                &parser_kind(&["Command", "definition"]),
                5,
                "derived definition",
            )?,
        )
    } else {
        super::inductive::command_parts(&root[1])?
    };
    let id = expect_node(
        &parts[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "family name",
    )?;
    let Syntax::Ident { val: type_name, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    let suffix_index = if is_record || is_class_inductive {
        5
    } else if is_definition {
        4
    } else {
        // Lean v4.36.0 `Command.inductive` has slot 6 = `optDeriving` and
        // slot 7 = `optional monotonicityBy`.
        6
    };
    let suffix = if is_definition {
        &parts[suffix_index..]
    } else {
        expect_node(
            &parts[suffix_index],
            &parser_kind(&["Command", "optDeriving"]),
            1,
            "deriving suffix",
        )?
    };
    let mut handlers = Vec::new();
    // Lean v4.36.0 parses this suffix on class inductives but ignores it:
    // Inductive.inductiveSyntaxToView reads slot 6, absent from that grammar.
    // Preserve the measured behavior instead of introducing extra instances.
    let deriving = if is_class_inductive {
        &[][..]
    } else {
        expect_null_args(&suffix[0], "deriving clause")?
    };
    match deriving {
        [] => {}
        [keyword, classes] => {
            expect_atom(keyword, "deriving", "deriving keyword")?;
            let classes = expect_null_args(classes, "deriving handlers")?;
            if classes.is_empty() || classes.len() % 2 == 0 {
                return Err(failure(SourceInferenceError::Scope));
            }
            for (index, class) in classes.iter().enumerate() {
                if index % 2 == 1 {
                    expect_atom(class, ",", "deriving separator")?;
                    continue;
                }
                let (class, expose) = if is_definition && matches!(class, Syntax::Ident { .. }) {
                    (class, false)
                } else {
                    let class = expect_node(
                        class,
                        &parser_kind(&["Command", "derivingClass"]),
                        2,
                        "deriving handler",
                    )?;
                    let expose = parse_deriving_expose(&class[0])?;
                    (&class[1], expose)
                };
                handlers.push(handler_request(
                    class,
                    None,
                    is_definition,
                    is_definition,
                    expose,
                )?);
            }
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    }
    let mut stripped = syntax.clone();
    let Syntax::Node { args: root, .. } = &mut stripped else {
        unreachable!("validated declaration node")
    };
    let Syntax::Node { args: parts, .. } = &mut root[1] else {
        unreachable!("validated family node")
    };
    let empty = Syntax::node(Name::from_components(["null"]), Vec::new());
    parts[suffix_index] = if is_definition {
        empty
    } else {
        Syntax::node(parser_kind(&["Command", "optDeriving"]), vec![empty])
    };
    Ok(Some(DerivingRequest {
        syntax: stripped,
        type_name: type_name.clone(),
        handlers,
        is_record,
    }))
}

#[derive(Debug)]
pub struct DerivedInstance {
    /// The generated helper precedes its dictionary. Both still require checking.
    pub declarations: Vec<Declaration>,
    pub instance: Name,
}

fn named(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn unsupported(name: &Name) -> NatDefinitionElabError {
    failure(SourceInferenceError::Deriving(
        DerivingError::UnsupportedFamily(name.clone()),
    ))
}

fn private_name(context: &mut Context, name: &Name) -> Result<bool, NatDefinitionElabError> {
    let mut prefix = name.clone();
    while !prefix.is_anonymous() {
        context.tick()?;
        if prefix == named("_private") {
            return Ok(true);
        }
        prefix = prefix.parent();
    }
    Ok(false)
}

/// `withoutExposeFromCtors` inspects every member of a mutual family. A
/// requested expose attribute on a public type with any private constructor is
/// an error even when its generated helper or proof body remains hidden.
fn check_exposure(
    context: &mut Context,
    family: &InductiveVal,
) -> Result<(), NatDefinitionElabError> {
    if !context.source_scope.expose_definitions || private_name(context, &family.base.name)? {
        return Ok(());
    }
    for name in &family.all {
        context.tick()?;
        let Some(ConstantInfo::Induct(member)) = context.txn.env.find(name).cloned() else {
            return Err(unsupported(&family.base.name));
        };
        for constructor in &member.ctors {
            if private_name(context, constructor)? {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "deriving without expose for a public type with private constructors",
                });
            }
        }
    }
    Ok(())
}

fn normal_failure(error: &NatDefinitionElabError) -> bool {
    matches!(
        error,
        NatDefinitionElabError::Inference(SourceInferenceError::InstanceSynthesisRequired(_))
    ) || instances::nonmatch(error)
}

fn apply(
    context: &mut Context,
    mut f: Typed,
    arguments: &[Expr],
) -> Result<Typed, NatDefinitionElabError> {
    for argument in arguments {
        context.tick()?;
        let type_ = context.whnf(&f.type_)?;
        let ExprNode::ForallE { body, .. } = type_.node() else {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        };
        f.type_ = context.substitute(body, argument)?;
        f.value = Expr::app(f.value, argument.clone());
    }
    Ok(f)
}

fn inhabited_type(
    context: &mut Context,
    type_: &Expr,
) -> Result<(Expr, Level), NatDefinitionElabError> {
    let sort = context
        .known_type(type_)?
        .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
    let sort = context.whnf(&sort)?;
    let ExprNode::Sort { level } = sort.node() else {
        return Err(failure(SourceInferenceError::ExpectedType));
    };
    // AppBuilder's universe inference simplifies the level assigned to the
    // class parameter; keep the resulting instance statement canonical too.
    let level = level.normalize();
    Ok((
        Expr::app(
            Expr::const_(named("Inhabited"), vec![level.clone()]),
            type_.clone(),
        ),
        level,
    ))
}

fn default_value(context: &mut Context, type_: &Expr) -> Result<Expr, NatDefinitionElabError> {
    let (goal, level) = inhabited_type(context, type_)?;
    let dictionary = context.instance_hole(goal)?;
    context.resolve_instances(true)?;
    let dictionary = context.instantiate(&dictionary)?;
    Ok(Expr::app(
        Expr::app(
            Expr::const_(named("Inhabited.default"), vec![level]),
            type_.clone(),
        ),
        dictionary,
    ))
}

fn close(
    context: &mut Context,
    mut term: Typed,
    parameters: &[LocalDecl],
) -> Result<Typed, NatDefinitionElabError> {
    for local in parameters.iter().rev() {
        context.tick()?;
        let domain = context.instantiate(&local.type_)?;
        term.type_ = Expr::forall_e(
            local.user_name.clone(),
            domain.clone(),
            term.type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            local.binder_info,
        );
        term.value = Expr::lam(
            local.user_name.clone(),
            domain,
            term.value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            local.binder_info,
        );
    }
    let term = context.finish(term)?;
    if term.type_.has_fvar()
        || term.value.has_fvar()
        || term.type_.has_loose_bvars()
        || term.value.has_loose_bvars()
    {
        return Err(failure(SourceInferenceError::Scope));
    }
    Ok(term)
}

fn candidate(
    context: &mut Context,
    family: &InductiveVal,
    constructor: &Name,
    parameters: &[LocalDecl],
    target: &Expr,
    is_record: bool,
    add_hypotheses: bool,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let mut trial = context.clone();
    let result = candidate_in_context(
        &mut trial,
        family,
        constructor,
        parameters,
        target,
        is_record,
        add_hypotheses,
    );
    // Backtracking restores goals and local hypotheses, never spent work.
    context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
    result
}

fn candidate_in_context(
    context: &mut Context,
    family: &InductiveVal,
    constructor: &Name,
    parameters: &[LocalDecl],
    target: &Expr,
    is_record: bool,
    add_hypotheses: bool,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    // The pin elaborates a private constructor's Inhabited implementation with
    // exporting disabled, while keeping the generated instance name public.
    // The lexical module/import-all capability is still required; a constructor
    // retained in the public kernel family grants no foreign source access.
    if SourceScope::is_private_name(constructor) {
        context.private_auxiliary_declarations = true;
    }
    context.require_private_member_access(constructor)?;
    let levels: Vec<_> = family
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let (instance_type, result_level) = inhabited_type(context, target)?;
    // The pin chooses the base name before discovering parameter hypotheses.
    let instance = context.generated_instance_name(parameters, &instance_type)?;
    let helper = Name::str(instance.clone(), "default");
    let mut hypotheses = Vec::new();
    if add_hypotheses {
        for (index, parameter) in parameters.iter().enumerate() {
            let domain = context.whnf(&parameter.type_)?;
            let ExprNode::Sort { level } = domain.node() else {
                continue;
            };
            let type_ = Expr::app(
                Expr::const_(named("Inhabited"), vec![level.clone()]),
                Expr::fvar(parameter.id.clone()),
            );
            let id = FVarId(context.fresh_name()?);
            context.txn.lctx.add_param(
                id.clone(),
                named(&format!("inst{index}")),
                type_,
                BinderInfo::InstImplicit,
            );
            hypotheses.push((
                index,
                context
                    .txn
                    .lctx
                    .find(&id)
                    .expect("inserted hypothesis")
                    .clone(),
            ));
        }
    }
    let Some(ConstantInfo::Ctor(ctor)) = context.txn.env.find(constructor).cloned() else {
        return Err(unsupported(&family.base.name));
    };
    if ctor.num_fields as usize > crate::records::RecordBudget::default().max_binders {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    let parameter_values: Vec<_> = parameters
        .iter()
        .map(|p| Expr::fvar(p.id.clone()))
        .collect();
    let ctor_type =
        context.instantiate_params(&ctor.base.type_, &ctor.base.level_params, &levels)?;
    let mut value = apply(
        context,
        Typed {
            value: Expr::const_(constructor.clone(), levels.clone()),
            type_: ctor_type,
        },
        &parameter_values,
    )?;
    let mut fields = Vec::new();
    for _ in 0..ctor.num_fields {
        let type_ = context.whnf(&value.type_)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = type_.node()
        else {
            return Err(unsupported(&family.base.name));
        };
        let hole = context.hole(binder_type.clone())?;
        fields.push((hole.clone(), binder_type.clone()));
        value.value = Expr::app(value.value, hole.clone());
        value.type_ = context.substitute(body, &hole)?;
    }
    context.equations.push(SourceEquation::selection(
        value.type_.clone(),
        target.clone(),
    ));
    context.flush(true)?;
    let defaults = if is_record {
        Some(
            crate::records::defaults::RecordDefaults::read(&context.txn.env)
                .map_err(|error| failure(SourceInferenceError::Record(error)))?,
        )
    } else {
        None
    };
    let structures = if is_record {
        Some(
            crate::records::imported::ImportedStructures::read(&context.txn.env)
                .map_err(|error| failure(SourceInferenceError::Record(error)))?,
        )
    } else {
        None
    };
    let structure = structures
        .as_ref()
        .and_then(|structures| structures.get(&family.base.name));
    let field_arguments: Vec<_> = structure
        .into_iter()
        .flat_map(|structure| structure.fields.iter())
        .zip(&fields)
        .map(|(field, (hole, _))| (field.name.clone(), hole.clone()))
        .collect();
    let mut values = Vec::new();
    // StructInst.synthDefaultFields selects every default before it assigns any
    // pending field. In particular an earlier default must not manufacture an
    // Inhabited instance for a still-unknown dependent field type.
    for (index, (_, type_)) in fields.iter().enumerate() {
        let default = if let Some(helper) = defaults
            .as_ref()
            .and_then(|d| d.helper(&family.base.name, index as u32))
        {
            let Some(ConstantInfo::Defn(definition)) = context.txn.env.find(helper).cloned() else {
                return Err(unsupported(&family.base.name));
            };
            let helper_type = context.instantiate_params(
                &definition.base.type_,
                &definition.base.level_params,
                &levels,
            )?;
            let mut arguments = parameter_values.clone();
            arguments.extend(fields[..index].iter().map(|(hole, _)| hole.clone()));
            apply(
                context,
                Typed {
                    value: Expr::const_(helper.clone(), levels.clone()),
                    type_: helper_type,
                },
                &arguments,
            )?
            .value
        } else if let Some(field) = structure.and_then(|structure| structure.fields.get(index)) {
            // Source records publish the pin's named flat helpers rather than
            // physical-prefix journal entries. Their actual projection can be
            // private, and their lambda prefix contains only the field values
            // selected by the checked default body. Instantiate that body using
            // every pending field hole before assigning any of those holes.
            let direct = Name::str(field.projection.clone(), "_default");
            let inherited = Name::str(field.projection.clone(), "_inherited_default");
            let helper = if context.txn.env.contains(&direct) {
                Some(direct)
            } else if context.txn.env.contains(&inherited) {
                Some(inherited)
            } else {
                None
            };
            if let Some(helper) = helper {
                let selected = context
                    .instantiate_record_default(&helper, &value, &field_arguments)?
                    .ok_or_else(|| unsupported(&family.base.name))?;
                context
                    .equations
                    .push(SourceEquation::selection(selected.type_, type_.clone()));
                selected.value
            } else {
                default_value(context, type_)?
            }
        } else {
            default_value(context, type_)?
        };
        values.push(default);
    }
    for ((hole, _), default) in fields.iter().zip(values) {
        context
            .equations
            .push(SourceEquation::inference(hole.clone(), default));
    }
    let value = context.finish(value)?;
    let mut used = Vec::new();
    for (index, local) in hypotheses {
        context.tick()?;
        let abstracted = value
            .value
            .abstract_fvar(&local.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        if abstracted != value.value {
            used.push((index, local));
        }
    }
    let mut helper_parameters = parameters.to_vec();
    helper_parameters.extend(used.iter().map(|(_, local)| local.clone()));
    let helper_term = close(context, value, &helper_parameters)?;
    let helper_call = helper_parameters
        .iter()
        .fold(Expr::const_(helper.clone(), levels), |f, p| {
            Expr::app(f, Expr::fvar(p.id.clone()))
        });
    let instance_value = Expr::app(
        Expr::app(
            Expr::const_(named("Inhabited.mk"), vec![result_level]),
            target.clone(),
        ),
        helper_call,
    );
    let mut instance_parameters = Vec::new();
    for (index, parameter) in parameters.iter().enumerate() {
        instance_parameters.push(parameter.clone());
        if let Some((_, hypothesis)) = used.iter().find(|(at, _)| *at == index) {
            instance_parameters.push(hypothesis.clone());
        }
    }
    let instance_term = close(
        context,
        Typed {
            value: instance_value,
            type_: instance_type,
        },
        &instance_parameters,
    )?;
    let definition = |name: Name, term: Typed| {
        Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: family.base.level_params.clone(),
                type_: term.type_,
            },
            value: term.value,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![name],
        })
    };
    Ok(DerivedInstance {
        declarations: vec![
            definition(helper, helper_term),
            definition(instance.clone(), instance_term),
        ],
        instance,
    })
}

pub fn elaborate_handler(
    handler: &Name,
    type_name: &Name,
    is_record: bool,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_handler_with_names(
        handler,
        type_name,
        is_record,
        environment,
        None,
        kernel,
        scope,
    )
}

pub fn elaborate_class_handler(
    handler: &DerivingHandler,
    type_name: &Name,
    is_record: bool,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    elaborate_class_handler_with_names(
        handler,
        type_name,
        is_record,
        environment,
        None,
        kernel,
        scope,
    )
}

/// Applied class terms use delta deriving; builtin inductive handlers continue
/// to accept their class names through the existing public API.
pub fn elaborate_class_handler_with_names(
    handler: &DerivingHandler,
    type_name: &Name,
    is_record: bool,
    environment: &Environment,
    names: Option<&Environment>,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let exposed_scope;
    let effective_scope = if handler.has_expose() && !scope.expose_definitions {
        let mut copy = scope.clone();
        copy.expose_definitions = true;
        exposed_scope = copy;
        &exposed_scope
    } else {
        scope
    };
    match handler {
        DerivingHandler::Named { name, .. } => elaborate_handler_with_names(
            name,
            type_name,
            is_record,
            environment,
            names,
            kernel,
            effective_scope,
        ),
        DerivingHandler::Applied { syntax, suffix, .. } => {
            let Some(ConstantInfo::Defn(definition)) = environment.find(type_name) else {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a named deriving handler for an inductive target",
                });
            };
            let mut context = Context::scoped(environment, kernel, effective_scope)?;
            context.generated_name_environment = names.cloned();
            delta::elaborate_application(&mut context, definition, syntax, *suffix)
        }
    }
}

/// Elaborate against one semantic world while reserving generated names from
/// its complete predecessor. The extra environment has no role in resolution,
/// instance synthesis, reduction, or checking of the proposed declarations.
pub fn elaborate_handler_with_names(
    handler: &Name,
    type_name: &Name,
    is_record: bool,
    environment: &Environment,
    names: Option<&Environment>,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<DerivedInstance, NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    context.generated_name_environment = names.cloned();
    let handler_name = context.resolve_source_name(handler)?;
    if let Some(ConstantInfo::Defn(definition)) = environment.find(type_name) {
        let handler = handler_name
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(handler.clone())))?;
        return delta::elaborate(&mut context, definition, handler);
    }
    let is_repr = handler_name.as_ref() == Some(&named("Repr"));
    let is_beq = handler_name.as_ref() == Some(&named("BEq"));
    let is_refl_beq = handler_name.as_ref() == Some(&named("ReflBEq"));
    let is_lawful_beq = handler_name.as_ref() == Some(&named("LawfulBEq"));
    let is_decidable_eq = handler_name.as_ref() == Some(&named("DecidableEq"));
    let is_hashable = handler_name.as_ref() == Some(&named("Hashable"));
    let is_nonempty = handler_name.as_ref() == Some(&named("Nonempty"));
    let is_ord = handler_name.as_ref() == Some(&named("Ord"));
    if !is_repr
        && !is_beq
        && !is_refl_beq
        && !is_lawful_beq
        && !is_decidable_eq
        && !is_hashable
        && !is_nonempty
        && !is_ord
        && handler_name.as_ref() != Some(&named("Inhabited"))
    {
        return Err(failure(SourceInferenceError::Deriving(
            DerivingError::UnsupportedHandler(handler.clone()),
        )));
    }
    // The generated telescope contains the family's own parameters, including
    // captured section parameters. Ambient section locals must not escape it.
    context.txn.lctx = LocalContext::new();
    let Some(ConstantInfo::Induct(family)) = environment.find(type_name) else {
        return Err(unsupported(type_name));
    };
    if family.is_unsafe || (family.num_indices != 0 && !is_repr && !is_hashable && !is_nonempty) {
        return Err(unsupported(type_name));
    }
    let budget = crate::records::RecordBudget::default();
    if family.num_params as usize > budget.max_binders
        || family.num_indices as usize
            > budget
                .max_binders
                .saturating_sub(family.num_params as usize)
        || family.ctors.len() > budget.max_binders
    {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    context.level_params = family.base.level_params.clone();
    let levels: Vec<_> = family
        .base
        .level_params
        .iter()
        .cloned()
        .map(Level::param)
        .collect();
    let mut cursor = family.base.type_.clone();
    let mut target = Expr::const_(type_name.clone(), levels);
    let mut parameters = Vec::new();
    for _ in 0..family.num_params {
        let type_ = context.whnf(&cursor)?;
        let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } = type_.node()
        else {
            return Err(unsupported(type_name));
        };
        let id = FVarId(context.fresh_name()?);
        context.txn.lctx.add_param(
            id.clone(),
            binder_name.clone(),
            binder_type.clone(),
            BinderInfo::Implicit,
        );
        let argument = Expr::fvar(id.clone());
        cursor = context.substitute(body, &argument)?;
        target = Expr::app(target, argument);
        parameters.push(
            context
                .txn
                .lctx
                .find(&id)
                .expect("inserted parameter")
                .clone(),
        );
    }
    if is_beq {
        return match beq::elaborate(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveBEq(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_refl_beq {
        return match lawful_beq::elaborate_refl_beq(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveReflBEq(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_lawful_beq {
        return match lawful_beq::elaborate_lawful_beq(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveLawfulBEq(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_decidable_eq {
        return match decidable_eq::elaborate(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveDecidableEq(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_hashable {
        return match hashable::elaborate(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveHashable(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_ord {
        return match ord::elaborate(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveOrd(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_nonempty {
        return match nonempty::elaborate(&mut context, family, &parameters, &target) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveNonempty(type_name.clone()),
            ))),
            result => result,
        };
    }
    if is_repr {
        return match repr::elaborate(&mut context, family, &parameters, &target, is_record) {
            Err(error) if normal_failure(&error) => Err(failure(SourceInferenceError::Deriving(
                DerivingError::CannotDeriveRepr(type_name.clone()),
            ))),
            result => result,
        };
    }
    for add_hypotheses in [false, true] {
        for constructor in &family.ctors {
            context.tick()?;
            match candidate(
                &mut context,
                family,
                constructor,
                &parameters,
                &target,
                is_record,
                add_hypotheses,
            ) {
                Ok(derived) => return Ok(derived),
                Err(error) if normal_failure(&error) => {}
                Err(error) => return Err(error),
            }
        }
    }
    Err(failure(SourceInferenceError::Deriving(
        DerivingError::CannotDerive(type_name.clone()),
    )))
}
