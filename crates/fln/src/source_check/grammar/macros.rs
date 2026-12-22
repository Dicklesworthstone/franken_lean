//! Checked logical producers for exported scalar quotation macros.
//!
//! The source journal retains the complete program, not merely a same-typed
//! declaration name. Both admission and artifact capture reconstruct this
//! ordinary `Lean.Macro` definition. Its companion IR is another compilation
//! of the same bounded program, using the pin's Syntax and MacroM layouts.

use crate::{EngineExecutionError, Environment};
use fln_core::expr::{BinderInfo, Expr, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{
    ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
};
use fln_hash::canon::Canonical;
use fln_kernel::Declaration;
use fln_parse::extensions::{Descr, NotationRule, SyntaxDecl};
use fln_syntax::source::SourceText;
use fln_syntax::tree::{Preresolved, Syntax};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

mod contracts;
mod model;
pub(crate) use model::validate as validate_model;
pub(crate) use model::validate_coercions as validate_coercion_model;
pub(crate) use model::validate_native_parser_names;
pub(crate) use model::validate_raw_coercions as validate_raw_coercion_model;
mod selection;
pub(super) use selection::validate as validate_selection;
mod coercions;
pub(super) use coercions::validate as validate_coercions;
pub(super) use coercions::validate_kinds;
mod raw_coercions;
pub(super) use raw_coercions::validate as validate_raw;
mod sequences;
pub(crate) use sequences::quotation as whole_sequence;

pub(super) fn validate_contracts(
    base: &Environment,
    current: &Environment,
    max_work: usize,
) -> Result<usize, EngineExecutionError> {
    contracts::validate(base, current, max_work)
}

/// Exact source ownership and the normalized quotation program. This is data,
/// never an admission token. Callers must bind it to independently checked
/// implementations and public interfaces before publishing executable code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SourceMacroDefinition {
    pub module: Name,
    /// The module that registered the target syntax, which may precede this producer.
    pub key_module: Name,
    pub declaration: Name,
    pub key: Name,
    pub scope: Option<Name>,
    /// The source compiler proved selected TSyntax conversions before erasing
    /// them. Their separate pinned execution model remains a publish gate.
    pub uses_scalar_coercions: bool,
    /// A standalone macro_rules result selected the pinned raw conversion.
    pub uses_raw_coercions: bool,
    pub rule: Arc<NotationRule>,
}

/// The source declaration itself must register the node used for dispatch.
/// An abbreviation or a nested kind collected by ParserInfo has no such owner.
pub(crate) fn registration_key(declaration: &SyntaxDecl) -> bool {
    declaration
        .category
        .as_ref()
        .is_some_and(|category| !category.is_anonymous())
        && match (&declaration.descr, declaration.leading) {
            (Descr::Node { kind, .. }, true) | (Descr::TrailingNode { kind, .. }, false) => {
                kind == &declaration.decl
            }
            _ => false,
        }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Limits {
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        let parser = super::declarations::Limits::default();
        Self {
            max_nodes: parser.max_nodes,
            max_depth: parser.max_depth.min(64),
            max_bytes: parser.max_bytes,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Usage {
    pub work: usize,
    pub bytes: usize,
}

fn unsupported(feature: &'static str) -> EngineExecutionError {
    EngineExecutionError::NotImplemented { feature }
}

fn limit(resource: &'static str, limit: usize) -> EngineExecutionError {
    EngineExecutionError::SourceScopeLimit { resource, limit }
}

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

/// One check from the pin's quotation matcher, addressed through `getArg`.
/// Ordinary nodes test only their kind; null sequences also test their arity,
/// and literals and identifiers use the pin's dedicated matching operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ScalarGuard {
    Kind {
        path: Vec<usize>,
        kind: Name,
    },
    CaptureKind {
        path: Vec<usize>,
        kind: Name,
    },
    Null {
        path: Vec<usize>,
        arity: usize,
    },
    Ident {
        path: Vec<usize>,
        value: Name,
    },
    Literal {
        path: Vec<usize>,
        kind: Name,
        value: String,
    },
}

impl ScalarGuard {
    pub(crate) fn path(&self) -> &[usize] {
        match self {
            Self::Kind { path, .. }
            | Self::CaptureKind { path, .. }
            | Self::Null { path, .. }
            | Self::Ident { path, .. }
            | Self::Literal { path, .. } => path,
        }
    }
}

#[derive(Default)]
struct PatternProgram {
    guards: Vec<ScalarGuard>,
    sequences: BTreeMap<Name, sequences::SequenceType>,
    tokens: BTreeSet<Name>,
}

/// Retain exactly one registration from a newest-first source clause chain.
/// Each later registration has a different checked owner and must not become
/// an implicit fallback inside this owner's logical implementation.
pub(super) fn scalar_registration<'a>(
    key: &Name,
    mut cases: impl Iterator<Item = &'a NotationRule>,
) -> Result<Arc<NotationRule>, EngineExecutionError> {
    let head = cases
        .next()
        .ok_or_else(|| unsupported("an empty exported macro registration"))?;
    if !head.starts_registration {
        return Err(unsupported(
            "an exported macro_rules program without a registration boundary",
        ));
    }
    let limits = Limits::default();
    let mut usage = Usage { work: 0, bytes: 0 };
    let mut normalize = |rule: &NotationRule| {
        let pattern = pattern_program(key, rule, &mut usage, limits)?;
        Ok::<_, EngineExecutionError>(NotationRule {
            variables: rule.variables.clone(),
            rhs: rule.rhs.clone(),
            throws_unsupported: rule.throws_unsupported,
            prechecked: rule.prechecked,
            // An unconditional token still carries the raw Syntax type
            // needed to validate %$ after registration and journal replay.
            // Even a guard-free prechecked clause needs its pattern to
            // distinguish it from notation after export and replay.
            pattern: if !rule.prechecked
                && pattern.guards.is_empty()
                && pattern.sequences.is_empty()
                && pattern.tokens.is_empty()
            {
                None
            } else {
                rule.pattern.clone()
            },
            source: rule.source.clone(),
            starts_registration: rule.starts_registration,
            fallbacks: Vec::new(),
        })
    };
    let mut normalized = normalize(head)?;
    for case in cases.take_while(|case| !case.starts_registration) {
        if normalized.fallbacks.len().saturating_add(2) >= limits.max_depth {
            return Err(limit("source macro registration clauses", limits.max_depth));
        }
        normalized.fallbacks.push(normalize(case)?);
    }
    Ok(Arc::new(normalized))
}

fn pattern_program(
    key: &Name,
    rule: &NotationRule,
    usage: &mut Usage,
    limits: Limits,
) -> Result<PatternProgram, EngineExecutionError> {
    usage.work = usage
        .work
        .checked_add(1)
        .filter(|work| *work <= limits.max_nodes)
        .ok_or_else(|| limit("source macro pattern work", limits.max_nodes))?;
    let mut guards = Vec::new();
    let mut sequences = BTreeMap::new();
    let mut tokens = BTreeSet::new();
    if let Some(pattern) = &rule.pattern {
        // Annotation contents and capture spelling metadata do not affect
        // matching, but equality, cloning and journals still visit them. Bound
        // that complete input before comparing any capture alternatives.
        measure_pattern_metadata(pattern, usage, limits)?;
        let Syntax::Node { kind, args, .. } = pattern else {
            return Err(unsupported(
                "an exported macro_rules pattern without a node kind",
            ));
        };
        if kind != key || *kind == name("null") {
            return Err(unsupported(
                "an exported macro_rules pattern without an owned node kind",
            ));
        }
        if args.len() >= limits.max_depth.min(64) {
            return Err(limit(
                "source macro pattern arguments",
                limits.max_depth.min(64),
            ));
        }
        measure_name(kind, usage, limits)?;
        let mut variables = Vec::new();
        let mut pending: Vec<_> = args
            .iter()
            .enumerate()
            .rev()
            .map(|(index, operand)| (operand, vec![index]))
            .collect();
        while let Some((operand, path)) = pending.pop() {
            usage.work = usage
                .work
                .checked_add(path.len().saturating_add(1))
                .filter(|work| *work <= limits.max_nodes)
                .ok_or_else(|| limit("source macro pattern work", limits.max_nodes))?;
            if path.len() >= limits.max_depth.min(64) {
                return Err(limit("source macro pattern path", limits.max_depth.min(64)));
            }
            if let Some((_, variable)) =
                fln_parse::extensions::token_antiquotation(operand).map_err(unsupported)?
            {
                let variable = fln_syntax::hygiene::add_macro_scope(
                    &name("Lean.Elab.Command.elabMacro"),
                    variable,
                    1,
                )
                .map_err(|_| unsupported("an exported token capture with invalid hygiene"))?;
                tokens.insert(variable.clone());
                variables.push((path, variable));
                continue;
            }
            if let Some(sequence) = sequences::whole(operand)? {
                if let Some(variable) = sequence.variable {
                    let variable = fln_syntax::hygiene::add_macro_scope(
                        &name("Lean.Elab.Command.elabMacro"),
                        variable,
                        1,
                    )
                    .map_err(|_| {
                        unsupported("an exported sequence capture with invalid hygiene")
                    })?;
                    variables.push((path, variable.clone()));
                    sequences.insert(variable, sequence.type_);
                }
                continue;
            }
            if let Syntax::Atom { val, .. } = operand {
                usage.bytes = usage
                    .bytes
                    .checked_add(val.len())
                    .filter(|bytes| *bytes <= limits.max_bytes)
                    .ok_or_else(|| limit("source macro pattern bytes", limits.max_bytes))?;
                continue;
            }
            if let Syntax::Ident { val, .. } = operand {
                guards.push(ScalarGuard::Ident {
                    path,
                    value: val.clone(),
                });
                continue;
            }
            let alternatives: &[Syntax] = match operand {
                Syntax::Node { kind, args, .. }
                    if *kind == name("choice")
                        && args.iter().all(|alternative| {
                            alternative
                                .kind()
                                .is_some_and(|kind| kind.leaf_view() == LeafView::Str("antiquot"))
                        }) =>
                {
                    args
                }
                Syntax::Node { kind, args, .. }
                    if kind.leaf_view() != LeafView::Str("antiquot") =>
                {
                    if kind.to_display_string().contains("antiquot") {
                        return Err(unsupported(
                            "an exported macro_rules pattern with repetition or escaped antiquotation",
                        ));
                    }
                    if *kind == name("patternIgnore") {
                        continue;
                    }
                    if *kind == name("ident") {
                        return Err(unsupported(
                            "an exported macro_rules pattern with a noncanonical identifier node",
                        ));
                    }
                    if args.len() >= limits.max_depth.min(64) {
                        return Err(limit(
                            "source macro pattern arguments",
                            limits.max_depth.min(64),
                        ));
                    }
                    if ["num", "str", "char", "name", "scientific"]
                        .into_iter()
                        .any(|literal| *kind == name(literal))
                    {
                        let [Syntax::Atom { val, .. }] = args.as_slice() else {
                            return Err(unsupported(
                                "an exported macro_rules pattern with a malformed literal",
                            ));
                        };
                        guards.push(ScalarGuard::Literal {
                            path,
                            kind: kind.clone(),
                            value: val.clone(),
                        });
                        continue;
                    }
                    guards.push(if *kind == name("null") {
                        ScalarGuard::Null {
                            path: path.clone(),
                            arity: args.len(),
                        }
                    } else {
                        ScalarGuard::Kind {
                            path: path.clone(),
                            kind: kind.clone(),
                        }
                    });
                    for (index, child) in args.iter().enumerate().rev() {
                        let mut child_path = path.clone();
                        child_path.push(index);
                        pending.push((child, child_path));
                    }
                    continue;
                }
                _ => std::slice::from_ref(operand),
            };
            let canonical = alternatives.first().ok_or_else(|| {
                unsupported("an exported macro_rules pattern with an empty capture choice")
            })?;
            if alternatives.len() > limits.max_depth.min(64)
                || !alternatives.iter().all(|alternative| {
                    matches!(alternative, Syntax::Node { kind, .. }
                        if kind.leaf_view() == LeafView::Str("antiquot"))
                })
            {
                return Err(unsupported(
                    "an exported macro_rules pattern with malformed capture alternatives",
                ));
            }
            let Syntax::Node { args, .. } = canonical else {
                unreachable!("all capture alternatives were checked as nodes");
            };
            let [Syntax::Atom { val, .. }, escapes, binding, annotation] = args.as_slice() else {
                return Err(unsupported(
                    "an exported macro_rules pattern with a malformed capture",
                ));
            };
            let empty = |syntax: &Syntax| {
                matches!(syntax, Syntax::Node { kind, args, .. }
                    if *kind == name("null") && args.is_empty())
            };
            if val != "$" || !empty(escapes) {
                return Err(unsupported(
                    "an exported macro_rules pattern with escaped captures",
                ));
            }
            for alternative in alternatives {
                let Syntax::Node {
                    kind, args: other, ..
                } = alternative
                else {
                    unreachable!("capture nodes were checked above");
                };
                measure_name(kind, usage, limits)?;
                if other != args {
                    return Err(unsupported(
                        "an exported macro_rules capture with inconsistent alternatives",
                    ));
                }
            }
            if !empty(annotation) {
                if !matches!(annotation, Syntax::Node { kind, .. } if *kind == name("antiquotName"))
                {
                    return Err(unsupported(
                        "an exported macro_rules capture with an invalid annotation",
                    ));
                }
                let unconditional = alternatives.iter().all(|alternative| {
                    alternative
                        .kind()
                        .is_some_and(|kind| kind.parent().leaf_view() == LeafView::Str("pseudo"))
                });
                if !unconditional {
                    if alternatives.len() != 1 {
                        return Err(unsupported(
                            "an exported macro_rules guard with multiple syntax kinds",
                        ));
                    }
                    guards.push(ScalarGuard::CaptureKind {
                        path: path.clone(),
                        kind: canonical.kind().expect("checked capture node").parent(),
                    });
                }
            }
            let variable = match binding {
                Syntax::Ident { val, .. } if *val != name("_") => {
                    // The pin binds TSyntax of every alternative's kind. The
                    // scalar body compiler currently retains one category, so
                    // a named choice cannot borrow that category's conversions.
                    if alternatives.len() != 1 {
                        return Err(unsupported(
                            "an exported macro_rules capture with multiple syntax kinds",
                        ));
                    }
                    fln_syntax::hygiene::add_macro_scope(
                        &name("Lean.Elab.Command.elabMacro"),
                        val,
                        1,
                    )
                    .map_err(|_| {
                        unsupported("an exported macro_rules capture with invalid hygiene")
                    })?
                }
                Syntax::Ident { .. } => continue,
                Syntax::Atom { val, .. } if val == "_" => continue,
                _ => {
                    return Err(unsupported(
                        "an exported macro_rules pattern with an expression capture",
                    ));
                }
            };
            variables.push((path, variable));
        }
        if variables != rule.variables {
            return Err(unsupported(
                "an exported macro_rules pattern with inconsistent scalar capture paths",
            ));
        }
    }
    Ok(PatternProgram {
        guards,
        sequences,
        tokens,
    })
}

#[cfg(test)]
fn scalar_guards(
    key: &Name,
    rule: &NotationRule,
    usage: &mut Usage,
    limits: Limits,
) -> Result<Vec<ScalarGuard>, EngineExecutionError> {
    pattern_program(key, rule, usage, limits).map(|pattern| pattern.guards)
}

fn measure_pattern_metadata(
    pattern: &Syntax,
    usage: &mut Usage,
    limits: Limits,
) -> Result<(), EngineExecutionError> {
    measure_pattern_metadata_at(pattern, usage, limits, 0)
}

fn measure_pattern_metadata_at(
    pattern: &Syntax,
    usage: &mut Usage,
    limits: Limits,
    initial_depth: usize,
) -> Result<(), EngineExecutionError> {
    let charge = |usage: &mut Usage, work: usize, bytes: usize| {
        usage.work = usage
            .work
            .checked_add(work)
            .filter(|work| *work <= limits.max_nodes)
            .ok_or_else(|| limit("source macro pattern metadata work", limits.max_nodes))?;
        usage.bytes = usage
            .bytes
            .checked_add(bytes)
            .filter(|bytes| *bytes <= limits.max_bytes)
            .ok_or_else(|| limit("source macro pattern metadata bytes", limits.max_bytes))?;
        Ok::<_, EngineExecutionError>(())
    };
    let mut pending = vec![(pattern, initial_depth)];
    while let Some((syntax, depth)) = pending.pop() {
        charge(usage, 1, 0)?;
        if depth >= limits.max_depth.min(64) {
            return Err(limit(
                "source macro pattern metadata depth",
                limits.max_depth.min(64),
            ));
        }
        match syntax {
            Syntax::Missing => {}
            Syntax::Atom { val, .. } => charge(usage, 0, val.len())?,
            Syntax::Node { kind, args, .. } => {
                measure_name(kind, usage, limits)?;
                charge(usage, args.len(), 0)?;
                pending.extend(args.iter().map(|child| (child, depth + 1)));
            }
            Syntax::Ident {
                raw_val,
                val,
                preresolved,
                ..
            } => {
                measure_name(val, usage, limits)?;
                charge(
                    usage,
                    preresolved.len(),
                    raw_val.owned_backing().map_or(0, str::len),
                )?;
                for target in preresolved {
                    match target {
                        Preresolved::Namespace { ns } => measure_name(ns, usage, limits)?,
                        Preresolved::Decl { name, fields } => {
                            measure_name(name, usage, limits)?;
                            charge(usage, fields.len(), 0)?;
                            for field in fields {
                                charge(usage, 0, field.len())?;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod registration_tests;

/// Both logical construction and its dedicated IR lowering depend on these
/// imported operations. Generated compiler names retain their logical owner
/// here as well, so an absent `_redArg` header cannot hide a source override.
pub(crate) fn dependencies() -> BTreeSet<Name> {
    [
        "Lean.Macro",
        "Lean.MacroM",
        "Lean.Macro.Context",
        "Lean.Macro.State",
        "Lean.Macro.Exception",
        "Lean.Macro.Exception.unsupportedSyntax",
        "Lean.Macro.Context.ref",
        "Lean.Macro.Context.quotContext",
        "Lean.Macro.Context.currMacroScope",
        "Lean.Macro.throwUnsupported",
        "Lean.Macro.throwUnsupported._redArg",
        "Lean.TSyntax.mk",
        "Lean.TSyntax.raw",
        "Lean.TSyntaxArray",
        "Lean.TSyntaxArray.mk",
        "Lean.TSyntaxArray.raw",
        "Lean.Syntax",
        "Lean.SyntaxNodeKind",
        "Lean.Syntax.node",
        "Lean.Syntax.atom",
        "Lean.Syntax.ident",
        "Lean.Syntax.getArg",
        "Lean.Syntax.getArgs",
        "Lean.Syntax.isOfKind",
        "Lean.Syntax.isMissing",
        "Lean.Syntax.matchesNull",
        "Lean.Syntax.matchesIdent",
        "Lean.Syntax.matchesLit",
        "Lean.Syntax.TSepArray",
        "Lean.Syntax.TSepArray.mk",
        "Lean.Syntax.TSepArray.elemsAndSeps",
        "Lean.Syntax.Preresolved",
        "Lean.Syntax.Preresolved.namespace",
        "Lean.Syntax.Preresolved.decl",
        "Lean.SourceInfo.fromRef",
        "Lean.withRef",
        "Lean.replaceRef",
        "Lean.addMacroScope",
        "Lean.Name.anonymous",
        "Lean.Name.str",
        "Lean.Name.num",
        "Lean.Name.str._override",
        "Lean.Name.num._override",
        "EStateM.Result",
        "EStateM.Result.ok",
        "EStateM.Result.error",
        "List.nil",
        "List.cons",
        "Array.mk",
        "Array.emptyWithCapacity",
        "Array.push",
        "String",
        "String.Pos.Raw.mk",
        "Substring.Raw.mk",
        "Bool",
        "Bool.false",
        "Bool.true",
        "Bool.rec",
    ]
    .into_iter()
    .map(name)
    .collect()
}

fn measure_name(
    value: &Name,
    usage: &mut Usage,
    limits: Limits,
) -> Result<(), EngineExecutionError> {
    let mut current = value.clone();
    let mut depth = 0usize;
    while !current.is_anonymous() {
        if depth >= limits.max_depth.min(64) || current.component_overflowed() {
            return Err(limit(
                "source macro template name depth",
                limits.max_depth.min(64),
            ));
        }
        usage.work = usage
            .work
            .checked_add(1)
            .filter(|work| *work <= limits.max_nodes)
            .ok_or_else(|| limit("source macro template work", limits.max_nodes))?;
        let bytes = match current.leaf_view() {
            LeafView::Str(text) => text.len(),
            LeafView::Num(_) => 8,
            LeafView::Anonymous => 0,
        };
        usage.bytes = usage
            .bytes
            .checked_add(bytes)
            .filter(|bytes| *bytes <= limits.max_bytes)
            .ok_or_else(|| limit("source macro template bytes", limits.max_bytes))?;
        current = current.parent();
        depth += 1;
    }
    Ok(())
}

/// Validate the entire registration, including unreachable later clauses. A
/// supported early clause cannot grant export authority to an unchecked tail.
pub(crate) fn validate_shape(
    definition: &SourceMacroDefinition,
    limits: Limits,
) -> Result<Usage, EngineExecutionError> {
    scalar_program(definition, limits).map(|(_, usage)| usage)
}

/// Both logical and IR compilation consume these exact guards. All clauses,
/// names, source buffers and quotation trees share one construction budget.
pub(crate) fn scalar_program(
    definition: &SourceMacroDefinition,
    limits: Limits,
) -> Result<(Vec<Vec<ScalarGuard>>, Usage), EngineExecutionError> {
    if definition.module.is_anonymous()
        || definition.key_module.is_anonymous()
        || definition.declaration.is_anonymous()
        || definition.key.is_anonymous()
        || definition.key == name("null")
        || definition.scope.as_ref().is_some_and(Name::is_anonymous)
        || !definition.rule.starts_registration
        || definition
            .rule
            .fallbacks
            .iter()
            .any(|case| case.starts_registration || !case.fallbacks.is_empty())
    {
        return Err(unsupported(
            "an exported macro without a complete scalar quotation program",
        ));
    }
    let mut usage = Usage { work: 1, bytes: 0 };
    for value in [&definition.module, &definition.declaration, &definition.key]
        .into_iter()
        .chain(definition.scope.iter())
        .chain((definition.key_module != definition.module).then_some(&definition.key_module))
    {
        measure_name(value, &mut usage, limits)?;
    }
    let mut program = Vec::new();
    let mut control_depth = 2usize;
    for rule in definition.rule.cases() {
        if rule.source.is_none() || (rule.throws_unsupported && rule.rhs != Syntax::Missing) {
            return Err(unsupported(
                "an exported macro clause without its complete quoted result",
            ));
        }
        let PatternProgram {
            guards,
            sequences,
            tokens,
        } = pattern_program(&definition.key, rule, &mut usage, limits)?;
        control_depth = control_depth
            .checked_add(guards.len().saturating_add(1))
            .filter(|depth| *depth <= limits.max_depth.min(64))
            .ok_or_else(|| {
                limit(
                    "source macro registration control depth",
                    limits.max_depth.min(64),
                )
            })?;
        program.push(guards);
        let mut seen = BTreeSet::new();
        let mut paths = BTreeSet::new();
        for (path, variable) in &rule.variables {
            measure_name(variable, &mut usage, limits)?;
            usage.work = usage
                .work
                .checked_add(path.len().saturating_add(1))
                .filter(|work| *work <= limits.max_nodes)
                .ok_or_else(|| limit("source macro template work", limits.max_nodes))?;
            if path.is_empty()
                || variable.is_anonymous()
                || !seen.insert(variable)
                || !paths.insert(path)
            {
                return Err(unsupported(
                    "an exported macro with invalid or repeated capture names",
                ));
            }
            if path.len() >= limits.max_depth.min(64) {
                return Err(limit("source macro capture path", limits.max_depth.min(64)));
            }
            // A pattern-free rule is the direct macro command's scalar
            // argument list. Nested paths need the corresponding validated
            // pattern, so metadata alone cannot invent a deeper capture.
            if rule.pattern.is_none() && path.len() != 1 {
                return Err(unsupported(
                    "an exported macro with a nested capture but no checked pattern",
                ));
            }
        }
        let source = rule.source.as_deref().expect("source checked above");
        let source = SourceText::from_utf8(source)
            .map_err(|_| unsupported("an exported macro with invalid quotation source"))?;
        usage.bytes = usage
            .bytes
            .checked_add(source.len_bytes())
            .filter(|bytes| *bytes <= limits.max_bytes)
            .ok_or_else(|| limit("source macro template bytes", limits.max_bytes))?;
        let mut work = usage.work;
        let mut bytes = usage.bytes;
        let mut pending = vec![(&rule.rhs, 0usize)];
        while let Some((syntax, depth)) = pending.pop() {
            work = work
                .checked_add(1)
                .filter(|work| *work <= limits.max_nodes)
                .ok_or_else(|| limit("source macro template work", limits.max_nodes))?;
            if depth >= limits.max_depth.min(64) {
                return Err(limit(
                    "source macro template depth",
                    limits.max_depth.min(64),
                ));
            }
            if let Some(variable) =
                fln_parse::extensions::quotation_raw_input(syntax).map_err(unsupported)?
            {
                if !seen.contains(variable)
                    || sequences.contains_key(variable)
                    || (tokens.contains(variable) && !definition.uses_raw_coercions)
                {
                    return Err(unsupported("an unchecked raw syntax conversion"));
                }
                let mut measured = Usage { work, bytes };
                measure_pattern_metadata_at(syntax, &mut measured, limits, depth)?;
                work = measured.work;
                bytes = measured.bytes;
                continue;
            }
            if let Some((_, variable)) =
                fln_parse::extensions::token_antiquotation(syntax).map_err(unsupported)?
            {
                if !tokens.contains(variable) {
                    return Err(unsupported(
                        "an exported token requires a raw syntax capture",
                    ));
                }
                let mut measured = Usage { work, bytes };
                measure_pattern_metadata_at(syntax, &mut measured, limits, depth)?;
                work = measured.work;
                bytes = measured.bytes;
                continue;
            }
            if let Some(branch) =
                fln_parse::extensions::quotation_missing_case(syntax).map_err(unsupported)?
                && (depth != 0
                    || !seen.contains(branch.variable)
                    || sequences.contains_key(branch.variable)
                    || tokens.contains(branch.variable))
            {
                return Err(unsupported(
                    "an exported missing-syntax conditional requires a scalar capture at clause scope",
                ));
            }
            if let Some((variable, body)) =
                fln_parse::extensions::quotation_reference(syntax).map_err(unsupported)?
            {
                if !seen.contains(variable)
                    || sequences.contains_key(variable)
                    || !(tokens.contains(variable) || definition.uses_raw_coercions)
                {
                    return Err(unsupported(
                        "an exported scoped quotation requires a checked scalar reference",
                    ));
                }
                // The first operand selects source information. It is never
                // emitted as typed syntax, even when the input is a raw token.
                let Syntax::Node { kind, args, .. } = syntax else {
                    unreachable!("quotation reference checked")
                };
                let mut measured = Usage { work, bytes };
                measure_name(kind, &mut measured, limits)?;
                measure_pattern_metadata_at(&args[0], &mut measured, limits, depth + 1)?;
                work = measured.work.saturating_add(args.len());
                bytes = measured.bytes;
                pending.push((body, depth + 1));
                continue;
            }
            if sequences::is_quotation_slot(syntax) {
                // The marker's annotation, dollar framing and names are
                // metadata, but still consume the same complete budget as
                // executable quotation nodes before anything is cloned.
                let Syntax::Node { kind, args, .. } = syntax else {
                    unreachable!("quotation slot checked")
                };
                if args.len() >= limits.max_depth.min(64) {
                    return Err(limit(
                        "source macro quotation node arguments",
                        limits.max_depth.min(64),
                    ));
                }
                work = work.saturating_add(args.len());
                bytes = bytes.saturating_add(kind.to_canonical_bytes().len());
                let mut measured = Usage { work, bytes };
                measure_pattern_metadata_at(&args[0], &mut measured, limits, depth + 1)?;
                work = measured.work;
                bytes = measured.bytes;
                let sequence = whole_sequence(syntax)?.expect("whole sequence slot checked");
                let variable = sequence.capture.variable.ok_or_else(|| {
                    unsupported("an exported quotation splice without a bound sequence")
                })?;
                if sequences.get(variable) != Some(&sequence.capture.type_) {
                    return Err(unsupported(
                        "exported sequence macros require the same capture family, separator and syntax kind",
                    ));
                }
                // These are ordinary quoted children, subject to exactly the
                // same capture, hygiene, depth and byte checks as other nodes.
                pending.extend(sequence.tail.iter().map(|child| (child, depth + 1)));
                continue;
            }
            match syntax {
                Syntax::Missing if rule.throws_unsupported => {}
                Syntax::Missing => {
                    return Err(unsupported("missing syntax in an exported quotation"));
                }
                Syntax::Node { kind, args, .. } => {
                    if kind.to_display_string().contains("antiquot") {
                        return Err(unsupported(
                            "repetition or escaped antiquotation in an exported macro",
                        ));
                    }
                    bytes = bytes.saturating_add(kind.to_canonical_bytes().len());
                    work = work.saturating_add(args.len());
                    if args.len() >= limits.max_depth.min(64) {
                        return Err(limit(
                            "source macro quotation node arguments",
                            limits.max_depth.min(64),
                        ));
                    }
                    pending.extend(args.iter().map(|child| (child, depth + 1)));
                }
                Syntax::Atom { val, .. } => bytes = bytes.saturating_add(val.len()),
                Syntax::Ident {
                    raw_val,
                    val,
                    preresolved,
                    ..
                } => {
                    if tokens.contains(val) {
                        return Err(unsupported(
                            "an exported macro uses a raw token as typed syntax",
                        ));
                    }
                    if sequences.contains_key(val) {
                        return Err(unsupported(
                            "an exported macro uses a sequence capture as scalar syntax",
                        ));
                    }
                    if seen.contains(val) {
                        continue;
                    }
                    if raw_val.text(&source).is_none() {
                        return Err(unsupported(
                            "an exported quotation identifier with an invalid substring",
                        ));
                    }
                    bytes = bytes
                        .saturating_add(raw_val.backing(&source).len())
                        .saturating_add(val.to_canonical_bytes().len());
                    if preresolved.len() >= limits.max_depth.min(64) {
                        return Err(limit(
                            "source macro quotation pre-resolution",
                            limits.max_depth.min(64),
                        ));
                    }
                    for target in preresolved {
                        work = work.saturating_add(1);
                        match target {
                            Preresolved::Namespace { ns } => {
                                bytes = bytes.saturating_add(ns.to_canonical_bytes().len());
                            }
                            Preresolved::Decl { name, fields } => {
                                bytes = bytes.saturating_add(name.to_canonical_bytes().len());
                                if fields.len() >= limits.max_depth.min(64) {
                                    return Err(limit(
                                        "source macro quotation fields",
                                        limits.max_depth.min(64),
                                    ));
                                }
                                for field in fields {
                                    bytes = bytes.saturating_add(field.len());
                                }
                                work = work.saturating_add(fields.len());
                            }
                        }
                    }
                }
            }
            if work > limits.max_nodes {
                return Err(limit("source macro template work", limits.max_nodes));
            }
            if bytes > limits.max_bytes {
                return Err(limit("source macro template bytes", limits.max_bytes));
            }
        }
        if bytes > limits.max_bytes {
            return Err(limit("source macro template bytes", limits.max_bytes));
        }
        usage = Usage { work, bytes };
    }
    // The pinned quotation compiler can leave its result monad unresolved
    // when a literal branch precedes an annotated capture at the same path
    // and another clause follows. Two-clause and reverse-order programs do
    // elaborate. Until that source-inference interaction is reproduced, keep
    // this bounded family outside export rather than accept pin-rejected
    // source merely because its normalized matcher is well typed.
    let mut literal_paths = BTreeSet::new();
    for (index, guards) in program.iter().enumerate() {
        for guard in guards {
            usage.work = usage
                .work
                .checked_add(guard.path().len().saturating_add(1))
                .filter(|work| *work <= limits.max_nodes)
                .ok_or_else(|| limit("source macro pattern work", limits.max_nodes))?;
            if index + 1 < program.len()
                && let ScalarGuard::CaptureKind { path, .. } = guard
                && literal_paths.contains(&path.as_slice())
            {
                return Err(unsupported(
                    "an exported macro combining literal and typed capture clauses before a later fallback",
                ));
            }
        }
        for guard in guards {
            if let ScalarGuard::Literal { path, .. } = guard {
                literal_paths.insert(path.as_slice());
            }
        }
    }
    Ok((program, usage))
}

/// AuxDef.elabAuxDef starts a fresh DeclNameGenerator at index one. Generated
/// macro declarations remain public even when their implementation is hidden.
pub(super) fn declaration_name(
    module: &Name,
    key: &Name,
    namespace: &Name,
    occupied: impl FnMut(&Name) -> bool,
) -> Result<Name, EngineExecutionError> {
    declaration_name_with_tag(module, "macroRules", key, namespace, occupied)
}

/// Generated `app_unexpander` auxiliary name (`_aux_<module>___unexpand_<head>_<n>`).
pub(super) fn unexpander_declaration_name(
    module: &Name,
    head: &Name,
    namespace: &Name,
    occupied: impl FnMut(&Name) -> bool,
) -> Result<Name, EngineExecutionError> {
    declaration_name_with_tag(module, "unexpand", head, namespace, occupied)
}

fn declaration_name_with_tag(
    module: &Name,
    tag: &str,
    key: &Name,
    namespace: &Name,
    mut occupied: impl FnMut(&Name) -> bool,
) -> Result<Name, EngineExecutionError> {
    let suggestion = name("_aux")
        .append_core(module)
        .append_core(&name("_"))
        .append_core(&name(tag))
        .append_core(&key.erase_macro_scopes());
    let mut components = Vec::new();
    let mut current = suggestion;
    while !current.is_anonymous() {
        if components.len() >= 4096 || current.component_overflowed() {
            return Err(limit("source macro declaration name components", 4096));
        }
        components.push(match current.leaf_view() {
            LeafView::Str(value) => value.to_owned(),
            LeafView::Num(value) => value.to_string(),
            LeafView::Anonymous => unreachable!("nonanonymous component"),
        });
        current = current.parent();
    }
    components.reverse();
    let base = components.join("_");
    if base.len() > 64 * 1024 {
        return Err(limit("source macro declaration name bytes", 64 * 1024));
    }
    for index in 1..=4096 {
        let candidate = Name::str(namespace.clone(), format!("{base}_{index}"));
        if !occupied(&candidate) {
            return Ok(candidate);
        }
    }
    Err(limit("source macro declaration name search", 4096))
}

/// Build the kernel-checked `Lean.PrettyPrinter.Unexpander` definition derived
/// from a `notation` command (`mkUnexpander`, `Lean/Elab/Notation.lean:103-128`).
pub(super) fn generate_unexpander(
    declaration: &Name,
    syntax_kind: &Name,
    unexpander: &fln_parse::extensions::Unexpander,
    environment: &Environment,
    limits: Limits,
) -> Result<Declaration, EngineExecutionError> {
    use fln_parse::extensions::UnexpanderItem;

    if environment.contains(declaration) {
        return Err(unsupported(
            "an unexpander declaration name is already occupied",
        ));
    }
    let Some(items) = &unexpander.items else {
        return Err(unsupported(
            "a notation unexpander outside the simple item template compiler",
        ));
    };
    if !matches!(
        environment.find(&name("Lean.PrettyPrinter.Unexpander")),
        Some(ConstantInfo::Defn(_))
    ) || !matches!(
        environment.find(&name("Lean.PrettyPrinter.UnexpandM")),
        Some(ConstantInfo::Defn(_))
    ) {
        return Err(unsupported(
            "unexpander declaration requires checked Unexpander/UnexpandM definitions",
        ));
    }
    let required = [
        "Lean.Syntax",
        "Unit",
        "Unit.unit",
        "EStateM.Result",
        "EStateM.Result.ok",
        "EStateM.Result.error",
        "Bool",
        "Bool.false",
        "Bool.rec",
        "Lean.SourceInfo.fromRef",
        "Lean.Syntax.isOfKind",
        "Lean.Syntax.node",
        "Lean.Syntax.atom",
        "Lean.Name.anonymous",
        "Lean.Name.str",
        "Lean.Name.num",
        "List.nil",
        "List.cons",
        "Array.mk",
    ];
    if required
        .iter()
        .any(|spelling| !environment.contains(&name(spelling)))
    {
        return Err(unsupported(
            "unexpander declaration prerequisites are absent from the environment",
        ));
    }
    if unexpander.arity > 0
        && (!environment.contains(&name("Lean.Syntax.getArg"))
            || !environment.contains(&name("Lean.Syntax.matchesNull")))
    {
        return Err(unsupported(
            "unexpander application-matching prerequisites are absent from the environment",
        ));
    }
    if !unexpander.fixed_idents.is_empty()
        && !environment.contains(&name("Lean.Syntax.matchesIdent"))
    {
        return Err(unsupported(
            "unexpander fixed-ident matching prerequisite is absent from the environment",
        ));
    }

    let mut builder = Builder {
        environment,
        limits,
        usage: Usage { work: 0, bytes: 0 },
        max_height: 0,
    };
    let syntax_type = builder.constant("Lean.Syntax", &[])?;
    let unit_type = builder.constant("Unit", &[])?;
    let unit_val = builder.constant("Unit.unit", &[])?;
    let input = Expr::bvar(2).expect("fixed binder index");
    let state = Expr::bvar(0).expect("fixed binder index");
    let no = builder.constant("Bool.false", &[])?;
    let result_type = builder.app(
        "EStateM.Result",
        &[Level::zero()],
        [unit_type.clone(), unit_type.clone(), syntax_type.clone()],
    )?;
    let failure = builder.app(
        "EStateM.Result.error",
        &[Level::zero()],
        [
            unit_type.clone(),
            unit_type.clone(),
            syntax_type.clone(),
            unit_val,
            state.clone(),
        ],
    )?;
    let boolean = builder.constant("Bool", &[])?;
    let result_motive = Expr::lam(
        Name::anonymous(),
        boolean.clone(),
        result_type,
        BinderInfo::Default,
    );
    let bool_motive = Expr::lam(
        Name::anonymous(),
        boolean.clone(),
        boolean,
        BinderInfo::Default,
    );
    let ident_kind = builder.quoted_name(&name("ident"))?;

    let (info, guard, args_node) = if unexpander.arity == 0 {
        let info = builder.app("Lean.SourceInfo.fromRef", &[], [input.clone(), no])?;
        let guard = builder.app("Lean.Syntax.isOfKind", &[], [input, ident_kind])?;
        (info, guard, None)
    } else {
        let app_kind = builder.quoted_name(&name("Lean.Parser.Term.app"))?;
        let zero = builder.natural(0)?;
        let one = builder.natural(1)?;
        let fn_arg = builder.app("Lean.Syntax.getArg", &[], [input.clone(), zero])?;
        let args_node = builder.app("Lean.Syntax.getArg", &[], [input.clone(), one])?;
        let info = builder.app("Lean.SourceInfo.fromRef", &[], [fn_arg.clone(), no.clone()])?;
        let g0 = builder.app("Lean.Syntax.isOfKind", &[], [input, app_kind])?;
        let g1 = builder.app("Lean.Syntax.isOfKind", &[], [fn_arg, ident_kind])?;
        let arity = builder.natural(unexpander.arity)?;
        let g2 = builder.app("Lean.Syntax.matchesNull", &[], [args_node.clone(), arity])?;
        let mut guard = builder.app(
            "Bool.rec",
            &[Level::one()],
            [bool_motive.clone(), no.clone(), g1, g0],
        )?;
        guard = builder.app(
            "Bool.rec",
            &[Level::one()],
            [bool_motive.clone(), no.clone(), g2, guard],
        )?;
        for (pos, fixed_name) in &unexpander.fixed_idents {
            if *pos >= unexpander.arity {
                return Err(unsupported(
                    "unexpander fixed identifier position exceeds arity",
                ));
            }
            let pos_lit = builder.natural(*pos)?;
            let arg_i = builder.app("Lean.Syntax.getArg", &[], [args_node.clone(), pos_lit])?;
            let quoted = builder.quoted_name(fixed_name)?;
            let g_i = builder.app("Lean.Syntax.matchesIdent", &[], [arg_i, quoted])?;
            guard = builder.app(
                "Bool.rec",
                &[Level::one()],
                [bool_motive.clone(), no.clone(), g_i, guard],
            )?;
        }
        (info, guard, Some(args_node))
    };

    let mut children = Vec::with_capacity(items.len());
    for item in items {
        match item {
            UnexpanderItem::Atom(text) => {
                let text = builder.string(text)?;
                children.push(builder.app("Lean.Syntax.atom", &[], [info.clone(), text])?);
            }
            UnexpanderItem::Argument { position, .. } => {
                let Some(args_node) = &args_node else {
                    return Err(unsupported(
                        "zero-arity notation unexpander references an argument",
                    ));
                };
                if *position >= unexpander.arity {
                    return Err(unsupported("unexpander argument position exceeds arity"));
                }
                let pos = builder.natural(*position)?;
                children.push(builder.app("Lean.Syntax.getArg", &[], [args_node.clone(), pos])?);
            }
        }
    }
    let list = builder.list(syntax_type.clone(), children)?;
    let array = builder.app("Array.mk", &[Level::zero()], [syntax_type.clone(), list])?;
    let kind = builder.quoted_name(syntax_kind)?;
    let output = builder.app("Lean.Syntax.node", &[], [info, kind, array])?;
    let success = builder.app(
        "EStateM.Result.ok",
        &[Level::zero()],
        [
            unit_type.clone(),
            unit_type.clone(),
            syntax_type.clone(),
            output,
            state,
        ],
    )?;
    let body = builder.app(
        "Bool.rec",
        &[Level::one()],
        [result_motive, failure, success, guard],
    )?;
    let value = Expr::lam(
        name("stx"),
        syntax_type.clone(),
        Expr::lam(
            name("ref"),
            syntax_type,
            Expr::lam(name("state"), unit_type, body, BinderInfo::Default),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let type_ = builder.constant("Lean.PrettyPrinter.Unexpander", &[])?;
    Ok(Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: declaration.clone(),
            level_params: Vec::new(),
            type_,
        },
        value,
        hints: ReducibilityHints::Regular(builder.max_height.saturating_add(1)),
        safety: DefinitionSafety::Safe,
        all: vec![declaration.clone()],
    }))
}

pub(crate) fn generate(
    definition: &SourceMacroDefinition,
    environment: &Environment,
    limits: Limits,
) -> Result<Declaration, EngineExecutionError> {
    if environment.contains(&definition.declaration) {
        return Err(unsupported(
            "an exported macro declaration name is already occupied",
        ));
    }
    logical_definition(definition, environment, limits).map(|(value, _)| Declaration::Defn(value))
}

/// Bind the exact body first, then its independently admitted public interface.
/// The measured construction work is returned for the artifact graph's meter.
pub(crate) fn validate_admitted(
    definition: &SourceMacroDefinition,
    private: &Environment,
    public: Option<&Environment>,
    limits: Limits,
) -> Result<Usage, EngineExecutionError> {
    let (expected, usage) = logical_definition(definition, private, limits)?;
    if !matches!(private.find(&definition.declaration), Some(ConstantInfo::Defn(actual)) if *actual == expected)
    {
        return Err(unsupported(
            "an exported macro without its exact checked logical implementation",
        ));
    }
    if let Some(public) = public {
        let valid = match public.find(&definition.declaration) {
            Some(ConstantInfo::Axiom(actual)) => !actual.is_unsafe && actual.base == expected.base,
            Some(ConstantInfo::Defn(actual)) => *actual == expected,
            _ => false,
        };
        if !valid {
            return Err(unsupported(
                "an exported macro without its independently checked public interface",
            ));
        }
    }
    Ok(usage)
}

/// Read the height only from the producing module's admitted implementation.
/// Its public signature may hide the body, even for a public meta declaration.
pub(super) fn producer_height(
    private: &Environment,
    definition: &SourceMacroDefinition,
) -> Result<u32, EngineExecutionError> {
    if let Some(ConstantInfo::Defn(actual)) = private.find(&definition.declaration)
        && let ReducibilityHints::Regular(height @ 1..) = actual.hints
    {
        return Ok(height);
    }
    Err(unsupported(
        "a source macro without a checked producer height",
    ))
}

/// Native source journals carry the checked producer's full program. An
/// imported public signature must match its reconstructed header; a visible
/// definition additionally has to retain the exact implementation.
pub(super) fn validate_imported(
    definition: &SourceMacroDefinition,
    producer_height: u32,
    environment: &Environment,
    limits: Limits,
) -> Result<Usage, EngineExecutionError> {
    let (mut expected, usage) = logical_definition(definition, environment, limits)?;
    // A legacy importer sees implementations where the producer saw only
    // headers. The producer's checked height is part of its definition, so
    // recomputing it from those additional bodies would change the program.
    expected.hints = ReducibilityHints::Regular(producer_height);
    let valid = match environment.find(&definition.declaration) {
        Some(ConstantInfo::Axiom(actual)) => !actual.is_unsafe && actual.base == expected.base,
        Some(ConstantInfo::Defn(actual)) => *actual == expected,
        _ => false,
    };
    if !valid {
        return Err(unsupported(
            "a source macro journal differs from its checked producer",
        ));
    }
    Ok(usage)
}

fn logical_definition(
    definition: &SourceMacroDefinition,
    environment: &Environment,
    limits: Limits,
) -> Result<(DefinitionVal, Usage), EngineExecutionError> {
    let (program, usage) = scalar_program(definition, limits)?;
    crate::imported_parsers::check_local_grammar_prerequisites(environment)?;
    let mut builder = Builder {
        environment,
        limits,
        usage,
        max_height: 0,
    };
    let syntax_type = builder.constant("Lean.Syntax", &[])?;
    let context_type = builder.constant("Lean.Macro.Context", &[])?;
    let state_type = builder.constant("Lean.Macro.State", &[])?;
    let exception_type = builder.constant("Lean.Macro.Exception", &[])?;
    let input = Expr::bvar(2).expect("fixed binder index");
    let context = Expr::bvar(1).expect("fixed binder index");
    let state = Expr::bvar(0).expect("fixed binder index");
    let ref_ = builder.app("Lean.Macro.Context.ref", &[], [context.clone()])?;
    let no = builder.constant("Bool.false", &[])?;
    let info = builder.app("Lean.SourceInfo.fromRef", &[], [ref_.clone(), no])?;
    let quotation = builder.app("Lean.Macro.Context.quotContext", &[], [context.clone()])?;
    let scope = builder.app("Lean.Macro.Context.currMacroScope", &[], [context])?;
    let unsupported_exception = builder.constant("Lean.Macro.Exception.unsupportedSyntax", &[])?;
    let result_type = builder.app(
        "EStateM.Result",
        &[Level::zero()],
        [
            exception_type.clone(),
            state_type.clone(),
            syntax_type.clone(),
        ],
    )?;
    let failure = builder.app(
        "EStateM.Result.error",
        &[Level::zero()],
        [
            exception_type.clone(),
            state_type.clone(),
            syntax_type.clone(),
            unsupported_exception,
            state.clone(),
        ],
    )?;
    let boolean = builder.constant("Bool", &[])?;
    let result_motive = Expr::lam(
        Name::anonymous(),
        boolean.clone(),
        result_type,
        BinderInfo::Default,
    );
    let bool_motive = Expr::lam(
        Name::anonymous(),
        boolean.clone(),
        boolean,
        BinderInfo::Default,
    );
    let mut body = failure.clone();
    let cases: Vec<_> = definition.rule.cases().collect();
    for (rule, guards) in cases.into_iter().zip(program).rev() {
        let source = SourceText::from_utf8(rule.source.as_deref().expect("validated source"))
            .map_err(|_| unsupported("an exported macro with invalid quotation source"))?;
        // Throwing after a match exits this entire registration. Only a guard
        // mismatch can enter `body`, the next clause in this same registration.
        let success = if rule.throws_unsupported {
            failure.clone()
        } else {
            let output = builder.syntax(
                &rule.rhs,
                &rule.variables,
                &source,
                &input,
                &ref_,
                &info,
                &quotation,
                &scope,
                0,
            )?;
            builder.app(
                "EStateM.Result.ok",
                &[Level::zero()],
                [
                    exception_type.clone(),
                    state_type.clone(),
                    syntax_type.clone(),
                    output,
                    state.clone(),
                ],
            )?
        };
        let mut condition = None;
        for guard in guards {
            let argument = builder.capture(&input, guard.path())?;
            let matched = match guard {
                ScalarGuard::Kind { kind, .. } | ScalarGuard::CaptureKind { kind, .. } => {
                    let kind = builder.quoted_name(&kind)?;
                    builder.app("Lean.Syntax.isOfKind", &[], [argument, kind])?
                }
                ScalarGuard::Null { arity, .. } => {
                    let arity = builder.natural(arity)?;
                    builder.app("Lean.Syntax.matchesNull", &[], [argument, arity])?
                }
                ScalarGuard::Ident { value, .. } => {
                    let value = builder.quoted_name(&value)?;
                    builder.app("Lean.Syntax.matchesIdent", &[], [argument, value])?
                }
                ScalarGuard::Literal { kind, value, .. } => {
                    let kind = builder.quoted_name(&kind)?;
                    let value = builder.string(&value)?;
                    builder.app("Lean.Syntax.matchesLit", &[], [argument, kind, value])?
                }
            };
            condition = Some(match condition {
                None => matched,
                Some(previous) => {
                    let no = builder.constant("Bool.false", &[])?;
                    builder.app(
                        "Bool.rec",
                        &[Level::one()],
                        [bool_motive.clone(), no, matched, previous],
                    )?
                }
            });
        }
        body = match condition {
            None => success,
            Some(condition) => builder.app(
                "Bool.rec",
                &[Level::one()],
                [result_motive.clone(), body, success, condition],
            )?,
        };
    }
    // Retain the existing exact producer for an unconditional throwing body.
    // Other bodies share the pin's kind-only outer guard; arity is never tested.
    let body = if body == failure {
        body
    } else {
        let key = builder.quoted_name(&definition.key)?;
        let guard = builder.app("Lean.Syntax.isOfKind", &[], [input, key])?;
        builder.app(
            "Bool.rec",
            &[Level::one()],
            [result_motive, failure, body, guard],
        )?
    };
    let value = Expr::lam(
        name("stx"),
        syntax_type,
        Expr::lam(
            name("context"),
            context_type,
            Expr::lam(name("state"), state_type, body, BinderInfo::Default),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let type_ = builder.constant("Lean.Macro", &[])?;
    let result = DefinitionVal {
        base: ConstantVal {
            name: definition.declaration.clone(),
            level_params: Vec::new(),
            type_,
        },
        value,
        hints: ReducibilityHints::Regular(builder.max_height.saturating_add(1)),
        safety: DefinitionSafety::Safe,
        all: vec![definition.declaration.clone()],
    };
    Ok((result, builder.usage))
}

struct Builder<'a> {
    environment: &'a Environment,
    limits: Limits,
    usage: Usage,
    max_height: u32,
}

impl Builder<'_> {
    fn work(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.usage.work = self
            .usage
            .work
            .checked_add(amount)
            .filter(|work| *work <= self.limits.max_nodes)
            .ok_or_else(|| limit("source macro declaration work", self.limits.max_nodes))?;
        Ok(())
    }

    fn bytes(&mut self, amount: usize) -> Result<(), EngineExecutionError> {
        self.usage.bytes = self
            .usage
            .bytes
            .checked_add(amount)
            .filter(|bytes| *bytes <= self.limits.max_bytes)
            .ok_or_else(|| limit("source macro declaration bytes", self.limits.max_bytes))?;
        Ok(())
    }

    fn constant(&mut self, spelling: &str, levels: &[Level]) -> Result<Expr, EngineExecutionError> {
        self.work(1)?;
        self.bytes(spelling.len())?;
        let name = name(spelling);
        if let Some(ConstantInfo::Defn(definition)) = self.environment.find(&name) {
            self.max_height = self.max_height.max(definition.hints.height());
        }
        Ok(Expr::const_(name, levels.to_vec()))
    }

    fn app<const N: usize>(
        &mut self,
        spelling: &str,
        levels: &[Level],
        arguments: [Expr; N],
    ) -> Result<Expr, EngineExecutionError> {
        let mut result = self.constant(spelling, levels)?;
        self.work(N)?;
        for argument in arguments {
            result = Expr::app(result, argument);
        }
        Ok(result)
    }

    fn natural(&mut self, value: usize) -> Result<Expr, EngineExecutionError> {
        self.work(1)?;
        let value = u64::try_from(value)
            .map_err(|_| unsupported("an unrepresentable macro capture index"))?;
        Ok(Expr::lit(Literal::Nat(NatLit::from_u64(value))))
    }

    fn capture(&mut self, input: &Expr, path: &[usize]) -> Result<Expr, EngineExecutionError> {
        let mut result = input.clone();
        for index in path {
            let index = self.natural(*index)?;
            result = self.app("Lean.Syntax.getArg", &[], [result, index])?;
        }
        Ok(result)
    }

    fn string(&mut self, text: &str) -> Result<Expr, EngineExecutionError> {
        self.work(1)?;
        self.bytes(text.len())?;
        Ok(Expr::lit(Literal::Str(text.to_owned())))
    }

    fn quoted_name(&mut self, value: &Name) -> Result<Expr, EngineExecutionError> {
        let mut components = Vec::new();
        let mut current = value.clone();
        while !current.is_anonymous() {
            self.work(1)?;
            if components.len() >= self.limits.max_depth.min(64) || current.component_overflowed() {
                return Err(limit(
                    "source macro name depth",
                    self.limits.max_depth.min(64),
                ));
            }
            components.push(current.clone());
            current = current.parent();
        }
        let mut result = self.constant("Lean.Name.anonymous", &[])?;
        for component in components.into_iter().rev() {
            result = match component.leaf_view() {
                LeafView::Str(text) => {
                    let text = self.string(text)?;
                    self.app("Lean.Name.str", &[], [result, text])?
                }
                LeafView::Num(number) => {
                    self.work(1)?;
                    let number = Expr::lit(Literal::Nat(NatLit::from_u64(number)));
                    self.app("Lean.Name.num", &[], [result, number])?
                }
                LeafView::Anonymous => unreachable!("nonanonymous component"),
            };
        }
        Ok(result)
    }

    fn list(&mut self, type_: Expr, values: Vec<Expr>) -> Result<Expr, EngineExecutionError> {
        let mut list = self.app("List.nil", &[Level::zero()], [type_.clone()])?;
        for value in values.into_iter().rev() {
            list = self.app("List.cons", &[Level::zero()], [type_.clone(), value, list])?;
        }
        Ok(list)
    }

    #[allow(clippy::too_many_arguments)]
    fn syntax(
        &mut self,
        syntax: &Syntax,
        variables: &[(Vec<usize>, Name)],
        source: &SourceText,
        input: &Expr,
        reference: &Expr,
        info: &Expr,
        quotation: &Expr,
        scope: &Expr,
        depth: usize,
    ) -> Result<Expr, EngineExecutionError> {
        self.work(1)?;
        if depth >= self.limits.max_depth.min(64) {
            return Err(limit(
                "source macro declaration depth",
                self.limits.max_depth.min(64),
            ));
        }
        match syntax {
            Syntax::Missing => Err(unsupported("missing syntax in an exported quotation")),
            Syntax::Node { kind, args, .. } => {
                if let Some(branch) =
                    fln_parse::extensions::quotation_missing_case(syntax).map_err(unsupported)?
                {
                    let (path, _) = variables
                        .iter()
                        .find(|(_, name)| name == branch.variable)
                        .ok_or_else(|| unsupported("an unbound missing-syntax test"))?;
                    let argument = self.capture(input, path)?;
                    let test = self.app("Lean.Syntax.isMissing", &[], [argument])?;
                    let motive = Expr::lam(
                        Name::anonymous(),
                        self.constant("Bool", &[])?,
                        self.constant("Lean.Syntax", &[])?,
                        BinderInfo::Default,
                    );
                    let mut arm = |tree| {
                        self.syntax(
                            tree,
                            variables,
                            source,
                            input,
                            reference,
                            info,
                            quotation,
                            scope,
                            depth + 1,
                        )
                    };
                    let present = arm(branch.present)?;
                    let missing = arm(branch.missing)?;
                    return self.app(
                        "Bool.rec",
                        &[Level::one()],
                        [motive, present, missing, test],
                    );
                }
                if let Some(variable) =
                    fln_parse::extensions::quotation_raw_input(syntax).map_err(unsupported)?
                {
                    let (path, _) = variables
                        .iter()
                        .find(|(_, name)| name == variable)
                        .ok_or_else(|| unsupported("an unbound raw syntax capture"))?;
                    return self.capture(input, path);
                }
                if let Some((token, variable)) =
                    fln_parse::extensions::token_antiquotation(syntax).map_err(unsupported)?
                {
                    let (path, _) = variables
                        .iter()
                        .find(|(_, name)| name == variable)
                        .ok_or_else(|| unsupported("an unbound token reference"))?;
                    let captured = self.capture(input, path)?;
                    let yes = self.constant("Bool.true", &[])?;
                    let canonical = self.app("Lean.SourceInfo.fromRef", &[], [captured, yes])?;
                    let value = self.string(token)?;
                    return self.app("Lean.Syntax.atom", &[], [canonical, value]);
                }
                if let Some((variable, body)) =
                    fln_parse::extensions::quotation_reference(syntax).map_err(unsupported)?
                {
                    let (path, _) = variables
                        .iter()
                        .find(|(_, name)| name == variable)
                        .ok_or_else(|| unsupported("an unbound quotation reference"))?;
                    let target = self.capture(input, path)?;
                    let selected = self.app("Lean.replaceRef", &[], [target, reference.clone()])?;
                    let no = self.constant("Bool.false", &[])?;
                    let scoped =
                        self.app("Lean.SourceInfo.fromRef", &[], [selected.clone(), no])?;
                    return self.syntax(
                        body,
                        variables,
                        source,
                        input,
                        &selected,
                        &scoped,
                        quotation,
                        scope,
                        depth + 1,
                    );
                }
                if let Some(sequence) = whole_sequence(syntax)? {
                    let variable = sequence.capture.variable.ok_or_else(|| {
                        unsupported("an exported quotation splice without a bound sequence")
                    })?;
                    let (path, _) = variables
                        .iter()
                        .find(|(_, name)| name == variable)
                        .ok_or_else(|| {
                            unsupported("an exported quotation splice without its capture")
                        })?;
                    let captured = self.capture(input, path)?;
                    let array = self.app("Lean.Syntax.getArgs", &[], [captured.clone()])?;
                    let kind_type = self.constant("Lean.SyntaxNodeKind", &[])?;
                    let kind_value = self.quoted_name(&sequence.capture.type_.kind)?;
                    let kinds = self.list(kind_type, vec![kind_value])?;
                    let mut array = match sequence.capture.type_.family {
                        sequences::SequenceFamily::Optional => {
                            // getOptional? followed by Option.map TSyntax.mk/raw
                            // and re-quotation. Only a singleton null contributes
                            // a child. A malformed carrier denotes none.
                            let one = self.natural(1)?;
                            let test = self.app("Lean.Syntax.matchesNull", &[], [captured, one])?;
                            let syntax = self.constant("Lean.Syntax", &[])?;
                            let array_type =
                                self.app("Array", &[Level::zero()], [syntax.clone()])?;
                            let motive = Expr::lam(
                                Name::anonymous(),
                                self.constant("Bool", &[])?,
                                array_type,
                                BinderInfo::Default,
                            );
                            let list = self.list(syntax.clone(), Vec::new())?;
                            let empty = self.app("Array.mk", &[Level::zero()], [syntax, list])?;
                            self.app("Bool.rec", &[Level::one()], [motive, empty, array, test])?
                        }
                        sequences::SequenceFamily::Many => {
                            // These are opaque logically and identity only
                            // under their pinned implemented_by contracts.
                            let typed =
                                self.app("Lean.TSyntaxArray.mk", &[], [kinds.clone(), array])?;
                            self.app("Lean.TSyntaxArray.raw", &[], [kinds, typed])?
                        }
                        sequences::SequenceFamily::Separated(separator) => {
                            let separator = self.string(&separator)?;
                            let typed = self.app(
                                "Lean.Syntax.TSepArray.mk",
                                &[],
                                [kinds.clone(), separator.clone(), array],
                            )?;
                            self.app(
                                "Lean.Syntax.TSepArray.elemsAndSeps",
                                &[],
                                [kinds, separator, typed],
                            )?
                        }
                    };
                    for child in sequence.tail {
                        let child = self.syntax(
                            child,
                            variables,
                            source,
                            input,
                            reference,
                            info,
                            quotation,
                            scope,
                            depth + 1,
                        )?;
                        let syntax_type = self.constant("Lean.Syntax", &[])?;
                        array =
                            self.app("Array.push", &[Level::zero()], [syntax_type, array, child])?;
                    }
                    let kind = self.quoted_name(kind)?;
                    return self.app("Lean.Syntax.node", &[], [info.clone(), kind, array]);
                }
                let mut children = Vec::new();
                for child in args {
                    children.push(self.syntax(
                        child,
                        variables,
                        source,
                        input,
                        reference,
                        info,
                        quotation,
                        scope,
                        depth + 1,
                    )?);
                }
                let type_ = self.constant("Lean.Syntax", &[])?;
                let list = self.list(type_.clone(), children)?;
                let array = self.app("Array.mk", &[Level::zero()], [type_, list])?;
                let kind = self.quoted_name(kind)?;
                self.app("Lean.Syntax.node", &[], [info.clone(), kind, array])
            }
            Syntax::Atom { val, .. } => {
                let value = self.string(val)?;
                self.app("Lean.Syntax.atom", &[], [info.clone(), value])
            }
            Syntax::Ident {
                raw_val,
                val,
                preresolved,
                ..
            } => {
                if let Some((path, _)) = variables.iter().find(|(_, variable)| variable == val) {
                    return self.capture(input, path);
                }
                let backing = self.string(raw_val.backing(source))?;
                let span = raw_val.span();
                let start = self.natural(span.start().0)?;
                let stop = self.natural(span.end().0)?;
                let start = self.app("String.Pos.Raw.mk", &[], [start])?;
                let stop = self.app("String.Pos.Raw.mk", &[], [stop])?;
                let raw = self.app("Substring.Raw.mk", &[], [backing, start, stop])?;
                let value = self.quoted_name(val)?;
                let value = self.app(
                    "Lean.addMacroScope",
                    &[],
                    [quotation.clone(), value, scope.clone()],
                )?;
                let mut resolved = Vec::new();
                for target in preresolved {
                    resolved.push(match target {
                        Preresolved::Namespace { ns } => {
                            let target = self.quoted_name(ns)?;
                            self.app("Lean.Syntax.Preresolved.namespace", &[], [target])?
                        }
                        Preresolved::Decl { name, fields } => {
                            let target = self.quoted_name(name)?;
                            let mut names = Vec::new();
                            for field in fields {
                                names.push(self.string(field)?);
                            }
                            let string = self.constant("String", &[])?;
                            let fields = self.list(string, names)?;
                            self.app("Lean.Syntax.Preresolved.decl", &[], [target, fields])?
                        }
                    });
                }
                let type_ = self.constant("Lean.Syntax.Preresolved", &[])?;
                let resolved = self.list(type_, resolved)?;
                self.app(
                    "Lean.Syntax.ident",
                    &[],
                    [info.clone(), raw, value, resolved],
                )
            }
        }
    }
}
