//! Native source simp sets, attached to immutable environment snapshots.
//!
//! This is a versioned source journal, not the Reference's serialized extension.
//! Entries select existing safe definitions or proposition lemmas; they carry no
//! proof authority. The ordinary elaborator and both checkers validate all uses.
use crate::journal_memo::{JournalMemo, Prefix};
use crate::macro_inline::Kind as InlineKind;
use crate::ordered::{OrdMap, OrdSet};
use fln_core::{
    expr::{Expr, ExprNode},
    level::{Level, LevelView},
    name::Name,
};
use fln_env::{
    constants::{ConstantInfo, DefinitionSafety},
    environment::Environment,
    extensions::{CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance},
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, PoisonError};
pub mod defeq;
pub mod equations;
pub mod export;
mod imports;
pub mod lint;
pub mod named;
pub mod norm_cast;
pub use imports::{
    ImportedSimpRule, import_rules, register_imported_proof, register_unfold_theorems,
};

/// A `prio` tree's value: a decimal numeral, `default`/`low`/`mid`/`high` (1000, 100, 500 and
/// 10000, vendored `src/Init/Notation.lean`), parenthesized priorities, or `+`/`-` priority
/// arithmetic (`Syntax.addPrio`/`Syntax.subPrio`, vendored `src/Init/Meta.lean:25-29`).
pub(in crate::source) fn priority_value(
    priority: &fln_syntax::tree::Syntax,
) -> Result<u32, crate::NatDefinitionElabError> {
    priority_value_bounded(priority, 64)
}

fn priority_value_bounded(
    priority: &fln_syntax::tree::Syntax,
    remaining_depth: usize,
) -> Result<u32, crate::NatDefinitionElabError> {
    use super::super::*;
    let refuse = |expected| NatDefinitionElabError::UnexpectedSyntax { expected };
    let Some(next_depth) = remaining_depth.checked_sub(1) else {
        return Err(failure(SourceInferenceError::ResourceLimit));
    };
    let Syntax::Node { kind, args, .. } = priority else {
        return Err(refuse("numeric priority"));
    };
    let named = [
        ("prioDefault", 1000),
        ("prioLow", 100),
        ("prioMid", 500),
        ("prioHigh", 10000),
    ];
    if let Some((_, value)) = named
        .iter()
        .find(|(name, _)| kind == &Name::from_components([*name]))
    {
        return Ok(*value);
    }
    if kind == &Name::from_components(["prio(_)"]) {
        let [_, inner, _] = args.as_slice() else {
            return Err(refuse("parenthesized priority"));
        };
        return priority_value_bounded(inner, next_depth);
    }
    if kind == &parser_kind(&["Syntax", "addPrio"]) {
        let [left, op, right] = args.as_slice() else {
            return Err(refuse("priority addition"));
        };
        expect_atom(op, "+", "priority addition operator")?;
        let left = priority_value_bounded(left, next_depth)?;
        let right = priority_value_bounded(right, next_depth)?;
        return left
            .checked_add(right)
            .ok_or_else(|| refuse("u32 priority"));
    }
    if kind == &parser_kind(&["Syntax", "subPrio"]) {
        let [left, op, right] = args.as_slice() else {
            return Err(refuse("priority subtraction"));
        };
        expect_atom(op, "-", "priority subtraction operator")?;
        let left = priority_value_bounded(left, next_depth)?;
        let right = priority_value_bounded(right, next_depth)?;
        return Ok(left.saturating_sub(right));
    }
    let numeral = expect_node(
        priority,
        &Name::from_components(["num"]),
        1,
        "priority numeral",
    )?;
    let [Syntax::Atom { val, .. }] = numeral else {
        return Err(refuse("decimal priority"));
    };
    if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
        return Err(refuse("decimal priority"));
    }
    val.parse::<u32>().map_err(|_| refuse("u32 priority"))
}

/// Validate any supported named simp attribute (`method_specs_simp`, `bitvec_to_nat`,
/// `bool_to_prop`). Entries belong to their separate named simp set and must never
/// enter the default `simp` set.
pub(super) fn method_specs_simp_attribute(
    attribute: &fln_syntax::tree::Syntax,
) -> Result<bool, crate::NatDefinitionElabError> {
    Ok(named::attribute(attribute)?.is_some())
}

/// A code generator hint: an inlining kind (the pin's `inlineAttrs`, Lean/Compiler/InlineAttrs.lean),
/// or `specialize` without arguments (Lean/Compiler/Specialize.lean).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CompilerHint {
    Inlining(InlineKind),
    Specialize,
}

/// A code generator hint. Only `macro_inline` changes a value: the pin's compiler unfolds such a
/// definition before evaluating its arguments (`fln_elab::macro_inline`); the others change neither
/// a verdict nor a value. These are enum and parametric attributes, so the pin refuses them `local`
/// or `scoped`, and refuses an inlining kind with arguments. `specialize f` names parameters the pin
/// checks, so it stays refused.
fn compiler_hint(
    attribute: &fln_syntax::tree::Syntax,
) -> Result<Option<CompilerHint>, crate::NatDefinitionElabError> {
    use super::super::*;
    let instance = expect_node(
        attribute,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let hint = match &instance[1] {
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "simple"]) => {
            let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
                return Ok(None);
            };
            let Some(kind) = InlineKind::ALL
                .into_iter()
                .find(|hint| val == &Name::from_components([hint.attribute()]))
            else {
                return Ok(None);
            };
            expect_empty_null(argument, "inlining attribute without arguments")?;
            CompilerHint::Inlining(kind)
        }
        Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Attr", "specialize"]) => {
            let [keyword, arguments] = args.as_slice() else {
                return Ok(None);
            };
            expect_atom(keyword, "specialize", "specialize attribute keyword")?;
            expect_empty_null(arguments, "specialize attribute without arguments")?;
            CompilerHint::Specialize
        }
        _ => return Ok(None),
    };
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    if let CompilerHint::Inlining(kind) = hint
        && let Some(written) = attribute_scope(&scope[0])
    {
        // The pin's `throwAttrMustBeGlobal` (vendored `Lean/Attributes.lean`).
        return Err(NatDefinitionElabError::InvalidAttribute {
            message: format!(
                "Invalid attribute scope: Attribute `[{}]` must be global, not `{written}`",
                kind.attribute()
            ),
            offset: attribute_offset(&instance[1]),
        });
    }
    expect_empty_null(&scope[0], "global compiler hint")?;
    Ok(Some(hint))
}

/// The `local` or `scoped` keyword written in an attribute kind's optional slot.
fn attribute_scope(slot: &fln_syntax::tree::Syntax) -> Option<&'static str> {
    ["local", "scoped"]
        .into_iter()
        .find(|word| spells(slot, word))
}

fn spells(syntax: &fln_syntax::tree::Syntax, word: &str) -> bool {
    match syntax {
        fln_syntax::tree::Syntax::Atom { val, .. } => val == word,
        fln_syntax::tree::Syntax::Node { args, .. } => args.len() == 1 && spells(&args[0], word),
        _ => false,
    }
}

pub(super) fn attribute_offset(
    attribute: &fln_syntax::tree::Syntax,
) -> Option<fln_syntax::source::BytePos> {
    super::super::deprecated::syntax_span(attribute)
        .map(|(start, _)| fln_syntax::source::BytePos(start))
}

/// The pin's refusal of `[macro_inline]` where `isValidMacroInline` fails (vendored
/// `Lean/Compiler/InlineAttrs.lean`): a recursive, mutual, `partial` or opaque declaration.
/// It names the declaration as written and points at the attribute.
pub fn invalid_macro_inline(syntax: &fln_syntax::tree::Syntax) -> crate::NatDefinitionElabError {
    use super::super::*;
    let refused = || {
        let declaration = expect_node(
            syntax,
            &parser_kind(&["Command", "declaration"]),
            2,
            "declaration",
        )?;
        let modifiers = expect_node(
            &declaration[0],
            &parser_kind(&["Command", "declModifiers"]),
            7,
            "declaration modifiers",
        )?;
        let mut offset = None;
        for attribute in super::visibility::attributes(&modifiers[1])? {
            if compiler_hint(attribute)? == Some(CompilerHint::Inlining(InlineKind::MacroInline)) {
                let instance = expect_node(
                    attribute,
                    &parser_kind(&["Term", "attrInstance"]),
                    2,
                    "attribute instance",
                )?;
                offset = attribute_offset(&instance[1]);
                break;
            }
        }
        let name =
            written_name(&declaration[1]).ok_or(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a `macro_inline` attribute on a non-recursive definition",
            })?;
        Ok::<_, NatDefinitionElabError>(NatDefinitionElabError::InvalidAttribute {
            message: format!(
                "Cannot add `[macro_inline]` attribute to `{}`: This attribute does not support \
                 this kind of declaration; only non-recursive definitions are supported",
                name.to_display_string()
            ),
            offset,
        })
    };
    refused().unwrap_or_else(|error| error)
}

/// The identifier of the declaration's `declId`, absent on an anonymous instance.
fn written_name(syntax: &fln_syntax::tree::Syntax) -> Option<&Name> {
    let fln_syntax::tree::Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if *kind == crate::parser_kind(&["Command", "declId"]) {
        return match args.first() {
            Some(fln_syntax::tree::Syntax::Ident { val, .. }) => Some(val),
            _ => None,
        };
    }
    args.iter().take(4).find_map(written_name)
}

/// The last kind controls code generation. Every explicit macro request still
/// needs the pin's non-recursion check, including those superseded later.
#[derive(Default)]
struct Inlining {
    effective: Option<InlineKind>,
    requested_macro: bool,
}

fn inlining(syntax: &fln_syntax::tree::Syntax) -> Result<Inlining, crate::NatDefinitionElabError> {
    use super::super::*;
    let mut choice = Inlining::default();
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(choice);
    };
    if kind != &parser_kind(&["Command", "declaration"]) || args.len() != 2 {
        return Ok(choice);
    }
    let modifiers = expect_node(
        &args[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    for attribute in super::visibility::attributes(&modifiers[1])? {
        if let Some(CompilerHint::Inlining(kind)) = compiler_hint(attribute)? {
            choice.requested_macro |= kind == InlineKind::MacroInline;
            choice.effective = Some(kind);
        }
    }
    // Lean/Elab/DefView.lean adds this *after* the explicit modifiers.
    if args[1].kind() == Some(&parser_kind(&["Command", "abbrev"])) {
        choice.effective = Some(InlineKind::Inline);
    }
    Ok(choice)
}

/// Final entry for the checked declaration's `inlineAttrs` map.
pub fn inline_kind(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<Option<InlineKind>, crate::NatDefinitionElabError> {
    Ok(inlining(syntax)?.effective)
}

/// Whether the declaration's inlining kind is `macro_inline`. The pin keeps one kind per
/// declaration and each attribute in order replaces it (`registerEnumAttributes`'s NameMap,
/// vendored `Lean/Attributes.lean`), so the last inlining attribute decides. [`registration`]
/// validates the attributes and the declaration kind; the elaborator refuses a recursive body.
pub fn macro_inline(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<bool, crate::NatDefinitionElabError> {
    Ok(inline_kind(syntax)? == Some(InlineKind::MacroInline))
}

/// Whether any attribute is `macro_inline`. The pin validates each one as it is applied
/// (`isValidMacroInline`), even when a later inlining attribute replaces its kind.
pub fn macro_inline_requested(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<bool, crate::NatDefinitionElabError> {
    Ok(inlining(syntax)?.requested_macro)
}

/// A reducibility attribute: `reducible`, `irreducible`, `semireducible`, `implicit_reducible` or its
/// alias `instance_reducible` (vendored Lean/ReducibilityAttrs.lean). The pin refuses arguments
/// (`ensureNoArgs`) and the `scoped` kind. `local` would need a section-scoped status, which this
/// engine has no journal for, so it is refused too.
fn reducibility_attribute(
    attribute: &fln_syntax::tree::Syntax,
) -> Result<Option<crate::reducibility::Reducibility>, crate::NatDefinitionElabError> {
    use super::super::*;
    use crate::reducibility::Reducibility;
    let instance = expect_node(
        attribute,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &instance[1] else {
        return Ok(None);
    };
    if kind != &parser_kind(&["Attr", "simple"]) {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, argument] = args.as_slice() else {
        return Ok(None);
    };
    let status = match val.to_display_string().as_str() {
        "reducible" => Reducibility::Reducible,
        "irreducible" => Reducibility::Irreducible,
        "semireducible" => Reducibility::Semireducible,
        "implicit_reducible" => Reducibility::ImplicitReducible,
        "instance_reducible" => Reducibility::InstanceReducible,
        _ => return Ok(None),
    };
    expect_empty_null(argument, "reducibility attribute without arguments")?;
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    expect_empty_null(&scope[0], "global reducibility attribute")?;
    Ok(Some(status))
}

/// Validated attributes attached to a `let rec` or `where` local helper
/// (`Lean/Elab/LetRec.lean`, `Lean/ReducibilityAttrs.lean`, `Lean/Compiler/InlineAttrs.lean`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::source) struct LocalAttributes {
    pub reducibility: Option<crate::reducibility::Reducibility>,
    pub inlining: bool,
    pub macro_inline: bool,
    pub macro_inline_requested: bool,
}

/// Parse and validate the optional `@[...]` attribute slot on a `Term.letRecDecl`.
/// Mirrors the pin's reducibility transition table (starting from `semireducible`)
/// and accepts pure compiler hints (`inline`, `noinline`, `always_inline`,
/// `inline_if_reduce`, `macro_inline`, `specialize`, `never_extract`,
/// `nospecialize`, `weak_specialize`), refusing unknown, scoped/local, or
/// top-level-only attributes (`expose`, `no_expose`, `simp`, `extern`, etc.).
pub(in crate::source) fn local_attributes(
    slot: &fln_syntax::tree::Syntax,
) -> Result<LocalAttributes, crate::NatDefinitionElabError> {
    use super::executable::Attribute as ExecutableAttribute;
    use crate::reducibility::Reducibility;

    let refuse = |expected| crate::NatDefinitionElabError::UnexpectedSyntax { expected };
    let mut parsed = LocalAttributes::default();
    let mut status = Reducibility::Semireducible;
    for attribute in super::visibility::attributes(slot)? {
        if let Some(next) = reducibility_attribute(attribute)? {
            let allowed = match next {
                Reducibility::Reducible | Reducibility::InstanceReducible => {
                    status == Reducibility::Semireducible
                }
                Reducibility::ImplicitReducible => matches!(
                    status,
                    Reducibility::Semireducible | Reducibility::InstanceReducible
                ),
                Reducibility::Irreducible => matches!(
                    status,
                    Reducibility::Semireducible
                        | Reducibility::ImplicitReducible
                        | Reducibility::InstanceReducible
                ),
                Reducibility::Semireducible => false,
            };
            if !allowed {
                return Err(refuse(
                    "a reducibility attribute the local declaration's status admits",
                ));
            }
            status = next;
            parsed.reducibility = Some(next);
            continue;
        }
        if let Some(hint) = compiler_hint(attribute)? {
            match hint {
                CompilerHint::Inlining(kind) => {
                    parsed.inlining = true;
                    parsed.macro_inline = kind == InlineKind::MacroInline;
                    parsed.macro_inline_requested |= parsed.macro_inline;
                }
                CompilerHint::Specialize => {}
            }
            continue;
        }
        if matches!(
            super::executable::attribute(attribute)?,
            Some(
                ExecutableAttribute::NeverExtract
                    | ExecutableAttribute::NoSpecialize
                    | ExecutableAttribute::WeakSpecialize
            )
        ) {
            continue;
        }
        return Err(refuse(
            "a supported attribute on a local recursive declaration",
        ));
    }
    Ok(parsed)
}

/// The reducibility status a declaration's attributes give it, validated in order as the pin's
/// `validate` does for a global attribute on a declaration of this file:
/// - only a definition takes one ("is not a definition");
/// - `reducible` and `implicit_reducible` need the status `semireducible`;
/// - `irreducible` needs `semireducible` or `implicit_reducible`;
/// - `semireducible` is refused ("declarations are `[semireducible]` by default").
///
/// `def` starts `semireducible` and `abbrev` `reducible`. An `instance` (`implicit_reducible`) is
/// refused here, as is any other declaration: the pin's `isDefinition` admits a data instance, but
/// its name is the instance command's, read elsewhere. Like `registration`, this only describes
/// metadata, installed on the successor of ordinary declaration admission.
pub fn reducibility(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<Option<(Name, crate::reducibility::Reducibility)>, crate::NatDefinitionElabError> {
    use super::super::*;
    use crate::reducibility::Reducibility;
    let refuse = |expected| NatDefinitionElabError::UnexpectedSyntax { expected };
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    let mut requested = Vec::new();
    for attribute in super::visibility::attributes(&modifiers[1])? {
        if let Some(status) = reducibility_attribute(attribute)? {
            requested.push(status);
        }
    }
    let inline_instance = instance_command::inline_registration(syntax)?.is_some();
    if requested.is_empty() && !inline_instance {
        return Ok(None);
    }
    let mut status = if declaration[1].kind() == Some(&parser_kind(&["Command", "definition"])) {
        Reducibility::Semireducible
    } else if declaration[1].kind() == Some(&parser_kind(&["Command", "abbrev"])) {
        Reducibility::Reducible
    } else if requested.is_empty() {
        return Ok(None);
    } else {
        return Err(refuse("a reducibility attribute on a `def` or an `abbrev`"));
    };
    for next in requested {
        let allowed = match next {
            Reducibility::Reducible | Reducibility::InstanceReducible => {
                status == Reducibility::Semireducible
            }
            Reducibility::ImplicitReducible => matches!(
                status,
                Reducibility::Semireducible | Reducibility::InstanceReducible
            ),
            Reducibility::Irreducible => matches!(
                status,
                Reducibility::Semireducible
                    | Reducibility::ImplicitReducible
                    | Reducibility::InstanceReducible
            ),
            Reducibility::Semireducible => false,
        };
        if !allowed {
            return Err(refuse(
                "a reducibility attribute the declaration's status admits",
            ));
        }
        status = next;
    }
    let id = expect_node(
        &expect_node(
            &declaration[1],
            declaration[1].kind().ok_or_else(|| refuse("declaration"))?,
            if declaration[1].kind() == Some(&parser_kind(&["Command", "definition"])) {
                5
            } else {
                4
            },
            "definition",
        )?[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "declaration id",
    )?;
    let Syntax::Ident { val, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    if val.is_anonymous() {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    }
    Ok(Some((val.clone(), status)))
}

/// Validate a bare `@[norm_cast]` attribute (global, local, or scoped).
pub(super) fn norm_cast_attribute(
    attribute: &fln_syntax::tree::Syntax,
) -> Result<bool, crate::NatDefinitionElabError> {
    use super::super::*;
    let instance = expect_node(
        attribute,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let Syntax::Node { kind, args, .. } = &instance[1] else {
        return Ok(false);
    };
    if kind != &parser_kind(&["Attr", "norm_cast"]) {
        return Ok(false);
    }
    let [head, label, priority] = args.as_slice() else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "norm_cast attribute",
        });
    };
    expect_atom(head, "norm_cast", "norm_cast attribute keyword")?;
    expect_empty_null(label, "norm_cast without label")?;
    expect_empty_null(priority, "norm_cast without priority")?;
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    match expect_null_args(&scope[0], "norm_cast attribute scope")? {
        [] => {}
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "local"]),
                1,
                "local attribute",
            )?;
            expect_atom(&parts[0], "local", "local attribute keyword")?;
        }
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "scoped"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "scoped"]),
                1,
                "scoped attribute",
            )?;
            expect_atom(&parts[0], "scoped", "scoped attribute keyword")?;
        }
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "global, local or scoped norm_cast attribute",
            });
        }
    }
    Ok(true)
}

/// Decode a canonical inline global `@[simp]` request. This only describes
/// metadata: it must be installed on the successor of ordinary declaration
/// admission, never before.
pub fn registration(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<Option<(Name, u32, bool, bool)>, crate::NatDefinitionElabError> {
    registration_with_scope(syntax, false)
}

/// Decode an inline `@[local simp]` request on a declaration.
pub fn local_registration(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<Option<(Name, u32, bool, bool)>, crate::NatDefinitionElabError> {
    registration_with_scope(syntax, true)
}

fn registration_with_scope(
    syntax: &fln_syntax::tree::Syntax,
    local: bool,
) -> Result<Option<(Name, u32, bool, bool)>, crate::NatDefinitionElabError> {
    use super::super::*;
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    instance_command::default_registration(syntax)?;
    instance_command::inline_registration(syntax)?;
    let mut simp = None;
    let mut method_specs_simp = false;
    let mut norm_cast = false;
    let mut inlining = false;
    let mut macro_inline = false;
    for attribute in super::visibility::attributes(&modifiers[1])? {
        if super::visibility::exposure_attribute(attribute)?.is_some()
            || super::executable::attribute(attribute)?.is_some()
            || super::symm::attribute(attribute)?.is_some()
            || super::ext::attribute(attribute)?.is_some()
            || super::grind::attribute(attribute)?.is_some()
            || super::congr::attribute(attribute)?.is_some()
            || super::eliminators::attribute(attribute)?.is_some()
            || instance_command::default_attribute(attribute)?.is_some()
            || instance_command::attribute_priority(attribute)?.is_some()
        {
            continue;
        }
        if norm_cast_attribute(attribute)? {
            norm_cast = true;
            continue;
        }
        if method_specs_simp_attribute(attribute)? {
            method_specs_simp = true;
            continue;
        }
        if let Some(hint) = compiler_hint(attribute)? {
            if let CompilerHint::Inlining(kind) = hint {
                inlining = true;
                macro_inline |= kind == InlineKind::MacroInline;
            }
            continue;
        }
        // Read by `reducibility`.
        if reducibility_attribute(attribute)?.is_some() {
            continue;
        }
        // Recorded once the declaration is admitted (`deprecated_registration` / `validate_deprecated_args`).
        if super::super::deprecated::deprecated_attribute(attribute)?.is_some()
            || super::super::deprecated::deprecated_arg_attribute(attribute)?.is_some()
        {
            continue;
        }
        if simp.replace(attribute).is_some() {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "one simp attribute beside exposure attributes",
            });
        }
    }
    // An opaque declaration can carry a proof. The checked owner decides
    // whether this is a data error or an unsupported opaque proof.
    if method_specs_simp
        && !["definition", "abbrev", "theorem", "instance", "opaque"]
            .iter()
            .any(|kind| declaration[1].kind() == Some(&parser_kind(&["Command", kind])))
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "method_specs_simp definition, abbreviation, theorem, instance or opaque",
        });
    }
    // The pin's `checkIsDefinition`: a definition (`def`, `abbrev`, `instance`) or an opaque
    // constant; a theorem or an axiom is refused, "Declaration `d` is not a definition".
    if inlining
        && !["definition", "abbrev", "instance", "opaque"]
            .iter()
            .any(|kind| declaration[1].kind() == Some(&parser_kind(&["Command", kind])))
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "an inlining attribute on a definition or an opaque constant",
        });
    }
    // The pin validates each `macro_inline` it applies (`isValidMacroInline`, vendored
    // `Lean/Compiler/InlineAttrs.lean:31`): a definition, so not an opaque constant or a
    // `partial def` (an opaque at the pin), alone in its group and not recursive. The
    // elaborator refuses a recursive body, and the journal a definition in a mutual group.
    if macro_inline
        && (!["definition", "abbrev", "instance"]
            .iter()
            .any(|kind| declaration[1].kind() == Some(&parser_kind(&["Command", kind])))
            || super::super::partial::is_partial(syntax))
    {
        return Err(invalid_macro_inline(syntax));
    }
    if norm_cast
        && !["definition", "abbrev", "theorem", "instance", "axiom"]
            .iter()
            .any(|kind| declaration[1].kind() == Some(&parser_kind(&["Command", kind])))
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "norm_cast definition, abbreviation, theorem, instance or axiom",
        });
    }
    let Some(attribute) = simp else {
        return Ok(None);
    };
    let instance = expect_node(
        attribute,
        &parser_kind(&["Term", "attrInstance"]),
        2,
        "attribute instance",
    )?;
    let scope = expect_node(
        &instance[0],
        &parser_kind(&["Term", "attrKind"]),
        1,
        "attribute scope",
    )?;
    let is_local = match expect_null_args(&scope[0], "global or local simp attribute")? {
        [] => false,
        [syntax] if syntax.kind() == Some(&parser_kind(&["Term", "local"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "local"]),
                1,
                "local attribute",
            )?;
            expect_atom(&parts[0], "local", "local attribute keyword")?;
            true
        }
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "global or local simp attribute",
            });
        }
    };
    let (reverse, priority, post) = if matches!(
        &instance[1],
        Syntax::Node { kind, args, .. }
            if kind == &parser_kind(&["Attr", "simple"])
                && matches!(args.as_slice(), [Syntax::Ident { val, .. }, _]
                    if val == &Name::from_components(["simp"]))
    ) {
        let parts = expect_node(
            &instance[1],
            &parser_kind(&["Attr", "simple"]),
            2,
            "simple simp attribute",
        )?;
        let priority = match expect_null_args(&parts[1], "simp priority")? {
            [] => 1000,
            [priority] => priority_value(priority)?,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "numeric priority",
                });
            }
        };
        (false, priority, true)
    } else {
        let parts = expect_node(
            &instance[1],
            &parser_kind(&["Attr", "simp"]),
            4,
            "simp attribute",
        )?;
        expect_atom(&parts[0], "simp", "simp attribute keyword")?;
        let post = post_phase(&parts[1])?;
        let reverse = match expect_null_args(&parts[2], "simp direction")? {
            [] => false,
            [Syntax::Atom { val, .. }] if val == "←" || val == "<-" => true,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "simp direction",
                });
            }
        };
        let priority = match expect_null_args(&parts[3], "simp priority")? {
            [] => 1000,
            [priority] => priority_value(priority)?,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "numeric priority",
                });
            }
        };
        (reverse, priority, post)
    };
    if declaration[1].kind() == Some(&parser_kind(&["Command", "instance"])) {
        // The pin applies simp to the admitted constant: proof instances are
        // theorem rules, and data instances are definitions to unfold. Reuse
        // the instance reader, including its anonymous-name marker; only the
        // eventual owner admission can supply that generated name.
        let Some((name, _)) = instance_command::registration(syntax)? else {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "simp instance declaration",
            });
        };
        return Ok((local == is_local).then_some((name, priority, reverse, post)));
    }
    let definition = match &declaration[1] {
        Syntax::Node { kind, .. } if kind == &parser_kind(&["Command", "definition"]) => {
            expect_node(&declaration[1], kind, 5, "definition")?
        }
        Syntax::Node { kind, .. } if kind == &parser_kind(&["Command", "abbrev"]) => {
            // Abbreviations use the same checked definition/unfold registry,
            // but their syntax has no trailing deriving slot.
            expect_node(&declaration[1], kind, 4, "abbreviation")?
        }
        Syntax::Node { kind, .. } if kind == &parser_kind(&["Command", "theorem"]) => {
            expect_node(&declaration[1], kind, 4, "theorem")?
        }
        Syntax::Node { kind, .. } if kind == &parser_kind(&["Command", "axiom"]) => {
            expect_node(&declaration[1], kind, 3, "axiom")?
        }
        _ => {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "simp definition, abbreviation, theorem, axiom or instance",
            });
        }
    };
    let id = expect_node(
        &definition[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "declaration id",
    )?;
    level_syntax::explicit_parameters(&id[1])?;
    let Syntax::Ident { val, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    if val.is_anonymous() {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    }
    Ok((local == is_local).then(|| (val.clone(), priority, reverse, post)))
}

/// Decode the shared attribute/argument phase syntax without discarding an
/// explicit marker. The pin defaults theorem registrations to the post tree.
pub(in crate::source) fn post_phase(
    syntax: &fln_syntax::tree::Syntax,
) -> Result<bool, crate::NatDefinitionElabError> {
    use super::super::*;
    match expect_null_args(syntax, "simp phase")? {
        [] => Ok(true),
        [phase] => {
            for (kind, marker, post) in [("simpPre", "↓", false), ("simpPost", "↑", true)] {
                if phase.kind() == Some(&parser_kind(&["Tactic", kind])) {
                    let parts =
                        expect_node(phase, &parser_kind(&["Tactic", kind]), 1, "simp phase")?;
                    expect_atom(&parts[0], marker, "simp phase marker")?;
                    return Ok(post);
                }
            }
            Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "simp phase",
            })
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "simp phase",
        }),
    }
}

const MAGIC: &[u8] = b"FLNSIMP\x01";
// Preserve the original bytes for ordinary source names. Internal names use
// the shared tagged structural codec in a separately versioned payload, so a
// private numeric component can never be mistaken for a source string "0".
const STRUCTURAL_MAGIC: &[u8] = b"FLNSIMP\x02";
// Auxiliary proofs add a new row form; existing v1/v2 rows keep their bytes.
const PROOF_MAGIC: &[u8] = b"FLNSIMP\x03";
// Native additions capture their persistent indexing/flags at registration.
// Later reducibility/class changes cannot rewrite already exported entries.
const SNAPSHOT_MAGIC: &[u8] = b"FLNSIMP\x04";
// Equation theorem origins remain separate from their definition's unfolding.
// The association records only the pin's recursive attribute-erasure relation.
const UNFOLD_THEOREMS_MAGIC: &[u8] = b"FLNSIMP\x05";
// Native auxiliary-proof simp entries (e.g. `_simp_1` for `Iff` rules) carry
// both their checked proof constant and their registration-time export snapshot.
const PROOF_SNAPSHOT_MAGIC: &[u8] = b"FLNSIMP\x06";
// A phase envelope preserves every historical row byte-for-byte. It wraps
// exactly one legacy addition; erasure remains common to both phase trees.
const PHASE_MAGIC: &[u8] = b"FLNSIMP\x07";
// A proof's type traversal and an imported library's journal are independent
// resources. Init alone carries more than ten thousand simp events.
const MAX_TYPE_STEPS: usize = 4096;
const MAX_BYTES: usize = 16384;

/// Per-entry handle charge (`std::mem::size_of::<ExtensionEntry>()`), accounted
/// alongside each entry's wire payload bytes.
pub const ENTRY_ACCOUNTING_BYTES: u128 =
    std::mem::size_of::<fln_env::extensions::ExtensionEntry>() as u128;

/// Pin-extracted default-simp closure metrics (`cargo run -p fln-olean
/// --example simp_journal_population -- LIB/lean Init Std Lean`, schema
/// `fln-simp-journal-population/3`, pin `v4.36.0`
/// `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
/// Re-checked against the live pinned `.olean` files by
/// `fln::source_check::modules::imported::simp::tests::pinned_init_std_and_lean_populations_match_derived_journal_bounds_and_oversize_refuses_typed`.
pub const PINNED_INIT_SIMP_MODULES: usize = 668;
pub const PINNED_INIT_SIMP_EVENTS: u64 = 10_378;
pub const PINNED_INIT_SIMP_RETAINED_EVENTS: u64 = 10_378;
pub const PINNED_INIT_SIMP_MAX_PAYLOAD_BYTES: u128 = 873_901;

pub const PINNED_STD_SIMP_MODULES: usize = 994;
pub const PINNED_STD_SIMP_EVENTS: u64 = 15_285;
pub const PINNED_STD_SIMP_RETAINED_EVENTS: u64 = 15_285;
pub const PINNED_STD_SIMP_MAX_PAYLOAD_BYTES: u128 = 1_510_553;

pub const PINNED_LEAN_SIMP_MODULES: usize = 2_419;
pub const PINNED_LEAN_SIMP_EVENTS: u64 = 21_220;
pub const PINNED_LEAN_SIMP_RETAINED_EVENTS: u64 = 21_220;
pub const PINNED_LEAN_SIMP_MAX_PAYLOAD_BYTES: u128 = 2_496_025;

/// Exact aggregate journal charge (`retained_events * ENTRY_ACCOUNTING_BYTES + payload_bytes`).
pub const fn accounted_journal_bytes(retained_events: u64, payload_bytes: u128) -> Option<u128> {
    match (retained_events as u128).checked_mul(ENTRY_ACCOUNTING_BYTES) {
        Some(overhead) => overhead.checked_add(payload_bytes),
        None => None,
    }
}

/// Headroom multiple over the pinned `Lean` closure (covering `Init` and
/// `Std`) so user modules and downstream libraries on top of
/// `import Lean` can register local `@[simp]` rules and snapshots without
/// overflowing the native journal, while oversize imports fail closed with
/// [`SimpSetError::Limit`].
pub const JOURNAL_HEADROOM_FACTOR: u128 = 8;

/// Mechanically derived native simp journal byte ceiling (`8×` the pinned
/// `Lean` closure's worst-case native journal footprint; admitting a larger
/// library never grants more work to any per-proof classifier).
pub const MAX_JOURNAL_BYTES: u128 = JOURNAL_HEADROOM_FACTOR
    * ((PINNED_LEAN_SIMP_RETAINED_EVENTS as u128) * ENTRY_ACCOUNTING_BYTES
        + PINNED_LEAN_SIMP_MAX_PAYLOAD_BYTES);

pub fn check_journal_capacity(entries: usize, payload_bytes: u128) -> Result<(), SimpSetError> {
    let bytes = u64::try_from(entries)
        .ok()
        .and_then(|count| accounted_journal_bytes(count, payload_bytes))
        .ok_or(SimpSetError::Limit)?;
    if bytes > MAX_JOURNAL_BYTES {
        return Err(SimpSetError::Limit);
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimpSetError {
    Malformed,
    Limit,
    UnknownDeclaration(Name),
    UnsupportedDeclaration(Name),
}
impl std::fmt::Display for SimpSetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed => f.write_str("malformed native source simp set"),
            Self::Limit => f.write_str("native source simp set resource limit"),
            Self::UnknownDeclaration(n) => {
                write!(f, "unknown simp declaration {}", n.to_display_string())
            }
            Self::UnsupportedDeclaration(n) => write!(
                f,
                "simp requires a safe definition or supported proof rule: {}",
                n.to_display_string()
            ),
        }
    }
}
impl std::error::Error for SimpSetError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimpEntry {
    /// Attribute origin: erasure and explicit replacement act on this identity.
    pub declaration: Name,
    /// Already oriented proof, distinct from the origin and never an unfolding.
    pub proof: Option<Name>,
    pub priority: u32,
    pub reverse: bool,
    /// The theorem tree: false rewrites before visiting the node's arguments.
    pub post: bool,
    pub order: usize,
}

impl SimpEntry {
    /// How `self` stands to `other` in the order of application. Rules of two origins that
    /// share a proof have one order of registration, and then their names decide.
    pub(in crate::source) fn applies_before(&self, other: &Self) -> std::cmp::Ordering {
        (other.priority.cmp(&self.priority))
            .then_with(|| self.order.cmp(&other.order))
            .then_with(|| self.declaration.cmp(&other.declaration))
    }
}

/// Active rules, name-wide erasures, and suppressed `(origin, reverse)` directions.
/// Directional masks stay separate so erasing one orientation preserves its converse.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::source) struct SimpSelection {
    /// In their order of application.
    pub(in crate::source) rules: Arc<Vec<SimpEntry>>,
    pub(in crate::source) erased: Arc<BTreeSet<Name>>,
    pub(in crate::source) suppressed: Arc<BTreeSet<(Name, bool)>>,
    /// The origins of the rules.
    pub(in crate::source) origins: OrdSet<Name>,
}

pub(in crate::source) fn journal_name() -> Name {
    descriptor().name
}

fn descriptor() -> ExtensionDescriptor {
    ExtensionDescriptor {
        name: Name::from_components(["FrankenLean", "sourceSimp", "v1"]),
        merge: MergeSemantics::AppendOrdered,
        checkpoint: CheckpointSemantics::FullJournal,
        provenance: PayloadProvenance::Understood,
    }
}
fn validate(env: &Environment, name: &Name, reverse: bool) -> Result<(), SimpSetError> {
    // A theorem is a proposition by admission. Its kind says so without decoding its proof.
    if !reverse && env.is_thm(name) == Some(true) {
        return Ok(());
    }
    let info = env
        .find(name)
        .ok_or_else(|| SimpSetError::UnknownDeclaration(name.clone()))?;
    let mut ty = match info {
        ConstantInfo::Defn(d) if d.safety == DefinitionSafety::Safe && !reverse => return Ok(()),
        // Theorem admission already establishes that the complete telescope is
        // a proposition. Forward rules can now compile its conclusion to True
        // or a final refutation to False; no new typing authority is added here.
        ConstantInfo::Thm(_) if !reverse => return Ok(()),
        ConstantInfo::Axiom(a) if !a.is_unsafe && !reverse => {
            return if is_proposition(env, &a.base.type_)? {
                Ok(())
            } else {
                Err(SimpSetError::UnsupportedDeclaration(name.clone()))
            };
        }
        ConstantInfo::Ctor(c) if !c.is_unsafe && !reverse => {
            return if is_proposition(env, &c.base.type_)? {
                Ok(())
            } else {
                Err(SimpSetError::UnsupportedDeclaration(name.clone()))
            };
        }
        ConstantInfo::Thm(t) => &t.base.type_,
        ConstantInfo::Axiom(a) if !a.is_unsafe => &a.base.type_,
        ConstantInfo::Ctor(c) if !c.is_unsafe => &c.base.type_,
        _ => return Err(SimpSetError::UnsupportedDeclaration(name.clone())),
    };
    // Reversed rules retain the bounded equality/Iff classifier.
    let mut applications = 0;
    for _ in 0..MAX_TYPE_STEPS {
        match ty.node() {
            ExprNode::MData { expr, .. } => ty = expr,
            ExprNode::ForallE { body, .. } if applications == 0 => ty = body,
            ExprNode::App { f, .. } => {
                applications += 1;
                ty = f;
            }
            ExprNode::Const { name: head, levels }
                if (*head == Name::from_components(["Eq"])
                    && applications == 3
                    && levels.len() == 1)
                    || (*head == Name::from_components(["Iff"])
                        && applications == 2
                        && levels.is_empty()) =>
            {
                return Ok(());
            }
            _ => return Err(SimpSetError::UnsupportedDeclaration(name.clone())),
        }
    }
    Err(SimpSetError::Limit)
}

/// The pin's `isPropQuick` / `isArrowProp` sufficient condition, extended to
/// closed telescope variables. Inspect only already admitted types and require
/// their instantiated result sort to be always zero. This does not reconstruct
/// terms or grant proof authority. Aliases/projections needing normalization
/// remain unsupported; the ordinary tactic driver still checks every use.
fn is_proposition(env: &Environment, expression: &Expr) -> Result<bool, SimpSetError> {
    let mut remaining = MAX_TYPE_STEPS;
    is_proposition_with(env, expression, &mut || {
        remaining = remaining.checked_sub(1).ok_or(SimpSetError::Limit)?;
        Ok(())
    })
}

fn is_proposition_with(
    env: &Environment,
    expression: &Expr,
    spend: &mut impl FnMut() -> Result<(), SimpSetError>,
) -> Result<bool, SimpSetError> {
    let mut locals = Vec::new();
    let mut ty = expression;
    let mut arity = 0usize;
    let (mut head_type, parameters, arguments) = loop {
        spend()?;
        match ty.node() {
            ExprNode::MData { expr, .. } => ty = expr,
            ExprNode::ForallE {
                binder_type, body, ..
            } if arity == 0 => {
                locals.push(binder_type);
                ty = body;
            }
            ExprNode::LetE { type_, body, .. } => {
                locals.push(type_);
                ty = body;
            }
            ExprNode::App { f, .. } => {
                arity += 1;
                ty = f;
            }
            ExprNode::Const { name, levels } => {
                let Some(info) = env.find(name) else {
                    return Ok(false);
                };
                let base = info.constant_val();
                if base.level_params.len() != levels.len() {
                    return Ok(false);
                }
                break (&base.type_, base.level_params.as_slice(), levels.as_slice());
            }
            ExprNode::BVar { idx } => {
                let Some(index) = locals.len().checked_sub(*idx as usize + 1) else {
                    return Ok(false);
                };
                break (locals[index], &[][..], &[][..]);
            }
            _ => return Ok(false),
        }
    };
    loop {
        spend()?;
        match head_type.node() {
            ExprNode::MData { expr, .. } | ExprNode::LetE { body: expr, .. } => head_type = expr,
            ExprNode::ForallE { body, .. } if arity != 0 => {
                arity -= 1;
                head_type = body;
            }
            ExprNode::Sort { level } if arity == 0 => {
                return always_zero(level, parameters, arguments, spend);
            }
            _ => return Ok(false),
        }
    }
}

/// Substitute declaration universe parameters once, with the same total meter
/// as the expression walk. Substituted arguments are in the caller's universe
/// context and must not be interpreted as the callee's parameters a second time.
fn always_zero(
    level: &Level,
    parameters: &[Name],
    arguments: &[Level],
    spend: &mut impl FnMut() -> Result<(), SimpSetError>,
) -> Result<bool, SimpSetError> {
    let mut pending = vec![(level, true)];
    while let Some((level, substitute)) = pending.pop() {
        spend()?;
        match level.view() {
            LevelView::Zero => {}
            LevelView::Max(left, right) => {
                pending.extend([(right, substitute), (left, substitute)]);
            }
            LevelView::IMax(_, right) => pending.push((right, substitute)),
            LevelView::Param(name) if substitute => {
                let mut replacement = None;
                for (parameter, argument) in parameters.iter().zip(arguments) {
                    spend()?;
                    if parameter == name {
                        replacement = Some(argument);
                        break;
                    }
                }
                let Some(replacement) = replacement else {
                    return Ok(false);
                };
                pending.push((replacement, false));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}
fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Result<&'a [u8], SimpSetError> {
    if bytes.len() < n {
        return Err(SimpSetError::Malformed);
    }
    let (head, tail) = bytes.split_at(n);
    *bytes = tail;
    Ok(head)
}
fn number(bytes: &mut &[u8]) -> Result<u32, SimpSetError> {
    Ok(u32::from_le_bytes(
        take(bytes, 4)?
            .try_into()
            .map_err(|_| SimpSetError::Malformed)?,
    ))
}
fn read_name(bytes: &mut &[u8]) -> Result<Name, SimpSetError> {
    let count = number(bytes)? as usize;
    if count == 0 || count > 256 {
        return Err(SimpSetError::Malformed);
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        let len = number(bytes)? as usize;
        if len == 0 || len > MAX_BYTES {
            return Err(SimpSetError::Malformed);
        }
        let part = std::str::from_utf8(take(bytes, len)?).map_err(|_| SimpSetError::Malformed)?;
        name = Name::str(name, part);
    }
    Ok(name)
}

enum JournalEntry {
    Add {
        entry: SimpEntry,
        snapshot: Option<export::Snapshot>,
    },
    UnfoldTheorems {
        declaration: Name,
        theorems: Vec<Name>,
    },
    Erase(Name),
}

/// One decoder for the live simp set and its artifact export. Neither consumer
/// may reinterpret an unknown operation or an imported proof as an unfolding.
fn decode_entry(payload: &[u8], order: usize) -> Result<JournalEntry, SimpSetError> {
    if payload.len() > MAX_BYTES {
        return Err(SimpSetError::Limit);
    }
    if let Some(inner) = payload.strip_prefix(PHASE_MAGIC) {
        // Nested envelopes and envelopes around erasures are not wire forms.
        if inner.starts_with(PHASE_MAGIC) {
            return Err(SimpSetError::Malformed);
        }
        return match decode_entry(inner, order)? {
            JournalEntry::Add {
                mut entry,
                snapshot,
            } => {
                entry.post = false;
                Ok(JournalEntry::Add { entry, snapshot })
            }
            _ => Err(SimpSetError::Malformed),
        };
    }
    let mut bytes = payload;
    let header = take(&mut bytes, MAGIC.len())?;
    let proof_snapshot_row = header == PROOF_SNAPSHOT_MAGIC;
    let proof_row = header == PROOF_MAGIC || proof_snapshot_row;
    let snapshot_row = header == SNAPSHOT_MAGIC || proof_snapshot_row;
    let unfold_theorems_row = header == UNFOLD_THEOREMS_MAGIC;
    let structural = match header {
        header if header == MAGIC => false,
        header
            if header == STRUCTURAL_MAGIC || proof_row || snapshot_row || unfold_theorems_row =>
        {
            true
        }
        _ => return Err(SimpSetError::Malformed),
    };
    let operation = take(&mut bytes, 1)?[0];
    let declaration = if structural {
        crate::instances::read_name(&mut bytes).map_err(|_| SimpSetError::Malformed)?
    } else {
        read_name(&mut bytes)?
    };
    if unfold_theorems_row {
        if operation != 3 {
            return Err(SimpSetError::Malformed);
        }
        let count = number(&mut bytes)? as usize;
        // Every structural name has at least its count and one component tag
        // plus a length/value payload.
        // Refuse impossible lengths before allocating attacker-provided counts.
        if count > bytes.len() / 5 {
            return Err(SimpSetError::Malformed);
        }
        let mut theorems = Vec::new();
        theorems
            .try_reserve(count)
            .map_err(|_| SimpSetError::Limit)?;
        for _ in 0..count {
            theorems.push(
                crate::instances::read_name(&mut bytes).map_err(|_| SimpSetError::Malformed)?,
            );
        }
        if !bytes.is_empty() {
            return Err(SimpSetError::Malformed);
        }
        return Ok(JournalEntry::UnfoldTheorems {
            declaration,
            theorems,
        });
    }
    let proof = if proof_row {
        if operation != 2 {
            return Err(SimpSetError::Malformed);
        }
        Some(crate::instances::read_name(&mut bytes).map_err(|_| SimpSetError::Malformed)?)
    } else {
        None
    };
    let priority = number(&mut bytes)?;
    let reverse = match take(&mut bytes, 1)?[0] {
        0 => false,
        1 => true,
        _ => return Err(SimpSetError::Malformed),
    };
    let snapshot = if snapshot_row {
        if operation != 0 && !(proof_snapshot_row && operation == 2) {
            return Err(SimpSetError::Malformed);
        }
        let snapshot = export::Snapshot::read(&mut bytes)?;
        if reverse && snapshot.is_supported() {
            return Err(SimpSetError::Malformed);
        }
        Some(snapshot)
    } else {
        None
    };
    if !bytes.is_empty() {
        return Err(SimpSetError::Malformed);
    }
    match operation {
        0 | 2 if operation == 0 || (proof_row && !reverse) => Ok(JournalEntry::Add {
            entry: SimpEntry {
                declaration,
                proof,
                priority,
                reverse,
                post: true,
                order,
            },
            snapshot,
        }),
        1 if priority == 0 && !reverse => Ok(JournalEntry::Erase(declaration)),
        _ => Err(SimpSetError::Malformed),
    }
}

/// Read active rows in deterministic priority order. The pin visits a
/// discrimination leaf in insertion order and sorts priorities stably, so
/// first registrations win ties. Re-registering a proof updates its original slot.
/// Corrupt entries and dangling references are errors, never an empty simp set.
pub fn read(env: &Environment) -> Result<Vec<SimpEntry>, SimpSetError> {
    Ok(Arc::unwrap_or_clone(read_with_erased(env)?.rules))
}

/// Active rules and the declaration erasures retained by `SimpTheorems.eraseCore`.
/// An automatic unfolding must respect an erased definition even when a later entry
/// selects one of its equation theorems. `simp only` starts with neither part of this set.
/// Converse masks retain their direction separately: lexical registrations cannot
/// reactivate a globally suppressed origin or erase its surviving converse.
pub(in crate::source) fn read_with_erased(
    env: &Environment,
) -> Result<SimpSelection, SimpSetError> {
    with_replay(env, |replay| replay.finish(env))
}

thread_local! {
    /// The journals replayed last. A replay goes on in an environment that adds declarations and
    /// rows: the rows it has were validated against admitted declarations and stay valid.
    static REPLAYED: std::cell::RefCell<JournalMemo<Replay>> =
        const { std::cell::RefCell::new(JournalMemo::new()) };
    /// Where this thread looks before it reads a whole journal itself.
    static AHEAD: std::cell::RefCell<Option<ReplayAhead>> = const { std::cell::RefCell::new(None) };
}

/// What this thread has replayed and where it looks for more, for the threads that call the result
/// ([`crate::warm`]).
pub(crate) fn hand_over() -> crate::warm::Installer {
    let replayed = REPLAYED.with_borrow(Clone::clone);
    let ahead = AHEAD.with_borrow(Clone::clone);
    Box::new(move || {
        REPLAYED.set(replayed.clone());
        AHEAD.set(ahead.clone());
    })
}

/// The replay of a file's imports, read by one thread for all. Each that needs it adds the rows
/// of the file to a copy of its own.
#[derive(Clone, Default)]
pub(crate) struct ReplayAhead(Arc<Mutex<JournalMemo<Replay>>>);

impl ReplayAhead {
    /// Read the journal of `env`. Who asks for the replay meanwhile waits. A journal that cannot
    /// be read is not kept, and the thread that needs it reports why.
    pub(crate) fn read(&self, env: &Environment) {
        let _ = self.read_and(env, |_| ());
    }

    /// [`Self::read`], and the default set of `env`. That is not kept here: who fills a table with
    /// it may wait for a thread that is waiting for the replay.
    pub(in crate::source) fn read_with_erased(
        &self,
        env: &Environment,
    ) -> Result<SimpSelection, SimpSetError> {
        self.read_and(env, |replay| replay.finish(env))
    }

    fn read_and<R>(
        &self,
        env: &Environment,
        read: impl FnOnce(&mut Replay) -> R,
    ) -> Result<R, SimpSetError> {
        let mut slot = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let found = with_replay(env, read)?;
        *slot = REPLAYED.with_borrow(Clone::clone);
        Ok(found)
    }

    pub(crate) fn hand_over(&self) -> crate::warm::Installer {
        let ahead = self.clone();
        Box::new(move || AHEAD.set(Some(ahead.clone())))
    }

    fn prefix_of(&self, env: &Environment, journal: &Name) -> Option<Prefix<Replay, 1>> {
        let slot = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        slot.prefix(env, [journal])
    }
}

/// What `read` finds in the validated journal of `env`. Sorting out the rows of every import
/// ([`Replay::finish`]) is only for those who want all of them.
fn with_replay<R>(
    env: &Environment,
    read: impl FnOnce(&mut Replay) -> R,
) -> Result<R, SimpSetError> {
    let expected = descriptor();
    let Some(extension) = env.extension(&expected.name) else {
        return Ok(read(&mut Replay::default()));
    };
    if extension.descriptor != expected {
        return Err(SimpSetError::Malformed);
    }
    check_journal_capacity(extension.len(), extension.payload_bytes())?;
    let mut replay = REPLAYED
        .with_borrow(|replayed| replayed.prefix(env, [&expected.name]))
        .or_else(|| {
            let ahead = AHEAD.with_borrow(Clone::clone)?;
            ahead.prefix_of(env, &expected.name)
        })
        .filter(|known| known.table.rows == known.rows[0])
        .map_or_else(Replay::default, |known| known.table);
    let replayed = replay.rows;
    for (row, validation) in env
        .metadata_validation_entries(&expected.name)
        .skip(replayed)
    {
        replay.apply(replay.rows, row.payload.as_ref(), validation)?;
    }
    let found = read(&mut replay);
    REPLAYED.with_borrow_mut(|replayed| replayed.put(env, &[&expected.name], replay));
    Ok(found)
}

/// Share validated replay, stable priority and equation-origin erasure between
/// default and named sets while keeping their journals and selection separate.
fn read_entries<'a>(
    env: &Environment,
    entries: impl IntoIterator<Item = (usize, &'a [u8], &'a Environment)>,
) -> Result<SimpSelection, SimpSetError> {
    let mut replay = Replay::default();
    for (order, payload, validation) in entries {
        replay.apply(order, payload, validation)?;
    }
    Ok(replay.finish(env))
}

/// What the rows read so far have registered, erased and suppressed. A copy shares all of it.
#[derive(Clone, Default)]
struct Replay {
    rows: usize,
    active: OrdMap<(Name, bool), Arc<RuleGroup>>,
    positions: OrdMap<(Name, bool, bool), usize>,
    unfold_theorems: OrdMap<Name, Arc<[Name]>>,
    erased: Arc<BTreeSet<Name>>,
    /// An origin's direction is shared by the pre and post trees. Adding its
    /// converse suppresses every prior phase, and adding that origin again
    /// does not clear the converse mask (`addSimpTheorem`/`eraseFwdIfBwd`).
    directions: OrdSet<(Name, bool)>,
    suppressed: Arc<BTreeSet<(Name, bool)>>,
    erase_work: u128,
    /// The rules as they were last sorted, and the origins whose rules may have changed since.
    sorted: Option<SortedRules>,
}

/// The rules of an origin in one phase: its own, or one for each of its auxiliary proofs.
struct RuleGroup {
    is_auxiliary: bool,
    rules: Vec<SimpEntry>,
}

/// With more changed origins than this all rules are sorted again.
const MOST_CHANGED_ORIGINS: usize = 256;

#[derive(Clone)]
struct SortedRules {
    rules: Arc<Vec<SimpEntry>>,
    origins: OrdSet<Name>,
    changed: Vec<Name>,
    /// With imported metadata, where the rules were sorted. For each that was left out because a
    /// name of it is not visible there, `hidden` has such a name.
    anchor: Option<Environment>,
    hidden: Arc<BTreeSet<Name>>,
}

impl SortedRules {
    /// Whether the rules that are visible in `env`, which adds to where they were sorted, are the
    /// same ones, but for those of the origins that changed.
    fn holds_in(&self, env: &Environment) -> bool {
        match &self.anchor {
            None => !env.has_imported_metadata_validation(),
            Some(anchor) => {
                env.has_same_metadata_validation(anchor)
                    && env.hidden_names_still_absent(anchor, &self.hidden)
            }
        }
    }
}

impl Replay {
    fn apply(
        &mut self,
        order: usize,
        payload: &[u8],
        validation: &Environment,
    ) -> Result<(), SimpSetError> {
        let Self {
            rows,
            active,
            positions,
            unfold_theorems,
            erased,
            directions,
            suppressed,
            erase_work,
            sorted,
        } = self;
        let mut changes = |origin: &Name| {
            if let Some(sorted) = sorted {
                sorted.changed.push(origin.clone());
            }
        };
        *rows += 1;
        match decode_entry(payload, order)? {
            JournalEntry::Add {
                mut entry,
                snapshot,
            } if entry.proof.is_none() => {
                validate(validation, &entry.declaration, entry.reverse)?;
                if matches!(snapshot, Some(export::Snapshot::Theorem { .. }))
                    && let Some(definition) = validation.find_defn(&entry.declaration)
                    && definition.safety == DefinitionSafety::Safe
                {
                    // A captured proof-valued definition selects its evidence,
                    // not occurrences of its name to unfold. Reuse the bounded
                    // proposition classifier so alias headers remain proofs;
                    // a forged theorem snapshot cannot reclassify data.
                    let mut meter = export::Meter {
                        remaining: MAX_TYPE_STEPS,
                        bytes: 0,
                    };
                    if !export::definition_type_is_proposition(
                        validation,
                        &definition.base.type_,
                        &mut meter,
                    )? {
                        return Err(SimpSetError::Malformed);
                    }
                    entry.proof = Some(entry.declaration.clone());
                }
                if entry.proof.is_none() && validation.is_defn(&entry.declaration) == Some(true) {
                    // Unfolding has no theorem phase, including definitions
                    // whose export snapshot is unsupported or exhausted.
                    entry.post = true;
                } else {
                    suppress_converse(&entry, directions, suppressed);
                }
                let slot = (entry.declaration.clone(), entry.reverse, entry.post);
                entry.order = first_position(positions, slot, order);
                changes(&entry.declaration);
                // This remains the ordinary source-origin slot. A later
                // imported auxiliary group must replace it.
                let slot = (entry.declaration.clone(), entry.post);
                let group = RuleGroup {
                    is_auxiliary: false,
                    rules: vec![entry],
                };
                active.insert(slot, Arc::new(group));
            }
            JournalEntry::Erase(declaration) => {
                if !validation.contains(&declaration) {
                    return Err(SimpSetError::UnknownDeclaration(declaration));
                }
                let mut pending = vec![declaration];
                let mut seen = std::collections::BTreeSet::new();
                while let Some(name) = pending.pop() {
                    // Counted upwards so that an empty replay needs no budget of its own.
                    *erase_work += 1;
                    if *erase_work > MAX_JOURNAL_BYTES {
                        return Err(SimpSetError::Limit);
                    }
                    if !seen.insert(name.clone()) {
                        continue;
                    }
                    if !erased.contains(&name) {
                        Arc::make_mut(erased).insert(name.clone());
                    }
                    for flag in [false, true] {
                        directions.remove(&(name.clone(), flag));
                        active.remove(&(name.clone(), flag));
                    }
                    changes(&name);
                    if let Some(theorems) = unfold_theorems.get(&name) {
                        pending.extend(theorems.iter().cloned());
                    }
                }
            }
            JournalEntry::UnfoldTheorems {
                declaration,
                theorems,
            } => {
                imports::validate_unfold_theorems(validation, &declaration, &theorems)?;
                // Like the pin, keep the association after erasure. Re-adding
                // an equation origin must still be erased by the definition.
                unfold_theorems.insert(declaration, theorems.into());
            }
            JournalEntry::Add { mut entry, .. } => {
                let proof = entry.proof.as_ref().ok_or(SimpSetError::Malformed)?;
                if !validation.contains(&entry.declaration) {
                    return Err(SimpSetError::UnknownDeclaration(entry.declaration));
                }
                imports::validate_proof(validation, proof)?;
                suppress_converse(&entry, directions, suppressed);
                // The pin compares simp entries by their proof and updates an
                // existing leaf slot in place. Erasure only hides that slot;
                // re-adding it at equal priority does not make a newer rule.
                let slot = (proof.clone(), entry.reverse, entry.post);
                entry.order = first_position(positions, slot, order);
                changes(&entry.declaration);
                // A persisted theorem group replaces a prior ordinary source
                // selection, but its auxiliary lemmas coexist with each other.
                let slot = (entry.declaration.clone(), entry.post);
                let before = active.get(&slot).filter(|group| group.is_auxiliary);
                let mut rules = before.map_or_else(Vec::new, |group| group.rules.clone());
                rules.retain(|known| known.proof != entry.proof);
                rules.push(entry);
                let group = RuleGroup {
                    is_auxiliary: true,
                    rules,
                };
                active.insert(slot, Arc::new(group));
            }
        }
        Ok(())
    }

    /// Whether `entry` is a rule in `env`. If it is none because a name of it is not visible, that
    /// name goes to `hidden`. Without imported metadata every row was validated against `env` or
    /// what it extends, so all its names are there.
    fn applies(&self, env: &Environment, entry: &SimpEntry, hidden: &mut Vec<Name>) -> bool {
        if env.has_imported_metadata_validation() {
            let mut names = std::iter::once(&entry.declaration).chain(&entry.proof);
            if let Some(name) = names.find(|name| !env.contains(name)) {
                hidden.push(name.clone());
                return false;
            }
        }
        self.suppressed.is_empty()
            || !self
                .suppressed
                .contains(&(entry.declaration.clone(), entry.reverse))
    }

    /// Whether some rule in `env` is registered for `declaration`.
    fn has_rule(&self, env: &Environment, declaration: &Name) -> bool {
        [false, true]
            .into_iter()
            .filter_map(|post| self.active.get(&(declaration.clone(), post)))
            .flat_map(|group| group.rules.iter())
            .any(|entry| self.applies(env, entry, &mut Vec::new()))
    }

    /// The rules visible in `env`, in their order of application.
    fn finish(&mut self, env: &Environment) -> SimpSelection {
        let sorted = match self.sorted.take() {
            Some(known) if known.changed.len() <= MOST_CHANGED_ORIGINS && known.holds_in(env) => {
                self.sorted_again(env, known)
            }
            _ => {
                let mut hidden = Vec::new();
                let applying = |entry: &&SimpEntry| self.applies(env, entry, &mut hidden);
                let mut rules: Vec<SimpEntry> = (self.active.values())
                    .flat_map(|group| group.rules.iter())
                    .filter(applying)
                    .cloned()
                    .collect();
                rules.sort_by(SimpEntry::applies_before);
                let origins = rules.iter().map(|rule| rule.declaration.clone()).collect();
                SortedRules {
                    rules: Arc::new(rules),
                    origins,
                    changed: Vec::new(),
                    anchor: env.has_imported_metadata_validation().then(|| env.clone()),
                    hidden: Arc::new(hidden.into_iter().collect()),
                }
            }
        };
        let selection = SimpSelection {
            rules: Arc::clone(&sorted.rules),
            erased: Arc::clone(&self.erased),
            suppressed: Arc::clone(&self.suppressed),
            origins: sorted.origins.clone(),
        };
        self.sorted = Some(sorted);
        selection
    }

    /// Take out the rules of the origins that may have changed and put in what they have now.
    fn sorted_again(&self, env: &Environment, known: SortedRules) -> SortedRules {
        if known.changed.is_empty() {
            return known;
        }
        let SortedRules {
            rules,
            mut origins,
            mut changed,
            anchor,
            mut hidden,
        } = known;
        let mut hidden_now = Vec::new();
        changed.sort_unstable_by(Name::quick_cmp);
        changed.dedup();
        let mut next = Vec::with_capacity(rules.len() + changed.len());
        if changed.iter().any(|origin| origins.contains(origin)) {
            let stays = |rule: &&SimpEntry| !changed.contains(&rule.declaration);
            next.extend(rules.iter().filter(stays).cloned());
        } else {
            next.extend_from_slice(&rules);
        }
        for origin in changed {
            let mut applies = false;
            for post in [false, true] {
                let group = self.active.get(&(origin.clone(), post));
                let rules = group.into_iter().flat_map(|group| group.rules.iter());
                for rule in rules {
                    if !self.applies(env, rule, &mut hidden_now) {
                        continue;
                    }
                    let at = next.partition_point(|known| known.applies_before(rule).is_lt());
                    next.insert(at, rule.clone());
                    applies = true;
                }
            }
            if applies {
                origins.insert(origin);
            } else {
                origins.remove(&origin);
            }
        }
        if !hidden_now.is_empty() {
            Arc::make_mut(&mut hidden).extend(hidden_now);
        }
        SortedRules {
            rules: Arc::new(next),
            origins,
            changed: Vec::new(),
            anchor: anchor.map(|_| env.clone()),
            hidden,
        }
    }
}

/// The place in the journal of the row that registered `slot` first.
fn first_position(
    positions: &mut OrdMap<(Name, bool, bool), usize>,
    slot: (Name, bool, bool),
    order: usize,
) -> usize {
    if let Some(first) = positions.get(&slot) {
        return *first;
    }
    positions.insert(slot, order);
    order
}

fn suppress_converse(
    entry: &SimpEntry,
    present: &mut OrdSet<(Name, bool)>,
    suppressed: &mut Arc<BTreeSet<(Name, bool)>>,
) {
    let converse = (entry.declaration.clone(), !entry.reverse);
    if present.remove(&converse) {
        Arc::make_mut(suppressed).insert(converse);
    }
    present.insert((entry.declaration.clone(), entry.reverse));
}

/// Add/update an already admitted rule, or erase it with `None`. The returned
/// environment owns the change; the caller's environment is never mutated.
pub fn update(
    env: &Environment,
    declaration: &Name,
    rule: Option<(u32, bool)>,
) -> Result<Environment, SimpSetError> {
    update_in_phase(
        env,
        declaration,
        rule.map(|(priority, reverse)| (priority, reverse, true)),
    )
}

/// Register a theorem before (`post = false`) or after simplifying its children.
/// Erasure removes both phases of an origin, as it does in the imported set.
pub fn update_in_phase(
    env: &Environment,
    declaration: &Name,
    rule: Option<(u32, bool, bool)>,
) -> Result<Environment, SimpSetError> {
    let registered = with_replay(env, |replay| {
        rule.is_none()
            && (replay.has_rule(env, declaration)
                || replay.unfold_theorems.contains_key(declaration))
    })?;
    if !env.contains(declaration) {
        return Err(SimpSetError::UnknownDeclaration(declaration.clone()));
    }
    if let Some((priority, reverse, post)) = rule {
        validate(env, declaration, reverse)?;
        // A repeat refreshes the persistent path/flags in the pin. Retain the
        // event even when its name, priority and orientation are unchanged.
        return append(
            env,
            export::snapshot_payload(env, declaration, priority, reverse, post)?,
        );
    }
    if !registered {
        return Ok(env.clone());
    }
    append(env, source_payload(declaration, None)?)
}

/// Compute the transitive erasure closure of `declaration` (itself plus any
/// registered unfold equation theorems), validating that `declaration` exists
/// in `env`. Used by nested lexical `attribute [-simp]` (`in` / `section` /
/// `namespace`) without mutating the persistent environment journal.
pub fn erase_closure(env: &Environment, declaration: &Name) -> Result<Vec<Name>, SimpSetError> {
    if !env.contains(declaration) {
        return Err(SimpSetError::UnknownDeclaration(declaration.clone()));
    }
    with_replay(env, |replay| {
        let mut pending = vec![declaration.clone()];
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        let mut work = MAX_JOURNAL_BYTES;
        while let Some(name) = pending.pop() {
            work = work.checked_sub(1).ok_or(SimpSetError::Limit)?;
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(theorems) = replay.unfold_theorems.get(&name) {
                let visible = theorems.iter().filter(|theorem| env.contains(theorem));
                pending.extend(visible.cloned());
            }
            out.push(name);
        }
        Ok(out)
    })?
}

/// Record a checked auxiliary proof (such as `<decl>._simp_1` for an `Iff` rule)
/// under its user declaration `origin`, retaining its registration-time export snapshot.
pub fn register_proof(
    env: &Environment,
    origin: &Name,
    proof: &Name,
    priority: u32,
) -> Result<Environment, SimpSetError> {
    register_proof_in_phase(env, origin, proof, priority, true)
}

/// Preserve the phase of a checked auxiliary proof as well as its erase origin.
pub fn register_proof_in_phase(
    env: &Environment,
    origin: &Name,
    proof: &Name,
    priority: u32,
    post: bool,
) -> Result<Environment, SimpSetError> {
    if !env.contains(origin) {
        return Err(SimpSetError::UnknownDeclaration(origin.clone()));
    }
    imports::validate_proof(env, proof)?;
    append(
        env,
        export::proof_snapshot_payload(env, origin, proof, priority, post)?,
    )
}

fn in_phase(payload: Vec<u8>, post: bool) -> Result<Vec<u8>, SimpSetError> {
    if post {
        return Ok(payload);
    }
    if payload.len().saturating_add(PHASE_MAGIC.len()) > MAX_BYTES {
        return Err(SimpSetError::Limit);
    }
    let mut phased = Vec::with_capacity(PHASE_MAGIC.len() + payload.len());
    phased.extend_from_slice(PHASE_MAGIC);
    phased.extend(payload);
    Ok(phased)
}

fn source_payload(declaration: &Name, rule: Option<(u32, bool)>) -> Result<Vec<u8>, SimpSetError> {
    let mut payload = if let Ok(parts) = super::components(declaration) {
        if parts.is_empty() {
            return Err(SimpSetError::Malformed);
        }
        let size = parts
            .iter()
            .try_fold(MAGIC.len() + 10, |n, s| n.checked_add(4 + s.len()))
            .ok_or(SimpSetError::Limit)?;
        if size > MAX_BYTES {
            return Err(SimpSetError::Limit);
        }
        let mut payload = MAGIC.to_vec();
        payload.push(u8::from(rule.is_none()));
        payload.extend((parts.len() as u32).to_le_bytes());
        for part in parts {
            payload.extend((part.len() as u32).to_le_bytes());
            payload.extend(part.as_bytes());
        }
        payload
    } else {
        let mut payload = STRUCTURAL_MAGIC.to_vec();
        payload.push(u8::from(rule.is_none()));
        crate::instances::write_name(declaration, &mut payload).map_err(|error| match error {
            crate::instances::InstanceRegistryError::Limit => SimpSetError::Limit,
            _ => SimpSetError::Malformed,
        })?;
        if payload.len().saturating_add(5) > MAX_BYTES {
            return Err(SimpSetError::Limit);
        }
        payload
    };
    let (priority, reverse) = rule.unwrap_or((0, false));
    payload.extend(priority.to_le_bytes());
    payload.push(u8::from(reverse));
    Ok(payload)
}

fn append(env: &Environment, payload: Vec<u8>) -> Result<Environment, SimpSetError> {
    let expected = descriptor();
    if payload.len() > MAX_BYTES {
        return Err(SimpSetError::Limit);
    }
    let (entries, bytes) = if let Some(state) = env.extension(&expected.name) {
        if state.descriptor != expected {
            return Err(SimpSetError::Malformed);
        }
        (
            state.len().checked_add(1).ok_or(SimpSetError::Limit)?,
            state
                .payload_bytes()
                .checked_add(payload.len() as u128)
                .ok_or(SimpSetError::Limit)?,
        )
    } else {
        (1, payload.len() as u128)
    };
    check_journal_capacity(entries, bytes)?;
    let env = if env.extension(&expected.name).is_none() {
        env.register_extension(expected.clone())
            .map_err(|_| SimpSetError::Malformed)?
    } else {
        env.clone()
    };
    env.push_extension_entry(&expected.name, payload)
        .map_err(|_| SimpSetError::Malformed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_syntax::tree::Syntax;

    fn child_mut<'a>(syntax: &'a mut Syntax, path: &[usize]) -> &'a mut Syntax {
        let mut syntax = syntax;
        for &index in path {
            let Syntax::Node { args, .. } = syntax else {
                panic!("test syntax path must name a node");
            };
            syntax = &mut args[index];
        }
        syntax
    }

    #[test]
    fn inline_metadata_requires_the_actual_attribute_shape_and_numeric_priority() {
        let parsed = fln_parse::parse_definition(
            "@[simp ← 900] theorem «x.y».{u} {A : Sort u} (x : A) : x = x := by rfl".as_bytes(),
        )
        .unwrap();
        assert_eq!(
            registration(parsed.syntax()).unwrap(),
            Some((Name::from_components(["x.y"]), 900, true, true))
        );
        let atom = |val: &str| Syntax::Atom {
            info: fln_syntax::source::SourceInfo::None,
            val: val.into(),
        };
        // The declaration's optional attrs / attributes / list / attrInstance
        // are real nested nodes. Near-matching names and ignored extras are not
        // registration requests, even when the declaration itself is valid.
        for (path, replacement) in [
            (&[0, 1, 0, 0][..], atom("@")),
            (&[0, 1, 0, 2][..], atom("}")),
            (&[0, 1, 0, 1, 0, 0, 0][..], atom("local")),
            (&[0, 1, 0, 1, 0, 1, 0][..], atom("unknown")),
            (&[0, 1, 0, 1, 0, 1, 1][..], atom("↓")),
            (&[0, 1, 0, 1, 0, 1, 2, 0][..], atom("->")),
            // The priority is the pin's `num` node itself (`numPrio` adds no node).
            (&[0, 1, 0, 1, 0, 1, 3, 0, 0][..], atom("4294967296")),
            (&[0, 1, 0, 1, 0, 1, 3, 0, 0][..], atom("-1")),
        ] {
            let mut syntax = parsed.syntax().clone();
            *child_mut(&mut syntax, path) = replacement;
            assert!(registration(&syntax).is_err(), "{path:?}");
        }
        let mut duplicate = parsed.syntax().clone();
        let Syntax::Node { args, .. } = child_mut(&mut duplicate, &[0, 1, 0, 1]) else {
            panic!("attribute list");
        };
        args.push(args[0].clone());
        assert!(registration(&duplicate).is_err());
    }

    #[test]
    fn unknown_and_corrupt_sets_fail_closed() {
        let env = Environment::new();
        assert!(read(&env).unwrap().is_empty());
        assert!(matches!(
            update(
                &env,
                &Name::from_components(["missing"]),
                Some((1000, false))
            ),
            Err(SimpSetError::UnknownDeclaration(_))
        ));
        for bytes in [vec![], MAGIC.to_vec(), b"FLNSIMP\x02".to_vec()] {
            let env = env
                .register_extension(descriptor())
                .unwrap()
                .push_extension_entry(&descriptor().name, bytes)
                .unwrap();
            assert_eq!(read(&env), Err(SimpSetError::Malformed));
        }
    }

    #[test]
    fn a_replay_read_ahead_serves_every_thread_that_adds_rows_to_it() {
        use fln_core::{expr::Expr, level::Level};
        use fln_env::constants::{ConstantVal, DefinitionVal, ReducibilityHints};

        fn on_a_new_thread<R: Send>(work: impl FnOnce() -> R + Send) -> R {
            std::thread::scope(|scope| scope.spawn(work).join().unwrap())
        }

        let names = ["a", "b"].map(|name| Name::from_components([name]));
        let mut env = Environment::new();
        for name in &names {
            env = env
                .add_decl(ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::one()),
                    },
                    value: Expr::sort(Level::zero()),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![name.clone()],
                }))
                .unwrap();
        }
        let row = |env: &Environment, name: &Name| {
            append(env, source_payload(name, Some((1000, false))).unwrap()).unwrap()
        };
        let imports = row(&env, &names[0]);
        let file = row(&imports, &names[1]);
        let expected = on_a_new_thread(|| read_with_erased(&file).unwrap());
        assert_eq!(expected.rules.len(), 2);

        let ahead = ReplayAhead::default();
        let of_imports = on_a_new_thread(|| ahead.read_with_erased(&imports).unwrap());
        assert_eq!(of_imports.rules.len(), 1);
        let journal = descriptor().name;
        let is_there = || ahead.prefix_of(&imports, &journal).is_some();
        // A journal that does not begin with those rows is read for itself.
        let another = row(&env, &names[1]);
        let expected_there = on_a_new_thread(|| read_with_erased(&another).unwrap());
        let found = on_a_new_thread(|| {
            ahead.hand_over()();
            read_with_erased(&another).unwrap()
        });
        assert_eq!(found, expected_there);
        for _ in 0..2 {
            let found = on_a_new_thread(|| {
                ahead.hand_over()();
                read_with_erased(&file).unwrap()
            });
            assert_eq!(found, expected);
            assert!(is_there());
        }
        // What cannot be read is not handed over.
        let ahead = ReplayAhead::default();
        let malformed = imports
            .push_extension_entry(&descriptor().name, MAGIC.to_vec())
            .unwrap();
        on_a_new_thread(|| ahead.read(&malformed));
        assert!(ahead.prefix_of(&malformed, &journal).is_none());
    }

    /// The sorted rules are used on in two worlds of the same imports, each of which hides others,
    /// until a hidden one is declared.
    #[test]
    fn rules_are_sorted_anew_only_where_a_hidden_one_appears() {
        use crate::journal_memo::testing::{anew, exposed};
        use fln_core::{expr::Expr, level::Level};
        use fln_env::constants::{ConstantVal, DefinitionVal, ReducibilityHints};

        let name = |at: usize| Name::from_components([format!("def{at}").as_str()]);
        let declare = |env: &Environment, at: usize| {
            env.add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: name(at),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                value: Expr::sort(Level::zero()),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![name(at)],
            }))
            .unwrap()
        };
        let mut complete = Environment::new();
        for at in 0..12 {
            complete = declare(&complete, at);
        }
        for at in 0..12 {
            complete = update(&complete, &name(at), Some((1000, false))).unwrap();
        }
        let journals = [descriptor().name];
        let mut worlds = [2, 3].map(|hides| {
            exposed(&complete, &journals, |shown| {
                (0..12).any(|at| at % hides != 0 && *shown == name(at))
            })
        });
        let rules = |env: &Environment| read_with_erased(env).unwrap().rules;
        let mut before = worlds.each_ref().map(rules);
        assert_eq!(before.each_ref().map(|rules| rules.len()), [6, 8]);
        for at in 20..24 {
            for (world, before) in worlds.iter_mut().zip(&mut before) {
                *world = declare(world, at);
                assert!(Arc::ptr_eq(before, &rules(world)), "{at}");
                *world = update(world, &name(at), Some((100, false))).unwrap();
                let next = rules(world);
                assert_eq!(next.len(), before.len() + 1);
                assert_eq!(next, anew(|| rules(world)));
                *before = next;
            }
        }
        // A thread that is given what this one has replayed goes on with it.
        let given = hand_over();
        for (world, before) in worlds.iter().zip(&before) {
            assert!(!Arc::ptr_eq(before, &anew(|| rules(world))));
            let there = anew(|| {
                given();
                rules(world)
            });
            assert!(Arc::ptr_eq(before, &there));
        }
        for (world, before) in worlds.iter().zip(&before) {
            let world = declare(world, 0);
            let next = rules(&world);
            assert_eq!(next.len(), before.len() + 1);
            assert_eq!(next, anew(|| rules(&world)));
        }
    }

    #[test]
    fn structural_names_coexist_with_legacy_rows_and_erase_by_exact_identity() {
        use fln_core::{expr::Expr, level::Level};
        use fln_env::constants::{ConstantVal, DefinitionVal, ReducibilityHints};

        let source_name = Name::from_components(["_private", "Main", "0", "rule"]);
        let private_name = Name::str(
            Name::num(Name::from_components(["_private", "Main"]), 0),
            "rule",
        );
        let mut env = Environment::new();
        for name in [&source_name, &private_name] {
            env = env
                .add_decl(ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: name.clone(),
                        level_params: Vec::new(),
                        type_: Expr::sort(Level::one()),
                    },
                    value: Expr::sort(Level::zero()),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![name.clone()],
                }))
                .unwrap();
        }
        let legacy = append(
            &env,
            source_payload(&source_name, Some((500, false))).unwrap(),
        )
        .unwrap();
        let both = append(
            &legacy,
            source_payload(&private_name, Some((1000, false))).unwrap(),
        )
        .unwrap();
        let rows = read(&both).unwrap();
        assert_eq!(
            rows.iter().map(|row| &row.declaration).collect::<Vec<_>>(),
            [&private_name, &source_name]
        );
        let payloads: Vec<_> = both
            .extension(&descriptor().name)
            .unwrap()
            .entries()
            .map(|row| row.payload.clone())
            .collect();
        assert!(payloads[0].starts_with(MAGIC));
        assert!(payloads[1].starts_with(STRUCTURAL_MAGIC));
        assert_eq!(
            legacy
                .extension(&descriptor().name)
                .unwrap()
                .entries()
                .next()
                .unwrap()
                .payload,
            payloads[0]
        );
        let erased = update(&both, &private_name, None).unwrap();
        assert_eq!(read(&erased).unwrap(), read(&legacy).unwrap());
        assert_eq!(read(&both).unwrap(), rows);

        // A partial tagged name is a malformed registry, not a missing rule.
        let malformed = legacy
            .push_extension_entry(
                &descriptor().name,
                STRUCTURAL_MAGIC
                    .iter()
                    .copied()
                    .chain([0, 1, 0, 1, 0])
                    .collect::<Vec<_>>(),
            )
            .unwrap();
        assert_eq!(read(&malformed), Err(SimpSetError::Malformed));
    }
}
