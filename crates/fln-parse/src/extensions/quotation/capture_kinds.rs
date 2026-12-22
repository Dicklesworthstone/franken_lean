//! Preserve the quotation variables' sequence types after their values become
//! untyped null syntax nodes. The pin binds Option, TSyntaxArray and TSepArray
//! separately (`Quotation.getHeadInfo`, `MacroArgUtil.expandMacroArg`).
//!
//! This interpreter handles arrays with unchanged separator framing. Other
//! array conversions are refused before registration, even for empty inputs.
use super::*;

pub(in crate::extensions) const INCOMPATIBLE_CAPTURE: &str =
    "a quotation splice with incompatible capture families";

pub(in crate::extensions) fn registration_error(reason: &str) -> bool {
    matches!(
        reason,
        INCOMPATIBLE_CAPTURE
            | repetition::DUPLICATE_ITERATION_CAPTURE
            | "an antiquotation of no macro variable"
            | "a quoted macro pattern past the node or depth budget"
            | "a macro template past the node budget"
            | "a captured template value past the node budget"
            | "macro template work overflow"
            | "a macro syntax construction with incompatible value types"
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::extensions) enum CaptureKind {
    Scalar,
    Token,
    Optional,
    Many,
    Separated(String),
}

fn charge(visited: &mut usize, depth: usize) -> Result<(), &'static str> {
    if depth > MAX_DESCR_DEPTH {
        return Err("a quoted macro pattern past the node or depth budget");
    }
    templates::charge(visited)
}

fn splice_kind(syntax: &Syntax) -> Result<CaptureKind, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Err(INCOMPATIBLE_CAPTURE);
    };
    // A pattern keeps the `$[` body `]` framing of its scope; a compiled template does not.
    let suffix = match repetition::iteration(syntax)? {
        Some(iteration) => iteration.suffix,
        None => {
            let [_, Syntax::Atom { val: suffix, .. }] = args.as_slice() else {
                return Err(INCOMPATIBLE_CAPTURE);
            };
            suffix.as_str()
        }
    };
    let parent = kind.parent();
    if parent == Name::from_components(["optional"]) && suffix == "?" {
        Ok(CaptureKind::Optional)
    } else if parent == Name::from_components(["many"]) && suffix == "*" {
        Ok(CaptureKind::Many)
    } else if parent == Name::from_components(["sepBy"]) {
        suffix
            .strip_suffix('*')
            .map(|separator| CaptureKind::Separated(separator.to_owned()))
            .ok_or(INCOMPATIBLE_CAPTURE)
    } else {
        Err(INCOMPATIBLE_CAPTURE)
    }
}

/// Check a compiled template. Bracketed captures retain a compact scope marker,
/// distinct from raw suffix forwarding, including on native journal replay.
fn validate(
    rhs: &Syntax,
    variables: &[(Vec<usize>, Name)],
    mut capture_kind: impl FnMut(&[usize], &mut usize) -> Result<CaptureKind, &'static str>,
) -> Result<(), &'static str> {
    let mut visited = 0;
    let mut paths = BTreeMap::new();
    for (path, name) in variables {
        charge(&mut visited, path.len())?;
        if paths.insert(name, path.as_slice()).is_some() {
            return Err(INCOMPATIBLE_CAPTURE);
        }
    }
    let mut pending = vec![(rhs, 0)];
    while let Some((syntax, depth)) = pending.pop() {
        charge(&mut visited, depth)?;
        if let Some(name) = quotation_raw_input(syntax)? {
            charge(&mut visited, depth + 1)?;
            let path = paths.get(name).ok_or(INCOMPATIBLE_CAPTURE)?;
            if !matches!(
                capture_kind(path, &mut visited)?,
                CaptureKind::Scalar | CaptureKind::Token
            ) {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            continue;
        }
        if let Some((name, body)) = quotation_reference(syntax)? {
            charge(&mut visited, depth + 1)?;
            let path = paths.get(name).ok_or(INCOMPATIBLE_CAPTURE)?;
            if !matches!(
                capture_kind(path, &mut visited)?,
                CaptureKind::Scalar | CaptureKind::Token
            ) {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            pending.push((body, depth + 1));
            continue;
        }
        if let Some((_, name)) = token_antiquotation(syntax)? {
            let path = paths.get(name).ok_or(INCOMPATIBLE_CAPTURE)?;
            if capture_kind(path, &mut visited)? != CaptureKind::Token {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            continue;
        }
        if let Syntax::Ident { val, .. } = syntax
            && let Some(path) = paths.get(val)
            && capture_kind(path, &mut visited)? == CaptureKind::Token
        {
            // A raw Syntax captured by %$ is not a TSyntax term.
            return Err(INCOMPATIBLE_CAPTURE);
        }
        let Syntax::Node { kind, args, .. } = syntax else {
            continue;
        };
        if kind.leaf_view() == LeafView::Str("antiquot_suffix_splice") {
            let sequence = repetition::suffix(syntax)?.ok_or(INCOMPATIBLE_CAPTURE)?;
            let name = sequence.name()?;
            let path = paths.get(&name).ok_or(INCOMPATIBLE_CAPTURE)?;
            if capture_kind(path, &mut visited)? != splice_kind(syntax)? {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            continue;
        }
        if kind.leaf_view() == LeafView::Str("antiquot_scope") {
            let [body, _] = args.as_slice() else {
                return Err(INCOMPATIBLE_CAPTURE);
            };
            let expected = splice_kind(syntax)?;
            let mut captures = BTreeSet::new();
            let mut body_nodes = vec![(body, depth + 1)];
            while let Some((node, depth)) = body_nodes.pop() {
                charge(&mut visited, depth)?;
                if let Syntax::Ident { val, .. } = node
                    && let Some(path) = paths.get(val)
                {
                    if !captures.insert(val) {
                        return Err(repetition::DUPLICATE_ITERATION_CAPTURE);
                    }
                    if capture_kind(path, &mut visited)? != expected {
                        return Err(INCOMPATIBLE_CAPTURE);
                    }
                } else if let Syntax::Node { args, .. } = node {
                    if node.kind().is_some_and(|kind| {
                        matches!(
                            kind.leaf_view(),
                            LeafView::Str("antiquot_scope" | "antiquot_suffix_splice")
                        )
                    }) {
                        return Err(INCOMPATIBLE_CAPTURE);
                    }
                    if args.len() > MAX_TEMPLATE_NODES.saturating_sub(visited) {
                        return Err("a macro template past the node budget");
                    }
                    body_nodes.extend(args.iter().map(|child| (child, depth + 1)));
                }
            }
            if captures.is_empty() {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            continue;
        }
        if args.len() > MAX_TEMPLATE_NODES.saturating_sub(visited) {
            return Err("a macro template past the node budget");
        }
        pending.extend(args.iter().map(|child| (child, depth + 1)));
    }
    Ok(())
}

pub(in crate::extensions) fn item_kind(
    item: &StxItem,
    visited: &mut usize,
    depth: usize,
) -> Result<CaptureKind, &'static str> {
    charge(visited, depth)?;
    Ok(match item {
        StxItem::Atom(_) | StxItem::NonReserved(_) => CaptureKind::Token,
        StxItem::Postfix(suffix, _) => match suffix.as_str() {
            "?" => CaptureKind::Optional,
            "*" | "+" => CaptureKind::Many,
            ",*" | ",+" | ",*,?" | ",+,?" => CaptureKind::Separated(",".to_owned()),
            _ => CaptureKind::Scalar,
        },
        StxItem::SepBy {
            items, separator, ..
        } if items.len() == 1 => CaptureKind::Separated(separator.clone()),
        StxItem::Unary(name, items) => match simple(name).as_deref() {
            Some("optional") if items.len() == 1 => CaptureKind::Optional,
            Some("many" | "many1") if items.len() == 1 => CaptureKind::Many,
            Some("withPosition") if items.len() == 1 => {
                return item_kind(&items[0], visited, depth + 1);
            }
            _ => CaptureKind::Scalar,
        },
        _ => CaptureKind::Scalar,
    })
}

/// Retain MacroArgUtil's generated argument pattern when a direct macro binds
/// whole arrays or raw tokens. This is the pattern algebra of `macro_rules`, so native
/// journals carry the types without adding an independent, unchecked type map.
/// Unused generated binders are replaced by the pin's unconditional
/// `patternIgnore`. Unread alias kinds must not acquire a guessed syntax type.
pub(in crate::extensions) fn direct_pattern(
    file: &FileGrammar,
    arguments: &Syntax,
    variables: &[(Vec<usize>, Name)],
    items: &[StxItem],
    matched: bool,
) -> Result<Option<Vec<Syntax>>, &'static str> {
    let arguments = null_args(arguments).ok_or("macro arguments")?;
    if arguments.len() != items.len() {
        return Err("a macro argument pattern with inconsistent slots");
    }
    let mut visited = 0;
    let mut patterns = Vec::new();
    let mut needs_pattern = matched;
    for (argument, item) in arguments.iter().zip(items) {
        charge(&mut visited, 0)?;
        let Some([binder, _]) = node_args(argument) else {
            return Err("a macro argument");
        };
        let Some([binder, _]) = null_args(binder) else {
            patterns.push(Syntax::node(
                Name::from_components(["patternIgnore"]),
                Vec::new(),
            ));
            continue;
        };
        let Some((pattern, required)) =
            argument_pattern(file, item, binder, &mut visited, 0, matched)?
        else {
            return Ok(None);
        };
        needs_pattern |= required;
        patterns.push(pattern);
    }
    if !needs_pattern {
        return Ok(None);
    }
    if super::variables(&patterns)? != variables {
        return Err("a macro argument pattern with inconsistent captures");
    }
    Ok(Some(patterns))
}

fn argument_pattern(
    file: &FileGrammar,
    item: &StxItem,
    binder: &Syntax,
    visited: &mut usize,
    depth: usize,
    matched: bool,
) -> Result<Option<(Syntax, bool)>, &'static str> {
    charge(visited, depth)?;
    if let StxItem::Unary(alias, items) = item
        && simple(alias).as_deref() == Some("withPosition")
        && let [item] = items.as_slice()
    {
        return argument_pattern(file, item, binder, visited, depth + 1, matched);
    }
    let family = item_kind(item, visited, depth)?;
    let (element, suffix) = match (&family, item) {
        (CaptureKind::Many, StxItem::Postfix(_, element)) => {
            (element.as_ref(), Some(("many", "*".to_owned())))
        }
        (CaptureKind::Many, StxItem::Unary(_, items)) => {
            (&items[0], Some(("many", "*".to_owned())))
        }
        (CaptureKind::Separated(separator), StxItem::Postfix(_, element)) => {
            (element.as_ref(), Some(("sepBy", format!("{separator}*"))))
        }
        (CaptureKind::Separated(separator), StxItem::SepBy { items, .. }) => {
            (&items[0], Some(("sepBy", format!("{separator}*"))))
        }
        (CaptureKind::Optional, StxItem::Postfix(_, element)) if matched => {
            (element.as_ref(), Some(("optional", "?".to_owned())))
        }
        (CaptureKind::Optional, StxItem::Unary(_, items)) if matched && items.len() == 1 => {
            (&items[0], Some(("optional", "?".to_owned())))
        }
        (CaptureKind::Optional, _) => return Ok(None),
        (CaptureKind::Token, StxItem::Atom(token) | StxItem::NonReserved(token)) => {
            // MacroArgUtil.expandMacroArg binds the entire keyword as raw
            // Syntax, preserving the spelling of the declaration's literal.
            for _ in 0..5 {
                charge(visited, depth + 1)?;
            }
            let pattern = Syntax::node(
                Name::from_components(["token_antiquot"]),
                vec![
                    Syntax::atom(SourceInfo::None, token),
                    Syntax::atom(SourceInfo::None, "%"),
                    Syntax::atom(SourceInfo::None, "$"),
                    binder.clone(),
                ],
            );
            return Ok(Some((pattern, true)));
        }
        (_, StxItem::Unicode(..)) => return Ok(None),
        (CaptureKind::Scalar, _) => (item, None),
        _ => return Ok(None),
    };
    let Some((mut kind, pseudo)) = argument_kind(file, element, visited, depth + 1)? else {
        return Ok(None);
    };
    if pseudo {
        kind = Name::str(kind, "pseudo");
    }
    for _ in 0..5 {
        charge(visited, depth + 1)?;
    }
    let capture = Syntax::node(
        Name::str(kind, "antiquot"),
        vec![
            Syntax::atom(SourceInfo::None, "$"),
            null_node(Vec::new()),
            binder.clone(),
            null_node(Vec::new()),
        ],
    );
    if let Some((family, suffix)) = suffix {
        for _ in 0..3 {
            charge(visited, depth + 1)?;
        }
        Ok(Some((
            null_node(vec![Syntax::node(
                Name::from_components([family, "antiquot_suffix_splice"]),
                vec![capture, Syntax::atom(SourceInfo::None, suffix)],
            )]),
            true,
        )))
    } else {
        Ok(Some((capture, false)))
    }
}

/// `MacroArgUtil.mkAntiquotNode` resolves one declared parser/category/alias.
/// Parentheses remove only zero-arity parser aliases around one remaining
/// operand. A compound parser, including `group` or a parenthesized repetition,
/// has the pin's anonymous pseudo kind; it is not its children's syntax kind.
fn argument_kind(
    file: &FileGrammar,
    item: &StxItem,
    visited: &mut usize,
    depth: usize,
) -> Result<Option<(Name, bool)>, &'static str> {
    charge(visited, depth)?;
    if let StxItem::Cat(name, _) = item {
        if file.categories.contains_key(name) {
            return Ok(Some((name.clone(), true)));
        }
        if let Some(declaration) = file.resolve_name_in(file.top(), name, |candidate| {
            file.abbreviations.contains_key(candidate)
        }) {
            return Ok(Some((declaration, false)));
        }
        return Ok(simple(name).and_then(|alias| {
            if alias == "tacticSeq" {
                return Some((crate::parser_kind(&["Tactic", "tacticSeq"]), false));
            }
            matches!(
                alias.as_str(),
                "ident" | "num" | "str" | "char" | "scientific" | "name"
            )
            .then(|| (Name::from_components([alias.as_str()]), false))
        }));
    }
    if let StxItem::Paren(items) = item {
        let mut selected = None;
        for item in items {
            charge(visited, depth + 1)?;
            let nullary = match item {
                StxItem::Cat(alias, _) | StxItem::Unary(alias, _) => {
                    file.abbreviation(alias).is_none()
                        && simple(alias)
                            .and_then(|alias| extension_census().aliases.get(&alias))
                            .is_some_and(|info| info.stack == Some(0))
                }
                _ => false,
            };
            if !nullary && selected.replace(item).is_some() {
                return Ok(Some((Name::anonymous(), true)));
            }
        }
        if let Some(item) = selected {
            return argument_kind(file, item, visited, depth + 1);
        }
    }
    Ok(Some((Name::anonymous(), true)))
}

pub(in crate::extensions) fn direct(
    rhs: &Syntax,
    variables: &[(Vec<usize>, Name)],
    items: &[StxItem],
) -> Result<(), &'static str> {
    validate(rhs, variables, |path, visited| {
        let [index] = path else {
            return Err(INCOMPATIBLE_CAPTURE);
        };
        item_kind(items.get(*index).ok_or(INCOMPATIBLE_CAPTURE)?, visited, 0)
    })
}

pub(in crate::extensions) fn pattern_kind(
    children: &[Syntax],
    path: &[usize],
    visited: &mut usize,
) -> Result<CaptureKind, &'static str> {
    let (first, rest) = path.split_first().ok_or(INCOMPATIBLE_CAPTURE)?;
    let mut pattern = children.get(*first).ok_or(INCOMPATIBLE_CAPTURE)?;
    charge(visited, path.len())?;
    for index in rest {
        charge(visited, path.len())?;
        pattern = node_args(pattern)
            .and_then(|args| args.get(*index))
            .ok_or(INCOMPATIBLE_CAPTURE)?;
    }
    if token_antiquotation(pattern)?.is_some() {
        return Ok(CaptureKind::Token);
    }
    let Some(items) = null_args(pattern) else {
        return Ok(CaptureKind::Scalar);
    };
    for _ in items {
        templates::charge(visited)?;
    }
    if repetition::whole(pattern)?.is_some() || repetition::slice(pattern)?.is_some() {
        for item in items {
            if repetition::suffix(item)?.is_some() {
                return splice_kind(item);
            }
        }
    }
    Ok(CaptureKind::Scalar)
}

pub(in crate::extensions) fn pattern(
    rhs: &Syntax,
    variables: &[(Vec<usize>, Name)],
    children: &[Syntax],
) -> Result<(), &'static str> {
    validate(rhs, variables, |path, visited| {
        pattern_kind(children, path, visited)
    })
}

/// Recover the output slots of a direct macro's persisted parser description.
/// `withPosition` preserves the typed argument; other wrappers bind scalar
/// syntax under MacroArgUtil, even when that syntax happens to be a null node.
fn descriptor_slots(
    descr: &Descr,
    slots: &mut Vec<CaptureKind>,
    visited: &mut usize,
    depth: usize,
) -> Result<(), &'static str> {
    charge(visited, depth)?;
    match descr {
        Descr::Symbol(_) | Descr::NonReservedSymbol(..) => slots.push(CaptureKind::Token),
        Descr::Binary(name, left, right) if simple(name).as_deref() == Some("andthen") => {
            descriptor_slots(left, slots, visited, depth + 1)?;
            descriptor_slots(right, slots, visited, depth + 1)?;
        }
        Descr::Binary(name, left, right) if simple(name).as_deref() == Some("orelse") => {
            let mut left_slots = Vec::new();
            let mut right_slots = Vec::new();
            descriptor_slots(left, &mut left_slots, visited, depth + 1)?;
            descriptor_slots(right, &mut right_slots, visited, depth + 1)?;
            if left_slots.len() != right_slots.len() {
                return Err(INCOMPATIBLE_CAPTURE);
            }
            slots.extend(std::iter::repeat_n(CaptureKind::Scalar, left_slots.len()));
        }
        Descr::Unary(name, body) if simple(name).as_deref() == Some("withPosition") => {
            descriptor_slots(body, slots, visited, depth + 1)?;
        }
        Descr::Unary(name, _) if simple(name).as_deref() == Some("optional") => {
            slots.push(CaptureKind::Optional);
        }
        Descr::Unary(name, _) if matches!(simple(name).as_deref(), Some("many" | "many1")) => {
            slots.push(CaptureKind::Many);
        }
        Descr::SepBy { separator, .. } => slots.push(CaptureKind::Separated(separator.clone())),
        Descr::Const(name) | Descr::Unary(name, _) | Descr::Binary(name, _, _) => {
            let alias = simple(name)
                .and_then(|name| extension_census().aliases.get(&name))
                .ok_or(INCOMPATIBLE_CAPTURE)?;
            match alias.stack {
                Some(count) if count <= MAX_TEMPLATE_NODES.saturating_sub(*visited) => {
                    for _ in 0..count {
                        templates::charge(visited)?;
                        slots.push(CaptureKind::Scalar);
                    }
                }
                Some(_) => return Err("a macro template past the node budget"),
                None => {
                    let start = slots.len();
                    match descr {
                        Descr::Unary(_, body) => {
                            descriptor_slots(body, slots, visited, depth + 1)?;
                        }
                        _ => return Err(INCOMPATIBLE_CAPTURE),
                    }
                    slots[start..].fill(CaptureKind::Scalar);
                }
            }
        }
        _ => slots.push(CaptureKind::Scalar),
    }
    Ok(())
}

pub(in crate::extensions) fn imported(
    rule: &NotationRule,
    descr: Option<&Descr>,
) -> Result<(), &'static str> {
    if let Some(pattern) = &rule.pattern {
        return self::pattern(
            &rule.rhs,
            &rule.variables,
            node_args(pattern).ok_or(INCOMPATIBLE_CAPTURE)?,
        );
    }
    let mut slots = None;
    validate(&rule.rhs, &rule.variables, |path, visited| {
        if slots.is_none() {
            let mut output = Vec::new();
            match descr.ok_or(INCOMPATIBLE_CAPTURE)? {
                Descr::Node { body, .. } => descriptor_slots(body, &mut output, visited, 0)?,
                Descr::TrailingNode { body, .. } => {
                    templates::charge(visited)?;
                    output.push(CaptureKind::Scalar);
                    descriptor_slots(body, &mut output, visited, 0)?;
                }
                _ => return Err(INCOMPATIBLE_CAPTURE),
            }
            slots = Some(output);
        }
        let [index] = path else {
            return Err(INCOMPATIBLE_CAPTURE);
        };
        templates::charge(visited)?;
        slots
            .as_ref()
            .and_then(|slots| slots.get(*index))
            .cloned()
            .ok_or(INCOMPATIBLE_CAPTURE)
    })
}

#[cfg(test)]
mod tests;
