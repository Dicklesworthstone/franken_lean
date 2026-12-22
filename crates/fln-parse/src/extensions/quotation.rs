//! Native matching of quoted syntax, before expansion of its arguments.
//!
//! Anchors: Lean/Elab/Quotation.lean (`getHeadInfo`) and Init/Prelude.lean
//! (`Syntax.matchesIdent`, `matchesLit`) at SUITE.lock's Reference. Names compare
//! modulo macro scopes; atoms are significant only inside the built-in literals.
//! This is a bounded quotation interpreter, not execution of arbitrary MacroM.
use super::*;

pub(super) mod capture_kinds;
pub(super) mod repetition;
pub(super) mod templates;

/// `Lean.Syntax.isEscapedAntiquot`: an extra dollar belongs to this
/// quotation, not to the future macro's capture. Validate the escape node
/// before any persisted template can use it as executable syntax.
fn escaped_antiquotation(syntax: &Syntax) -> Result<bool, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(false);
    };
    if kind.leaf_view() != LeafView::Str("antiquot") {
        return Ok(false);
    }
    let [Syntax::Atom { val, .. }, escapes, expression, annotation] = args.as_slice() else {
        return Err("a malformed escaped antiquotation");
    };
    let escapes = null_args(escapes).ok_or("a malformed escaped antiquotation")?;
    if escapes.len() > MAX_TEMPLATE_NODES {
        return Err("a macro template past the node budget");
    }
    if val != "$"
        || escapes
            .iter()
            .any(|escape| !matches!(escape, Syntax::Atom { val, .. } if val == "$"))
    {
        return Err("a malformed escaped antiquotation");
    }
    match expression {
        Syntax::Ident { .. } => {}
        Syntax::Atom { val, .. } if val == "_" => {}
        Syntax::Node { kind, args, .. }
            if *kind == Name::from_components(["antiquotNestedExpr"])
                && matches!(args.as_slice(),
                    [Syntax::Atom { val: open, .. }, _, Syntax::Atom { val: close, .. }]
                        if open == "(" && close == ")") => {}
        _ => return Err("a malformed escaped antiquotation expression"),
    }
    if !null_args(annotation).is_some_and(<[Syntax]>::is_empty)
        && !matches!(annotation, Syntax::Node { kind, args, .. }
            if *kind == Name::from_components(["antiquotName"])
                && matches!(args.as_slice(),
                    [Syntax::Atom { val: colon, .. }, Syntax::Atom { .. }] if colon == ":"))
    {
        return Err("a malformed escaped antiquotation annotation");
    }
    Ok(!escapes.is_empty())
}

/// The only executable child of an escaped antiquotation. Its validated
/// dollar list and annotation are literal framing; a nested expression may
/// still contain captures belonging to the current quotation.
fn escaped_capture_body(
    syntax: &Syntax,
) -> Result<(&Syntax, &'static [usize], usize), &'static str> {
    let Some([_, escapes, expression, annotation]) = node_args(syntax) else {
        return Err("a malformed escaped antiquotation");
    };
    // The caller already counted the outer node. Count every skipped dollar,
    // the dollar-list node, and the annotation's complete validated framing.
    let framing = null_args(escapes)
        .ok_or("a malformed escaped antiquotation")?
        .len()
        .checked_add(if null_args(annotation).is_some() {
            3
        } else {
            5
        })
        .ok_or("macro template work overflow")?;
    if kind_is(expression, &["antiquotNestedExpr"]) {
        let body = node_args(expression)
            .and_then(|args| args.get(1))
            .ok_or("a malformed escaped antiquotation expression")?;
        let framing = framing
            .checked_add(3)
            .ok_or("macro template work overflow")?;
        Ok((body, &[2, 1], framing))
    } else {
        Ok((expression, &[2], framing))
    }
}

pub(super) fn variables(children: &[Syntax]) -> Result<Vec<(Vec<usize>, Name)>, &'static str> {
    let mut tasks: Vec<_> = children
        .iter()
        .enumerate()
        .rev()
        .map(|(index, child)| (child, vec![index]))
        .collect();
    let mut variables = Vec::new();
    let mut bound = BTreeSet::new();
    let mut visited = 0_usize;
    while let Some((pattern, path)) = tasks.pop() {
        visited += 1;
        if visited > MAX_TEMPLATE_NODES || path.len() > MAX_DESCR_DEPTH {
            return Err("a quoted macro pattern past the node or depth budget");
        }
        if let Some(sequence) = repetition::whole(pattern)? {
            let name = sequence.name()?;
            if name != Name::from_components(["_"]) {
                let name = macro_variable(&name);
                if !bound.insert(name.clone()) {
                    return Err("a repeated quoted macro pattern variable");
                }
                variables.push((path, name));
            }
            continue;
        }
        if let Some(tail) = repetition::slice(pattern)? {
            let name = tail.sequence.name()?;
            if name != Name::from_components(["_"]) {
                let name = macro_variable(&name);
                if !bound.insert(name.clone()) {
                    return Err("a repeated quoted macro pattern variable");
                }
                variables.push((path.clone(), name));
            }
            for (offset, child) in tail.fixed_suffix.iter().enumerate().rev() {
                let mut child_path = path.clone();
                child_path.push(tail.prefix.len() + 1 + offset);
                tasks.push((child, child_path));
            }
            for (index, child) in tail.prefix.iter().enumerate().rev() {
                let mut child_path = path.clone();
                child_path.push(index);
                tasks.push((child, child_path));
            }
            continue;
        }
        if let Some(name) = token_antiquotation(pattern)?
            .map(|(_, name)| name.clone())
            .or_else(|| antiquotation_name(pattern))
        {
            if name == Name::from_components(["_"]) {
                continue;
            }
            let name = macro_variable(&name);
            if !bound.insert(name.clone()) {
                return Err("a repeated quoted macro pattern variable");
            }
            variables.push((path, name));
            continue;
        }
        if let Syntax::Node { kind, args, .. } = pattern {
            let leaf = components(kind).last().cloned().unwrap_or_default();
            if escaped_antiquotation(pattern)? {
                let (body, suffix, framing) = escaped_capture_body(pattern)?;
                visited = visited
                    .checked_add(framing)
                    .filter(|visited| *visited <= MAX_TEMPLATE_NODES)
                    .ok_or("a quoted macro pattern past the node or depth budget")?;
                let mut path = path;
                path.extend_from_slice(suffix);
                tasks.push((body, path));
                continue;
            }
            if leaf.contains("antiquot") {
                return Err("an unsupported splice or expression antiquotation in a macro pattern");
            }
            for (index, child) in args.iter().enumerate().rev() {
                let mut path = path.clone();
                path.push(index);
                tasks.push((child, path));
            }
        }
    }
    Ok(variables)
}

#[cfg(test)]
pub(super) fn matches(rule: &NotationRule, args: &[Syntax]) -> Result<bool, &'static str> {
    matches_with_budget(rule, args, &mut 0)
}

/// Ordinary quoted nodes use `isOfKind` and `getArg` at every depth. The pin
/// does not check their arity or keyword payloads. Atomic registration roots
/// wrap their whole operand, while null sequences require their exact arity.
pub(super) fn ordinary_pattern(pattern: &Syntax) -> bool {
    let Syntax::Node { kind, .. } = pattern else {
        return false;
    };
    *kind != Name::from_components(["null"]) && !atoms::is_kind(kind)
}

/// `Syntax.getKind` assigns atoms their complete spelling as a simple name;
/// it does not assign them a shared `atom` kind.
pub(super) fn syntax_is_of_kind(syntax: &Syntax, expected: &Name) -> bool {
    match syntax {
        Syntax::Node { kind, .. } => kind == expected,
        Syntax::Ident { .. } => *expected == Name::from_components(["ident"]),
        Syntax::Atom { val, .. } => *expected == Name::from_components([val.as_str()]),
        Syntax::Missing => *expected == Name::from_components(["missing"]),
    }
}

/// A mixed-dispatch registration may contain many source clauses. Keep their
/// work in one budget even when earlier clauses fail before walking a node.
pub(super) fn matches_with_budget(
    rule: &NotationRule,
    args: &[Syntax],
    visited: &mut usize,
) -> Result<bool, &'static str> {
    charge_match(visited)?;
    let Some(pattern) = &rule.pattern else {
        return Ok(true);
    };
    let Some(patterns) = node_args(pattern) else {
        return Err("a quoted macro pattern without a syntax node");
    };
    if !ordinary_pattern(pattern) && patterns.len() != args.len() {
        return Ok(false);
    }
    let missing = Syntax::Missing;
    if patterns.len() > MAX_TEMPLATE_NODES.saturating_sub(*visited) {
        return Err("quoted macro matching past the node budget");
    }
    let mut pending: Vec<_> = patterns
        .iter()
        .enumerate()
        .rev()
        .map(|(index, pattern)| (pattern, args.get(index).unwrap_or(&missing)))
        .collect();
    while let Some((pattern, value)) = pending.pop() {
        charge_match(visited)?;
        if let Some(sequence) = repetition::whole(pattern)? {
            if !sequence.accepts(value, visited)? {
                return Ok(false);
            }
            continue;
        }
        if let Some(tail) = repetition::slice(pattern)? {
            let Some(items) = null_args(value) else {
                return Ok(false);
            };
            if items.len() < tail.prefix.len() + tail.fixed_suffix.len()
                || !tail.sequence.accepts(value, visited)?
            {
                return Ok(false);
            }
            let suffix_start = items.len() - tail.fixed_suffix.len();
            pending.extend(tail.fixed_suffix.iter().zip(&items[suffix_start..]).rev());
            pending.extend(tail.prefix.iter().zip(items).rev());
            continue;
        }
        if token_antiquotation(pattern)?.is_some() {
            // Quotation.getHeadInfo binds the entire discriminant here.
            // As for literal keyword atoms there is no shape or spelling test.
            continue;
        }
        if antiquotation_name(pattern).is_some() {
            // The pin's getHeadInfo checks explicit concrete kinds, even for
            // anonymous captures. A category's pseudo kind (for example term)
            // is not an actual node kind and remains an unconditional capture.
            if !capture_kind_matches(pattern, value, visited)? {
                return Ok(false);
            }
            continue;
        }
        match pattern {
            // Quotation.getHeadInfo makes keyword atoms unconditional; they
            // do not even require the corresponding value to be an atom.
            Syntax::Atom { .. } => {}
            Syntax::Missing => {
                if !syntax_is_of_kind(value, &Name::from_components(["missing"])) {
                    return Ok(false);
                }
            }
            Syntax::Ident { val: expected, .. } => {
                if !matches!(value, Syntax::Ident { val, .. }
                    if expected.erase_macro_scopes() == val.erase_macro_scopes())
                {
                    return Ok(false);
                }
            }
            Syntax::Node { kind, args: pa, .. } => {
                if *kind == Name::from_components(["patternIgnore"]) {
                    continue;
                }
                if atoms::is_kind(kind) && *kind != Name::from_components(["ident"]) {
                    let Some(Syntax::Atom { val: expected, .. }) = pa.first() else {
                        return Err("a quoted literal without its atom");
                    };
                    // Syntax.matchesLit reads only argument zero, and still
                    // requires a real node rather than an atom of this kind.
                    if !matches!(value, Syntax::Node { kind: actual, args, .. }
                        if kind == actual && matches!(args.first(), Some(Syntax::Atom { val, .. }) if val == expected))
                    {
                        return Ok(false);
                    }
                    continue;
                }
                let va = node_args(value).unwrap_or(&[]);
                if *kind == Name::from_components(["null"]) {
                    // matchesNull uses isOfKind and getNumArgs. In the zero
                    // arity case even the atom "null" has the required shape.
                    if !syntax_is_of_kind(value, kind) || va.len() != pa.len() {
                        return Ok(false);
                    }
                } else if !syntax_is_of_kind(value, kind) {
                    return Ok(false);
                }
                if pa.len() > MAX_TEMPLATE_NODES.saturating_sub(*visited) {
                    return Err("quoted macro matching past the node budget");
                }
                if escaped_antiquotation(pattern)? {
                    // Match the literal antiquotation after consuming one
                    // escape, as Quotation.getHeadInfo does. Its expression
                    // remains ordinary quoted syntax; it is not a capture at
                    // this stage. Captures nested in that expression still are.
                    let pattern_escapes =
                        null_args(&pa[1]).ok_or("a malformed escaped antiquotation")?;
                    let Some(value_escapes) = va.get(1).and_then(null_args) else {
                        return Ok(false);
                    };
                    if pattern_escapes.len() - 1 != value_escapes.len() {
                        return Ok(false);
                    }
                    pending.extend(
                        pattern_escapes[..pattern_escapes.len() - 1]
                            .iter()
                            .zip(value_escapes)
                            .rev(),
                    );
                    pending.extend(
                        pa.iter()
                            .enumerate()
                            .rev()
                            .filter(|(index, _)| *index != 1)
                            .map(|(index, p)| (p, va.get(index).unwrap_or(&missing))),
                    );
                } else {
                    pending.extend(
                        pa.iter()
                            .enumerate()
                            .rev()
                            .map(|(index, p)| (p, va.get(index).unwrap_or(&missing))),
                    );
                }
            }
        }
    }
    Ok(true)
}

fn charge_match(visited: &mut usize) -> Result<(), &'static str> {
    *visited = visited
        .checked_add(1)
        .filter(|visited| *visited <= MAX_TEMPLATE_NODES)
        .ok_or("quoted macro matching past the node budget")?;
    Ok(())
}

fn capture_kind_matches(
    pattern: &Syntax,
    value: &Syntax,
    visited: &mut usize,
) -> Result<bool, &'static str> {
    let canonical =
        canonical_antiquotation(pattern).ok_or("a quoted capture without an antiquotation node")?;
    let Syntax::Node { args, .. } = canonical else {
        return Err("a quoted capture without an antiquotation node");
    };
    let [_, _, _, annotation] = args.as_slice() else {
        return Err("a quoted capture with malformed antiquotation children");
    };
    if null_args(annotation).is_some_and(<[Syntax]>::is_empty) {
        return Ok(true);
    }
    if !kind_is(annotation, &["antiquotName"]) {
        return Err("a quoted capture with a malformed kind annotation");
    }
    let alternatives = if kind_is(pattern, &["choice"]) {
        node_args(pattern).ok_or("a quoted capture without antiquotation alternatives")?
    } else {
        std::slice::from_ref(pattern)
    };
    let mut all_pseudo = true;
    let mut matched = false;
    for alternative in alternatives {
        charge_match(visited)?;
        let Syntax::Node { kind, .. } = alternative else {
            return Err("a quoted capture without an antiquotation node");
        };
        let mut expected = kind.parent();
        let pseudo = expected.leaf_view() == LeafView::Str("pseudo");
        all_pseudo &= pseudo;
        if pseudo {
            expected = expected.parent();
        }
        matched |= syntax_is_of_kind(value, &expected);
    }
    Ok(all_pseudo || matched)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn capture(kind: &[&str]) -> Syntax {
        Syntax::node(
            Name::str(Name::from_components(kind.iter().copied()), "antiquot"),
            vec![
                Syntax::atom(SourceInfo::None, "$"),
                null_node(Vec::new()),
                Syntax::atom(SourceInfo::None, "_"),
                Syntax::node(
                    Name::from_components(["antiquotName"]),
                    vec![
                        Syntax::atom(SourceInfo::None, ":"),
                        Syntax::atom(SourceInfo::None, "capture"),
                    ],
                ),
            ],
        )
    }

    #[test]
    fn anonymous_concrete_choices_test_every_kind_within_the_shared_budget() {
        let choice = Syntax::node(
            Name::from_components(["choice"]),
            vec![capture(&["num"]), capture(&["str"])],
        );
        for value in [
            Syntax::node(Name::from_components(["num"]), Vec::new()),
            Syntax::node(Name::from_components(["str"]), Vec::new()),
            Syntax::atom(SourceInfo::None, "str"),
        ] {
            assert!(capture_kind_matches(&choice, &value, &mut 0).unwrap());
        }
        assert!(!capture_kind_matches(&choice, &Syntax::Missing, &mut 0).unwrap());
        let mut visited = MAX_TEMPLATE_NODES - 1;
        assert_eq!(
            capture_kind_matches(
                &choice,
                &Syntax::atom(SourceInfo::None, "num"),
                &mut visited
            ),
            Err("quoted macro matching past the node budget")
        );
    }

    #[test]
    fn only_all_pseudo_kind_choices_are_unconditional() {
        let mixed = Syntax::node(
            Name::from_components(["choice"]),
            vec![capture(&["term", "pseudo"]), capture(&["num"])],
        );
        assert!(!capture_kind_matches(&mixed, &Syntax::Missing, &mut 0).unwrap());
        assert!(
            capture_kind_matches(&mixed, &Syntax::atom(SourceInfo::None, "term"), &mut 0).unwrap()
        );
        let pseudo = Syntax::node(
            Name::from_components(["choice"]),
            vec![capture(&["term", "pseudo"]), capture(&["tactic", "pseudo"])],
        );
        assert!(capture_kind_matches(&pseudo, &Syntax::Missing, &mut 0).unwrap());
    }
}
