//! Whole repetition captures, not iteration of an arbitrary MacroM expression.
//!
//! The pinned Quotation.getHeadInfo binds a sole suffix splice unconditionally
//! as an Option, TSyntaxArray or TSepArray. In particular, the annotation on
//! `$xs:num,*` is NOT a per-element pattern test. Keep the original child array
//! (including separator source information) as the captured sequence.
use super::*;

#[cfg(test)]
mod slice_tests;

pub(in crate::extensions) const DUPLICATE_ITERATION_CAPTURE: &str =
    "a repeated capture in one bracketed template iteration";

#[derive(Clone, Copy)]
pub(in crate::extensions) struct Iteration<'a> {
    pub(in crate::extensions) body: &'a Syntax,
    pub(super) suffix_syntax: &'a Syntax,
    pub(super) kind: &'a Name,
    pub(super) suffix: &'a str,
}

/// Descriptor parsing retains the pin's dollar/bracket framing; native
/// templates use the compact body/suffix pair. An escaped scope belongs to
/// a later quotation stage and must never execute as a current iteration.
fn scope_parts(args: &[Syntax]) -> Result<(&Syntax, &Syntax), &'static str> {
    match args {
        [body, suffix @ Syntax::Atom { .. }] => Ok((body, suffix)),
        [
            Syntax::Atom { val: dollar, .. },
            escapes,
            Syntax::Atom { val: open, .. },
            body,
            Syntax::Atom { val: close, .. },
            suffix @ Syntax::Atom { .. },
        ] if dollar == "$" && open == "[" && close == "]" => {
            if !null_args(escapes).is_some_and(<[Syntax]>::is_empty) {
                return Err("an escaped bracketed repetition splice");
            }
            Ok((body, suffix))
        }
        _ => Err("a malformed bracketed repetition splice"),
    }
}

pub(in crate::extensions) fn iteration(
    syntax: &Syntax,
) -> Result<Option<Iteration<'_>>, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("antiquot_scope") {
        return Ok(None);
    }
    let (body, suffix_syntax) = scope_parts(args)?;
    let Syntax::Atom { val: suffix, .. } = suffix_syntax else {
        unreachable!("scope_parts requires a suffix atom")
    };
    let parent = kind.parent();
    let valid = if parent == Name::from_components(["sepBy"]) {
        suffix
            .strip_suffix('*')
            .is_some_and(|separator| !separator.is_empty())
    } else if parent == Name::from_components(["many"]) {
        suffix == "*"
    } else {
        parent == Name::from_components(["optional"]) && suffix == "?"
    };
    if !valid {
        return Err("an unsupported bracketed repetition splice");
    }
    Ok(Some(Iteration {
        body,
        suffix_syntax,
        kind,
        suffix,
    }))
}

pub(in super::super) struct Sequence<'a> {
    capture: &'a Syntax,
    suffix_node: &'a Syntax,
    kind: &'a Name,
    suffix: &'a str,
    elementwise: bool,
}

/// A sole suffix capture binds the whole sequence. Mixed and bracketed template
/// parts are constructed separately by the bounded quotation interpreter.
pub(in super::super) fn whole(syntax: &Syntax) -> Result<Option<Sequence<'_>>, &'static str> {
    let Some([suffix_node]) = null_args(syntax) else {
        return Ok(None);
    };
    suffix(suffix_node)
}

/// Interpret only direct children of a repetition's null node as splices.
pub(super) fn suffix(suffix_node: &Syntax) -> Result<Option<Sequence<'_>>, &'static str> {
    let Syntax::Node { kind, args, .. } = suffix_node else {
        return Ok(None);
    };
    let leaf = kind.leaf_view();
    let (capture, suffix, elementwise) = match leaf {
        LeafView::Str("antiquot_suffix_splice") => {
            let [capture, Syntax::Atom { val: suffix, .. }] = args.as_slice() else {
                return Err("a malformed repetition suffix splice");
            };
            (capture, suffix.as_str(), false)
        }
        LeafView::Str("antiquot_scope") => {
            let (body, suffix_syntax) = scope_parts(args)?;
            let Syntax::Atom { val: suffix, .. } = suffix_syntax else {
                unreachable!("scope_parts requires a suffix atom")
            };
            let Some([capture]) = null_args(body) else {
                return Ok(None);
            };
            if antiquotation_name(capture).is_none() {
                return Ok(None);
            }
            (capture, suffix.as_str(), true)
        }
        _ => return Ok(None),
    };
    let parent = kind.parent();
    let valid = if parent == Name::from_components(["sepBy"]) {
        suffix
            .strip_suffix('*')
            .is_some_and(|separator| !separator.is_empty())
    } else if parent == Name::from_components(["many"]) {
        suffix == "*"
    } else {
        parent == Name::from_components(["optional"]) && suffix == "?"
    };
    if !valid {
        return Err("an unsupported repetition suffix splice");
    }
    Ok(Some(Sequence {
        capture,
        suffix_node,
        kind,
        suffix,
        elementwise,
    }))
}

impl Iteration<'_> {
    pub(super) fn is_optional(&self) -> bool {
        self.kind.parent() == Name::from_components(["optional"])
    }

    pub(super) fn separator(&self) -> Option<&str> {
        (self.kind.parent() == Name::from_components(["sepBy"]))
            .then(|| &self.suffix[..self.suffix.len() - 1])
    }

    pub(super) fn values<'b>(
        &self,
        value: &'b Syntax,
        visited: &mut usize,
    ) -> Result<Vec<&'b Syntax>, &'static str> {
        let Some(items) = null_args(value) else {
            return Err("a bracketed repetition binding outside a sequence");
        };
        *visited = visited
            .checked_add(items.len() + 1)
            .ok_or("repetition work overflow")?;
        if *visited > MAX_TEMPLATE_NODES {
            return Err("quoted repetition past the node budget");
        }
        if self.is_optional() && items.len() > 1 {
            return Err("a bracketed optional binding with more than one element");
        }
        if self.separator().is_some() {
            // quoteSyntax maps TSepArray.getElems, which selects the even
            // positions without testing the original separator spelling.
            // The output quotation constructs its own separator atoms.
            Ok(items.iter().step_by(2).collect())
        } else {
            Ok(items.iter().collect())
        }
    }

    /// The pin's `getAntiquotationIds` puts every occurrence in a tuple pattern;
    /// a repeated name is an invalid binder, including under nested syntax.
    /// Inspect raw antiquotations during checking and compiled names on replay.
    pub(super) fn body_variables(
        &self,
        mut capture: impl FnMut(&Syntax) -> Option<Name>,
        visited: &mut usize,
    ) -> Result<BTreeSet<Name>, &'static str> {
        let mut pending = vec![self.body];
        let mut found = BTreeSet::new();
        while let Some(syntax) = pending.pop() {
            templates::charge(visited)?;
            if let Some(name) = capture(syntax) {
                if !found.insert(name) {
                    return Err(DUPLICATE_ITERATION_CAPTURE);
                }
                continue;
            }
            if let Syntax::Node { args, .. } = syntax {
                if args.len() > MAX_TEMPLATE_NODES.saturating_sub(*visited) {
                    return Err("a macro template past the node budget");
                }
                pending.extend(args.iter());
            }
        }
        if found.is_empty() {
            return Err("a bracketed template iteration without a bound capture");
        }
        Ok(found)
    }
}

pub(super) struct Slice<'a> {
    pub(super) prefix: &'a [Syntax],
    pub(super) fixed_suffix: &'a [Syntax],
    pub(super) sequence: Sequence<'a>,
}

/// One array capture between fixed prefix/suffix syntax. The pin's `slice p s`
/// rule fixes both ends without trying partitions. Stored capture paths still
/// describe the pattern; `resolve` translates suffix paths against each value.
pub(super) fn slice(syntax: &Syntax) -> Result<Option<Slice<'_>>, &'static str> {
    let Some(items) = null_args(syntax) else {
        return Ok(None);
    };
    if items.len() < 2 {
        return Ok(None);
    }
    let mut found = None;
    for (index, item) in items.iter().enumerate() {
        if let Some(sequence) = suffix(item)? {
            if found.is_some() {
                return Err("multiple repetition captures in one pattern sequence");
            }
            found = Some((index, sequence));
        }
    }
    let Some((index, sequence)) = found else {
        return Ok(None);
    };
    let prefix = &items[..index];
    let fixed_suffix = &items[index + 1..];
    let parent = sequence.kind.parent();
    if parent == Name::from_components(["sepBy"]) {
        // The separator preceding the slice belongs to the fixed prefix.
        // It is not an element of the TSepArray bound to the tail. An even
        // prefix length preserves element/separator parity after projection.
        let separator = &sequence.suffix[..sequence.suffix.len() - 1];
        if prefix.len() % 2 != 0
            || prefix
                .iter()
                .skip(1)
                .step_by(2)
                .any(|item| !matches!(item, Syntax::Atom { val, .. } if val == separator))
        {
            return Err("a separated repetition tail with malformed prefix framing");
        }
        if fixed_suffix
            .iter()
            .step_by(2)
            .any(|item| !matches!(item, Syntax::Atom { val, .. } if val == separator))
        {
            return Err("a separated repetition slice with malformed suffix framing");
        }
    } else if parent != Name::from_components(["many"]) {
        return Err("an optional capture mixed with fixed pattern syntax");
    }
    Ok(Some(Slice {
        prefix,
        fixed_suffix,
        sequence,
    }))
}

impl Slice<'_> {
    fn range(&self, len: usize) -> Option<std::ops::Range<usize>> {
        let end = len.checked_sub(self.fixed_suffix.len())?;
        (end >= self.prefix.len()).then_some(self.prefix.len()..end)
    }
}

/// Resolve a structural pattern path, translating every suffix offset against
/// the corresponding matched value. This also covers nested patterns inside a
/// suffix and keeps serialized paths independent of the number of arguments.
pub(super) fn resolve<'a>(
    pattern: Option<&Syntax>,
    args: &'a [Syntax],
    path: &[usize],
    visited: &mut usize,
) -> Result<std::borrow::Cow<'a, Syntax>, &'static str> {
    if path.len() > MAX_DESCR_DEPTH {
        return Err("a capture path past the depth budget");
    }
    templates::charge(visited)?;
    if path.is_empty() {
        return Err("an empty capture path");
    }
    let mut pattern = pattern;
    let mut value = None;
    let mut value_args = args;
    for (depth, index) in path.iter().enumerate() {
        templates::charge(visited)?;
        if depth != 0 {
            value_args = value.and_then(node_args).unwrap_or(&[]);
        }
        let mut actual = *index;
        let parent_pattern = pattern;
        if let Some(p) = pattern {
            let pattern_args = node_args(p).ok_or("a capture outside its pattern")?;
            if depth != 0 {
                // Scanning the same pattern for several suffix captures is
                // real work too. Keep all scans in the expansion's budget.
                for _ in pattern_args {
                    templates::charge(visited)?;
                }
                if let Some(slice) = slice(p)? {
                    let range = slice
                        .range(value_args.len())
                        .ok_or("a capture without fixed ends")?;
                    if *index == slice.prefix.len() {
                        return Err("a capture path into a repetition marker");
                    }
                    if *index > slice.prefix.len() {
                        let offset = *index - slice.prefix.len() - 1;
                        if offset >= slice.fixed_suffix.len() {
                            return Err("a capture beyond its pattern suffix");
                        }
                        actual = range.end + offset;
                    }
                }
            }
            pattern = Some(
                pattern_args
                    .get(*index)
                    .ok_or("a capture outside its pattern")?,
            );
        }
        value = value_args.get(actual);
        // Only ordinary quoted nodes use getArg's Missing default. Null
        // sequences, atomic wrappers and non-quotation rules stay structural.
        if value.is_none() && !parent_pattern.is_some_and(super::ordinary_pattern) {
            return Err("a capture without its matched child");
        }
    }
    match value {
        Some(value) => project_metered(pattern, value, visited),
        None if pattern.and_then(antiquotation_name).is_some() => {
            Ok(std::borrow::Cow::Owned(Syntax::Missing))
        }
        None if let Some(pattern) = pattern
            && let Some(sequence) = whole(pattern)?
            && sequence.is_array() =>
        {
            Ok(std::borrow::Cow::Owned(
                sequence.copy_value(&Syntax::Missing, visited)?,
            ))
        }
        None => Err("a missing child outside a scalar capture"),
    }
}

/// Match first, then extract the exact middle, including original source
/// leaves and hygiene. Account for projected subtrees before copying them.
fn project_metered<'a>(
    pattern: Option<&Syntax>,
    value: &'a Syntax,
    visited: &mut usize,
) -> Result<std::borrow::Cow<'a, Syntax>, &'static str> {
    if let Some(pattern) = pattern {
        for _ in node_args(pattern).unwrap_or(&[]) {
            templates::charge(visited)?;
        }
        if let Some(sequence) = whole(pattern)?
            && sequence.is_array()
            && null_args(value).is_none()
        {
            // A whole array binding is Syntax.getArgs, even for another
            // node kind or a non-node. Keep the internal array carrier null
            // so mapped uses see the same array as direct forwarding.
            return Ok(std::borrow::Cow::Owned(
                sequence.copy_value(value, visited)?,
            ));
        }
    }
    if let Some(pattern) = pattern
        && let Some(slice) = slice(pattern)?
    {
        let items = null_args(value).ok_or("a repetition slice outside its sequence")?;
        let range = slice
            .range(items.len())
            .ok_or("a repetition slice without its fixed ends")?;
        templates::charge(visited)?;
        let captured = items[range]
            .iter()
            .map(|item| templates::copy_capture(item, visited))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(std::borrow::Cow::Owned(null_node(captured)));
    }
    Ok(std::borrow::Cow::Borrowed(value))
}

#[cfg(test)]
fn project<'a>(
    pattern: Option<&Syntax>,
    value: &'a Syntax,
) -> Result<std::borrow::Cow<'a, Syntax>, &'static str> {
    project_metered(pattern, value, &mut 0)
}

impl Sequence<'_> {
    fn is_array(&self) -> bool {
        !self.elementwise
            && matches!(
                self.kind.parent().leaf_view(),
                LeafView::Str("many" | "sepBy")
            )
    }

    /// A plain whole array splice reads getArgs, not the carrier's kind or
    /// source information. Copy only its children, charging before allocation.
    pub(super) fn copy_value(
        &self,
        value: &Syntax,
        visited: &mut usize,
    ) -> Result<Syntax, &'static str> {
        if !self.is_array() {
            return templates::copy_capture(value, visited);
        }
        templates::charge(visited)?;
        let items = node_args(value).unwrap_or(&[]);
        if items.len() > MAX_TEMPLATE_NODES.saturating_sub(*visited) {
            return Err("a captured template value past the node budget");
        }
        let copied = items
            .iter()
            .map(|item| templates::copy_capture(item, visited))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(null_node(copied))
    }

    pub(in super::super) fn name(&self) -> Result<Name, &'static str> {
        if let Some(name) = antiquotation_name(self.capture) {
            return Ok(name);
        }
        // `$(xs)?` is necessary to separate the optional suffix from an
        // identifier ending in '?'. Do not execute other nested expressions.
        let Syntax::Node { kind, args, .. } = self.capture else {
            return Err("a repetition splice without an antiquotation");
        };
        let [_, escapes, nested, _] = args.as_slice() else {
            return Err("a malformed repetition capture");
        };
        if kind.leaf_view() != LeafView::Str("antiquot")
            || !null_args(escapes).is_some_and(<[Syntax]>::is_empty)
            || !kind_is(nested, &["antiquotNestedExpr"])
        {
            return Err("an unsupported repetition capture expression");
        }
        match node_args(nested) {
            Some([_, Syntax::Ident { val, .. }, _]) => Ok(val.clone()),
            _ => Err("an unsupported repetition capture expression"),
        }
    }

    /// Retain the pinned splice shape in the lossless template. Only its bound
    /// identifier changes. Pre-resolution can then leave the macro variable
    /// alone, and instantiation appends the capture at this sequence slot.
    pub(in super::super) fn template(&self) -> Result<Syntax, &'static str> {
        let variable = synthetic_ident(macro_variable(&self.name()?));
        let Syntax::Node {
            info: suffix_info,
            kind: suffix_kind,
            args: suffix_args,
        } = self.suffix_node
        else {
            return Err("a repetition suffix without syntax children");
        };
        if self.elementwise {
            let (body, suffix) = scope_parts(suffix_args)?;
            let Syntax::Node { info, kind, .. } = body else {
                return Err("a bracketed repetition without its body");
            };
            // Even a single mapped capture must remain an iteration:
            // sepBy maps getElems and rebuilds separators, whereas a plain
            // suffix splice forwards elemsAndSeps without changing them.
            return Ok(Syntax::Node {
                info: *suffix_info,
                kind: suffix_kind.clone(),
                args: vec![
                    Syntax::Node {
                        info: *info,
                        kind: kind.clone(),
                        args: vec![variable],
                    },
                    suffix.clone(),
                ],
            });
        }
        let Syntax::Node { info, kind, args } = self.capture else {
            return Err("a repetition capture without syntax children");
        };
        let [dollar, escapes, _, annotation] = args.as_slice() else {
            return Err("a malformed repetition capture");
        };
        let capture = Syntax::Node {
            info: *info,
            kind: kind.clone(),
            args: vec![
                dollar.clone(),
                escapes.clone(),
                variable,
                annotation.clone(),
            ],
        };
        Ok(Syntax::Node {
            info: *suffix_info,
            kind: suffix_kind.clone(),
            args: vec![capture, suffix_args[1].clone()],
        })
    }

    /// Plain many/sepBy suffixes bind getArgs unconditionally; their annotated
    /// element kind is not a pattern guard. Mapped and optional patterns keep
    /// their separate shape checks. Charge even wildcard/empty captures.
    pub(in super::super) fn accepts(
        &self,
        value: &Syntax,
        visited: &mut usize,
    ) -> Result<bool, &'static str> {
        let array = self.is_array();
        let items = if array {
            node_args(value).unwrap_or(&[])
        } else {
            let Some(items) = null_args(value) else {
                return Ok(false);
            };
            items
        };
        *visited = visited
            .checked_add(items.len() + 1)
            .ok_or("repetition work overflow")?;
        if *visited > MAX_TEMPLATE_NODES {
            return Err("quoted repetition past the node budget");
        }
        if array {
            return Ok(true);
        }
        let parent = self.kind.parent();
        if parent == Name::from_components(["optional"]) && items.len() > 1 {
            return Ok(false);
        }
        if parent == Name::from_components(["sepBy"]) {
            let separator = &self.suffix[..self.suffix.len() - 1];
            if items
                .iter()
                .skip(1)
                .step_by(2)
                .any(|item| !matches!(item, Syntax::Atom { val, .. } if val == separator))
            {
                return Ok(false);
            }
        }
        if self.elementwise {
            let values: Box<dyn Iterator<Item = &Syntax> + '_> =
                if parent == Name::from_components(["sepBy"]) {
                    Box::new(items.iter().step_by(2))
                } else {
                    Box::new(items.iter())
                };
            for value in values {
                templates::charge(visited)?;
                if !super::capture_kind_matches(self.capture, value, visited)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sequence(kind: &str, suffix: &str, variable: Syntax) -> Syntax {
        null_node(vec![Syntax::node(
            Name::from_components([kind, "antiquot_suffix_splice"]),
            vec![
                Syntax::node(
                    Name::from_components(["num", "antiquot"]),
                    vec![
                        Syntax::atom(SourceInfo::None, "$"),
                        null_node(vec![]),
                        variable,
                        null_node(vec![]),
                    ],
                ),
                Syntax::atom(SourceInfo::None, suffix),
            ],
        )])
    }

    #[test]
    fn framing_is_bounded_and_a_resource_stop_is_not_a_nonmatch() {
        let pattern = sequence("many", "*", synthetic_ident(Name::from_components(["xs"])));
        let capture = whole(&pattern).unwrap().unwrap();
        let value = null_node(vec![Syntax::Missing; MAX_TEMPLATE_NODES]);
        assert_eq!(
            capture.accepts(&value, &mut 0),
            Err("quoted repetition past the node budget")
        );
        let small = null_node(vec![Syntax::Missing]);
        let mut shared = MAX_TEMPLATE_NODES - 2;
        assert_eq!(capture.accepts(&small, &mut shared), Ok(true));
        assert_eq!(
            capture.accepts(&null_node(vec![]), &mut shared),
            Err("quoted repetition past the node budget")
        );
        let mut exhausted = usize::MAX;
        assert!(capture.accepts(&small, &mut exhausted).is_err());
    }

    #[test]
    fn optional_framing_and_unconditional_array_bindings_stay_distinct() {
        let name = synthetic_ident(Name::from_components(["xs"]));
        let opt = sequence("optional", "?", name.clone());
        assert!(
            !whole(&opt)
                .unwrap()
                .unwrap()
                .accepts(&null_node(vec![Syntax::Missing; 2]), &mut 0)
                .unwrap()
        );
        let sep = sequence("sepBy", ",*", name);
        let captured = whole(&sep).unwrap().unwrap();
        for trailing in [false, true] {
            let mut items = vec![
                Syntax::Missing,
                Syntax::atom(SourceInfo::None, ","),
                Syntax::Missing,
            ];
            if trailing {
                items.push(Syntax::atom(SourceInfo::None, ","));
            }
            assert!(captured.accepts(&null_node(items), &mut 0).unwrap());
        }
        assert!(
            captured
                .accepts(
                    &null_node(vec![Syntax::Missing, Syntax::atom(SourceInfo::None, ";")]),
                    &mut 0
                )
                .unwrap()
        );
        assert!(captured.accepts(&Syntax::Missing, &mut 0).unwrap());
        let values = vec![Syntax::Missing, Syntax::atom(SourceInfo::None, ";")];
        let other = Syntax::node(Name::from_components(["other"]), values.clone());
        assert!(captured.accepts(&other, &mut 0).unwrap());
        assert_eq!(captured.copy_value(&other, &mut 0), Ok(null_node(values)));
        assert_eq!(
            captured.copy_value(&Syntax::Missing, &mut 0),
            Ok(null_node(vec![]))
        );
        let oversized = Syntax::node(
            Name::from_components(["other"]),
            vec![Syntax::Missing; MAX_TEMPLATE_NODES],
        );
        assert!(captured.copy_value(&oversized, &mut 0).is_err());
    }

    #[test]
    fn lossless_scopes_normalize_without_activating_escaped_iterations() {
        let binding = synthetic_ident(Name::from_components(["xs"]));
        let plain = sequence("sepBy", ",*", binding);
        let capture = node_args(&null_args(&plain).unwrap()[0]).unwrap()[0].clone();
        let raw = |escapes| {
            Syntax::node(
                Name::from_components(["sepBy", "antiquot_scope"]),
                vec![
                    Syntax::atom(SourceInfo::None, "$"),
                    escapes,
                    Syntax::atom(SourceInfo::None, "["),
                    null_node(vec![capture.clone()]),
                    Syntax::atom(SourceInfo::None, "]"),
                    Syntax::atom(SourceInfo::None, ",*"),
                ],
            )
        };
        let scoped = raw(null_node(vec![]));
        let compiled = suffix(&scoped).unwrap().unwrap().template().unwrap();
        assert_eq!(node_args(&compiled).unwrap().len(), 2);
        assert!(suffix(&compiled).unwrap().is_none());
        let mapped = iteration(&compiled).unwrap().unwrap();
        assert!(
            matches!(null_args(mapped.body).unwrap(), [Syntax::Ident { val, .. }]
            if *val == macro_variable(&Name::from_components(["xs"])))
        );
        let escaped = raw(null_node(vec![Syntax::atom(SourceInfo::None, "$")]));
        assert!(iteration(&escaped).is_err());
        assert!(suffix(&escaped).is_err());
    }

    #[test]
    fn expression_captures_are_only_plain_identifiers_and_rebinding_is_lossless() {
        let xs = Name::from_components(["xs"]);
        let plain = sequence(
            "optional",
            "?",
            Syntax::node(
                Name::from_components(["antiquotNestedExpr"]),
                vec![
                    Syntax::atom(SourceInfo::None, "("),
                    synthetic_ident(xs.clone()),
                    Syntax::atom(SourceInfo::None, ")"),
                ],
            ),
        );
        let captured = whole(&plain).unwrap().unwrap();
        assert_eq!(captured.name(), Ok(xs.clone()));
        let rebound = null_node(vec![captured.template().unwrap()]);
        assert_eq!(
            whole(&rebound).unwrap().unwrap().name(),
            Ok(macro_variable(&xs))
        );
        let computation = sequence(
            "many",
            "*",
            Syntax::node(
                Name::from_components(["antiquotNestedExpr"]),
                vec![
                    Syntax::atom(SourceInfo::None, "("),
                    null_node(vec![synthetic_ident(xs)]),
                    Syntax::atom(SourceInfo::None, ")"),
                ],
            ),
        );
        assert!(whole(&computation).unwrap().unwrap().name().is_err());
        assert!(whole(&sequence("unknown", "*", Syntax::Missing)).is_err());
    }

    #[test]
    fn tail_projection_keeps_prefix_paths_separate_and_never_includes_the_head() {
        let head = Name::from_components(["head"]);
        let rest = Name::from_components(["rest"]);
        let suffix = sequence("many", "*", synthetic_ident(rest.clone()));
        let head_sequence = sequence("many", "*", synthetic_ident(head.clone()));
        let head_capture = node_args(&null_args(&head_sequence).unwrap()[0]).unwrap()[0].clone();
        let pattern = null_node(vec![
            head_capture.clone(),
            null_args(&suffix).unwrap()[0].clone(),
        ]);
        assert_eq!(
            variables(std::slice::from_ref(&pattern)).unwrap(),
            vec![
                (vec![0], macro_variable(&rest)),
                (vec![0, 0], macro_variable(&head)),
            ]
        );
        let head_value = synthetic_ident(Name::from_components(["first"]));
        let tail_value = synthetic_ident(Name::from_components(["remaining"]));
        let value = null_node(vec![head_value.clone(), tail_value.clone()]);
        let projected = project(Some(&pattern), &value).unwrap();
        assert_eq!(null_args(&projected).unwrap(), &[tail_value]);
        assert!(matches!(
            project(Some(&head_capture), &head_value).unwrap(),
            std::borrow::Cow::Borrowed(_)
        ));
        assert_eq!(
            project(Some(&pattern), &null_node(vec![head_value]))
                .unwrap()
                .as_ref(),
            &null_node(vec![])
        );
        assert!(project(Some(&pattern), &null_node(vec![])).is_err());
        assert!(project(Some(&pattern), &Syntax::Missing).is_err());
    }

    #[test]
    fn fixed_suffixes_bind_but_ambiguous_partitions_and_duplicate_variables_refuse() {
        let name = Name::from_components(["xs"]);
        let suffix = sequence("many", "*", synthetic_ident(name.clone()));
        let splice = null_args(&suffix).unwrap()[0].clone();
        assert!(variables(&[null_node(vec![splice.clone(), splice.clone()])]).is_err());
        let head = node_args(&splice).unwrap()[0].clone();
        assert!(variables(&[null_node(vec![head, splice.clone()])]).is_err());
        assert!(variables(&[null_node(vec![splice, Syntax::Missing])]).is_ok());
    }

    #[test]
    fn separated_tail_projection_consumes_the_prefix_separator_not_a_tail_element() {
        let suffix = sequence(
            "sepBy",
            ",*",
            synthetic_ident(Name::from_components(["xs"])),
        );
        let pattern = null_node(vec![
            Syntax::Missing,
            Syntax::atom(SourceInfo::None, ","),
            null_args(&suffix).unwrap()[0].clone(),
        ]);
        let capture = slice(&pattern).unwrap().unwrap();
        assert_eq!(capture.prefix.len(), 2);
        let a = synthetic_ident(Name::from_components(["a"]));
        let b = synthetic_ident(Name::from_components(["b"]));
        let value = null_node(vec![
            Syntax::Missing,
            Syntax::atom(SourceInfo::None, ","),
            a.clone(),
            Syntax::atom(SourceInfo::None, ","),
            b.clone(),
        ]);
        assert!(capture.sequence.accepts(&value, &mut 0).unwrap());
        assert_eq!(
            project(Some(&pattern), &value).unwrap().as_ref(),
            &null_node(vec![a, Syntax::atom(SourceInfo::None, ","), b])
        );
        let prefix_only = null_node(vec![Syntax::Missing, Syntax::atom(SourceInfo::None, ",")]);
        assert_eq!(
            project(Some(&pattern), &prefix_only).unwrap().as_ref(),
            &null_node(vec![])
        );
        assert!(project(Some(&pattern), &null_node(vec![Syntax::Missing])).is_err());
    }

    #[test]
    fn separated_tail_patterns_cannot_change_separator_or_element_parity() {
        let suffix = sequence(
            "sepBy",
            ",*",
            synthetic_ident(Name::from_components(["xs"])),
        );
        let splice = null_args(&suffix).unwrap()[0].clone();
        for pattern in [
            null_node(vec![Syntax::Missing, splice.clone()]),
            null_node(vec![
                Syntax::Missing,
                Syntax::atom(SourceInfo::None, ";"),
                splice,
            ]),
        ] {
            assert!(slice(&pattern).is_err());
            assert!(variables(&[pattern]).is_err());
        }
    }
}
