//! Record initializers participate in the ordinary heap-based term parser.
//! Token leaves and the pinned structInst/structInstField wrappers are retained.
use super::*;

pub(super) struct RecordFrame {
    open: usize,
    rows: Vec<Syntax>,
    field: Option<Field>,
    colon: Option<usize>,
    ellipsis: Option<usize>,
    sources: Vec<Syntax>,
    source_mode: bool,
    with_token: Option<usize>,
    /// The column of the record's first field, where `sepByIndent`'s `withPosition` stands: a
    /// line starting at exactly that column ends the field before it (`checkColEq`).
    field_column: Option<usize>,
}
enum Field {
    Abbreviation(usize),
    Definition,
}
fn refuse(view: &SourceView, tokens: &[LexedToken], at: usize) -> NatDefinitionParseError {
    NatDefinitionParseError::OutsideSeedGrammar {
        at: original_position(view, tokens, at),
        expected: NatDefinitionExpectation::RecordField,
    }
}
fn symbol(tokens: &[LexedToken], at: usize, text: &str) -> bool {
    matches!(tokens.get(at).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == text)
}
fn frame(record: RecordFrame) -> BoundedTermFrame {
    BoundedTermFrame {
        record: Some(record),
        ascription: None,
        open: None,
        prefix: None,
        negation: None,
        application: Vec::new(),
        operands: Vec::new(),
        operators: Vec::new(),
        command_position: false,
        argument_floor: None,
    }
}
fn take_ellipsis(
    record: &mut RecordFrame,
    view: &SourceView,
    tokens: &[LexedToken],
    cursor: &mut usize,
    end: usize,
) -> Result<(), NatDefinitionParseError> {
    record.ellipsis = Some(*cursor);
    *cursor += 1;
    if *cursor < end && (symbol(tokens, *cursor, "}") || symbol(tokens, *cursor, ":")) {
        Ok(())
    } else {
        Err(refuse(view, tokens, *cursor))
    }
}
fn push_field(
    mut record: RecordFrame,
    frames: &mut Vec<BoundedTermFrame>,
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    cursor: &mut usize,
    end: usize,
) -> Result<(), NatDefinitionParseError> {
    if record.source_mode
        || (*cursor < end && (symbol(tokens, *cursor, "}") || symbol(tokens, *cursor, ":")))
    {
        frames.push(frame(record));
        return Ok(());
    }
    if *cursor < end && symbol(tokens, *cursor, "..") {
        take_ellipsis(&mut record, view, tokens, cursor, end)?;
        frames.push(frame(record));
        return Ok(());
    }
    let name = *cursor;
    if name >= end || !matches!(tokens[name].kind, TokenKind::Ident(_)) {
        return Err(refuse(view, tokens, name));
    }
    // `sepByIndent` checks each field against the first field's position (`checkColGe`), so a
    // later field left of it is no field: the pin expects `}` there, after a `,` too.
    let at = column(view, tokens, name);
    if record.field_column.is_some_and(|first| at < first) {
        return Err(refuse(view, tokens, name));
    }
    let floor = *record.field_column.get_or_insert(at);
    *cursor += 1;
    // A name alone on its line is an abbreviation too: the next line starts the next field.
    let line_ends = *cursor < end
        && view.normalized().line_of(tokens[*cursor].extent.start())
            > view.normalized().line_of(tokens[name].extent.end())
        && column(view, tokens, *cursor) <= column(view, tokens, name);
    if *cursor < end
        && (symbol(tokens, *cursor, ",")
            || symbol(tokens, *cursor, "}")
            || symbol(tokens, *cursor, ":")
            || symbol(tokens, *cursor, "..")
            || line_ends)
    {
        // A colon after a field abbreviation is the enclosing record's type,
        // as in `{ value : Box Nat }`.
        record.field = Some(Field::Abbreviation(name));
        if symbol(tokens, *cursor, "..") && !(line_ends && column(view, tokens, *cursor) == floor) {
            take_ellipsis(&mut record, view, tokens, cursor, end)?;
        }
        frames.push(frame(record));
    } else {
        let prefix = term_binders::Prefix::field(leaves, view, tokens, name, cursor, end)?;
        record.field = Some(Field::Definition);
        frames.push(frame(record));
        // The value's arguments start right of the first field (`checkColGt`).
        let mut value = term_binders::frame(frames, prefix);
        value.argument_floor = Some((floor, NatDefinitionExpectation::RecordField));
        frames.push(value);
    }
    Ok(())
}
/// Classify update openers in one pass. A field assignment ends the ambiguous
/// prefix, and nested parentheses/braces cannot lend their `with` to a parent.
pub(super) fn update_openers(
    tokens: &[LexedToken],
    range: std::ops::Range<usize>,
) -> std::collections::HashSet<usize> {
    let mut stack = Vec::new();
    let mut updates = std::collections::HashSet::new();
    for index in range {
        if let TokenKind::Symbol(s) = &tokens[index].kind {
            match crate::canonical_bracket(s.as_str()) {
                "{" | ".{" => stack.push((index, "}", true)),
                "(" => stack.push((index, ")", false)),
                "[" => stack.push((index, "]", false)),
                "⦃" => stack.push((index, "⦄", false)),
                "⟨" => stack.push((index, "⟩", false)),
                "}" | ")" | "]" | "⦄" | "⟩" => {
                    stack.pop();
                }
                ":=" => {
                    if let Some((_, _, eligible)) = stack.last_mut() {
                        *eligible = false;
                    }
                }
                "with" => {
                    if let Some(&(open, "}", true)) = stack.last() {
                        updates.insert(open);
                    }
                }
                _ => {}
            }
        }
    }
    updates
}

#[allow(clippy::too_many_arguments)]
pub(super) fn open(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    frames: &mut Vec<BoundedTermFrame>,
    open: usize,
    cursor: &mut usize,
    end: usize,
    source_mode: bool,
) -> Result<(), NatDefinitionParseError> {
    let record = RecordFrame {
        open,
        rows: Vec::new(),
        field: None,
        colon: None,
        ellipsis: None,
        sources: Vec::new(),
        source_mode,
        with_token: None,
        field_column: None,
    };
    push_field(record, frames, leaves, view, tokens, cursor, end)
}

pub(super) fn delimiter(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    frames: &mut Vec<BoundedTermFrame>,
    at: usize,
    cursor: &mut usize,
    end: usize,
) -> Result<(), NatDefinitionParseError> {
    let mut current = frames.pop().expect("record term frame");
    let mut record = current.record.take().expect("record delimiter");
    if record.source_mode {
        if !symbol(tokens, at, ",") && !symbol(tokens, at, "with") {
            return Err(refuse(view, tokens, at));
        }
        record.sources.push(finish_bounded_frame(
            view,
            tokens,
            current,
            DefinitionGrammar::Scalar,
            at,
        )?);
        if symbol(tokens, at, ",") {
            record.sources.push(leaves.leaf(at)?);
        } else {
            record.source_mode = false;
            record.with_token = Some(at);
        }
        push_field(record, frames, leaves, view, tokens, cursor, end)?;
        return Ok(());
    }
    if symbol(tokens, at, "with") {
        return Err(refuse(view, tokens, at));
    }
    let mut annotation = null_node(Vec::new());
    if record.colon.is_none() {
        finish_field(leaves, view, tokens, current, &mut record, at)?;
    } else if let Some(colon) = record.colon {
        if !symbol(tokens, at, "}") {
            return Err(refuse(view, tokens, at));
        }
        let type_ = finish_bounded_frame(view, tokens, current, DefinitionGrammar::Scalar, at)?;
        annotation = null_node(vec![leaves.leaf(colon)?, type_]);
    }
    if symbol(tokens, at, ",") {
        if record.rows.is_empty()
            || record
                .rows
                .last()
                .is_some_and(|s| matches!(s, Syntax::Atom { .. }))
        {
            return Err(refuse(view, tokens, at));
        }
        record.rows.push(leaves.leaf(at)?);
        push_field(record, frames, leaves, view, tokens, cursor, end)?;
    } else if symbol(tokens, at, ":") {
        record.colon = Some(at);
        frames.push(frame(record));
    } else {
        let open = record.open;
        let plain =
            record.with_token.is_none() && record.colon.is_none() && record.ellipsis.is_none();
        let term = Syntax::node(
            parser_kind(&["Term", "structInst"]),
            vec![
                leaves.leaf(open)?,
                match record.with_token {
                    Some(at) => null_node(vec![null_node(record.sources), leaves.leaf(at)?]),
                    None => null_node(Vec::new()),
                },
                Syntax::node(
                    parser_kind(&["Term", "structInstFields"]),
                    vec![null_node(record.rows)],
                ),
                Syntax::node(
                    parser_kind(&["Term", "optEllipsis"]),
                    vec![null_node(match record.ellipsis {
                        Some(at) => vec![leaves.leaf(at)?],
                        None => Vec::new(),
                    })],
                ),
                annotation,
                leaves.leaf(at)?,
            ],
        );
        let term = match collection_notation(leaves, plain, &term, open, at)? {
            // The pin keeps both readings: `longestMatchFn`'s `choice`, the notation (added after
            // the builtin structure instance) first.
            Some(notation) => Syntax::node(Name::from_components(["choice"]), vec![notation, term]),
            None => term,
        };
        frames
            .last_mut()
            .expect("record frame has a parent")
            .application
            .push((term, open));
    }
    Ok(())
}

/// `{}` and `{x, y}` read as Init's collection notations too (`syntax "{" "}" : term`, kind
/// `«term{}»`, and `syntax "{" term,+ "}" : term`, kind `«term{_}»`), when the entered grammar
/// has them: a structure instance with no source, no type and only abbreviated fields is the
/// same input.
fn collection_notation(
    leaves: &Leaves,
    plain: bool,
    structure: &Syntax,
    open: usize,
    close: usize,
) -> Result<Option<Syntax>, NatDefinitionParseError> {
    if !plain {
        return Ok(None);
    }
    let Syntax::Node { args, .. } = structure else {
        return Ok(None);
    };
    let [_, _, Syntax::Node { args: fields, .. }, ..] = args.as_slice() else {
        return Ok(None);
    };
    let rows = match fields.as_slice() {
        [Syntax::Node { args: rows, .. }] => rows,
        _ => return Ok(None),
    };
    // Fields separated by commas are the notation's elements; separated by line breaks (the
    // structure instance's empty separators) they are one application, `{ f⏎ a⏎ b }` read by
    // `term,+` as `{f a b}`.
    if rows.len().is_multiple_of(2) && !rows.is_empty() {
        return Ok(None);
    }
    let breaks = rows
        .iter()
        .skip(1)
        .step_by(2)
        .filter(|separator| matches!(separator, Syntax::Node { args, .. } if args.is_empty()))
        .count();
    let mut elements = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        if index % 2 == 1 && breaks > 0 {
            if !matches!(row, Syntax::Node { args, .. } if args.is_empty()) {
                return Ok(None);
            }
            continue;
        }
        match row {
            Syntax::Atom { .. } => elements.push(row.clone()),
            // `structInstField (structInstLVal x []) []`: an abbreviated field, the bare name.
            Syntax::Node { kind, args, .. }
                if *kind == parser_kind(&["Term", "structInstField"])
                    && matches!(args.as_slice(), [Syntax::Node { args: value, .. }] | [_, Syntax::Node { args: value, .. }] if value.is_empty()) =>
            {
                let Some(Syntax::Node { args: lval, .. }) = args.first() else {
                    return Ok(None);
                };
                match lval.as_slice() {
                    [name @ Syntax::Ident { .. }, Syntax::Node { args: rest, .. }]
                        if rest.is_empty() =>
                    {
                        elements.push(name.clone());
                    }
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        }
    }
    if breaks > 0 {
        let head = elements.remove(0);
        elements = vec![Syntax::node(
            parser_kind(&["Term", "app"]),
            vec![head, null_node(std::mem::take(&mut elements))],
        )];
    }
    let (kind, children) = if elements.is_empty() {
        ("term{}", vec![leaves.leaf(open)?, leaves.leaf(close)?])
    } else {
        (
            "term{_}",
            vec![leaves.leaf(open)?, null_node(elements), leaves.leaf(close)?],
        )
    };
    let kind = Name::from_components([kind]);
    if !crate::extensions::is_active_kind(&kind) {
        return Ok(None);
    }
    Ok(Some(Syntax::node(kind, children)))
}

/// The field (or bare frame) that `current` holds, into `record.rows`.
fn finish_field(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    current: BoundedTermFrame,
    record: &mut RecordFrame,
    at: usize,
) -> Result<(), NatDefinitionParseError> {
    if let Some(field) = record.field.take() {
        let syntax = match field {
            Field::Definition => {
                let field =
                    finish_bounded_frame(view, tokens, current, DefinitionGrammar::Scalar, at)?;
                if field.kind() != Some(&parser_kind(&["Term", "structInstField"])) {
                    return Err(refuse(view, tokens, at));
                }
                field
            }
            Field::Abbreviation(name) => {
                if !current.application.is_empty()
                    || !current.operands.is_empty()
                    || !current.operators.is_empty()
                {
                    return Err(refuse(view, tokens, at));
                }
                Syntax::node(
                    parser_kind(&["Term", "structInstField"]),
                    vec![
                        Syntax::node(
                            parser_kind(&["Term", "structInstLVal"]),
                            vec![leaves.leaf(name)?, null_node(Vec::new())],
                        ),
                        null_node(Vec::new()),
                    ],
                )
            }
        };
        record.rows.push(syntax);
    } else if !current.application.is_empty()
        || !current.operands.is_empty()
        || !current.operators.is_empty()
    {
        return Err(refuse(view, tokens, at));
    }
    Ok(())
}

/// Whether the token at `at` begins a line at the column of the innermost record's first field,
/// with no bracket opened inside the current field: `structInstFields` is `sepByIndent …
/// (allowTrailingSep := true)`, whose line-break separator is `checkColEq >>
/// checkLinebreakBefore >> pushNone`, so such a line break separates fields as `,` does, and
/// before a closing `}` at that column it is a trailing separator (a `}` further left has none).
#[inline(never)]
pub(super) fn layout(
    view: &SourceView,
    tokens: &[LexedToken],
    frames: &[BoundedTermFrame],
    at: usize,
) -> bool {
    let Some(innermost) = frames.iter().rposition(|frame| frame.record.is_some()) else {
        return false;
    };
    let record = frames[innermost].record.as_ref().expect("a record frame");
    let Some(field_column) = record.field_column else {
        return false;
    };
    !record.source_mode
        && record.colon.is_none()
        && record.field.is_some()
        && frames[innermost + 1..]
            .iter()
            .all(|frame| frame.open.is_none() && frame.record.is_none())
        && at > 0
        && view.normalized().line_of(tokens[at].extent.start())
            > view.normalized().line_of(tokens[at - 1].extent.end())
        && (column(view, tokens, at) == field_column
            || (symbol(tokens, at, "..") && column(view, tokens, at) < field_column))
}

/// A line break that [`layout`] found: the field ends, an empty separator follows it, and the
/// token at `at` either closes the record (left to the `}` delimiter) or starts the next field.
/// Returns where the driver resumes.
#[inline(never)]
pub(super) fn line_break(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    frames: &mut Vec<BoundedTermFrame>,
    at: usize,
    end: usize,
) -> Result<usize, NatDefinitionParseError> {
    let mut current = frames.pop().expect("record term frame");
    let mut record = current.record.take().expect("record line break");
    finish_field(leaves, view, tokens, current, &mut record, at)?;
    // An outdented `..` follows the field list without a line-break separator.
    if record.field_column == Some(column(view, tokens, at)) {
        record.rows.push(null_node(Vec::new()));
    }
    let mut cursor = at;
    if symbol(tokens, at, "}") {
        frames.push(frame(record));
    } else {
        push_field(record, frames, leaves, view, tokens, &mut cursor, end)?;
    }
    Ok(cursor)
}

pub(super) fn column(view: &SourceView, tokens: &[LexedToken], at: usize) -> usize {
    view.normalized()
        .position_of(tokens[at].extent.start())
        .expect("token position")
        .scalar_column
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn literal_syntax_preserves_all_source_leaves() {
        for text in [
            // The second field is aligned with the first: left of it the pin expects `}`.
            "-- comment\r\ndef x : Point := { y := 2, -- between\r\n                   x := 1, }\r\n",
            "def x := { inner := { value := 3 : Box Nat } : Outer }",
            "def x := ({ value := 7 } : Box Nat)",
            "def x (value : Nat) : Box Nat := { value }",
            "def x : Proof := { proof := by rfl, value := 1 }",
            "def x := ({ value := 7 } : Box Nat).value",
            "def x := (make 3).inner.value -- projection\r\n",
            "def x (p : Point) : Nat := p.chaînes",
            "def x : Printer := { reprPrec _ _ := \"text\" }",
            "def x : Methods := { f (x y : Nat) : Nat := x + y, identity {A : Type} (x : A) : A := x }",
            "def x : Selector := { select {A : Type} [d : Chosen A] : A := @Chosen.value A d }",
            "def x : Factory := { make (x : Nat) : Box := { value := x } }",
            "def x (value : Nat) := { value : Box Nat }",
            "def x := { prior with f x _ := x, g (n : Nat) := n + 1 }",
            "def x := { .. : Point }",
            "def x (value : Nat) := { value .. : Box Nat }",
            "def x := { value := 7, .. : Box Nat }",
            "def x := { prior with value := 7, .. }",
            "def x := {\n    value := 7\n  .. : Box Nat }",
        ] {
            let parsed = parse_definition(text.as_bytes()).unwrap();
            assert_eq!(parsed.reconstruct_original(), text.as_bytes());
            assert_eq!(
                parsed.reconstruct_normalized().unwrap(),
                text.replace("\r\n", "\n").as_bytes()
            );
            assert!(parse_nat_definition(text.as_bytes()).is_err());
        }
    }

    #[test]
    fn nested_field_methods_keep_annotations_and_bodies_on_heap_frames() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let text = format!(
                    "def nested := {}0{}",
                    "{ make (x : Nat) := ".repeat(6000),
                    " }".repeat(6000)
                );
                let parsed = parse_definition(text.as_bytes()).unwrap();
                assert_eq!(parsed.reconstruct_original(), text.as_bytes());
                assert_eq!(parsed.reconstruct_normalized().unwrap(), text.as_bytes());
            })
            .unwrap()
            .join()
            .unwrap();
    }
    #[test]
    fn update_sources_roundtrip_without_recursive_lookahead() {
        for text in [
            "def p := { q with x := 1 }",
            "def p : XYZ := { q, r with x := 1, }",
            "def p := { (make 3) with }",
            "def p := { { q with x := 1 } with y := 2 }",
            "def p := { q with inner := { r with y := 2 } : Outer }",
        ] {
            let parsed = parse_definition(text.as_bytes()).unwrap();
            assert_eq!(parsed.reconstruct_original(), text.as_bytes());
            assert_eq!(parsed.reconstruct_normalized().unwrap(), text.as_bytes());
        }
    }
    #[test]
    fn deeply_nested_updates_use_one_classification_pass() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let text = format!(
                    "def nested := {}p{}",
                    "{ ".repeat(6000),
                    " with }".repeat(6000)
                );
                let parsed = parse_definition(text.as_bytes()).unwrap();
                assert_eq!(parsed.reconstruct_normalized().unwrap(), text.as_bytes());
            })
            .unwrap()
            .join()
            .unwrap();
    }
    #[test]
    fn malformed_delimiters_are_refused_without_panics() {
        for text in [
            "def x : Box Nat := { value := 3)",
            "def x : Box Nat := { value := 3",
            "def x : Box Nat := {,}",
            "def x : Box Nat := { value := }",
            "def x := { value := 1 : Box Nat : Box Nat }",
            "def x := (1 : Nat : Nat)",
            "def x : Box Nat := { value := 1,, }",
            "def x := { .., value := 3 : Box Nat }",
            "def x := { value := 3, .. .. : Box Nat }",
        ] {
            assert!(
                parse_definition(text.as_bytes()).is_err(),
                "accepted {text}"
            );
        }
        // Under Lean 4 v4.32.0 with implicit `Init`, `{ value other }` parses via `«term{_}»`
        // (set singleton notation of application `value other`); elaboration rejects it for `Box Nat`.
        assert!(parse_definition(b"def x : Box Nat := { value other }").is_ok());
    }
    #[test]
    fn deeply_nested_literals_and_ascriptions_use_heap_frames() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                for (open, close) in [("{ value := ", " }"), ("(", " : Nat)")] {
                    let text =
                        format!("def nested := {}0{}", open.repeat(6000), close.repeat(6000));
                    let parsed = parse_definition(text.as_bytes()).unwrap();
                    assert_eq!(parsed.reconstruct_normalized().unwrap(), text.as_bytes());
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
