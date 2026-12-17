//! List/cons patterns use the same constructor-pattern language as matching.
//! Delimiter pairing, cons association and nesting are planned without recursion.
use super::*;
use std::collections::HashMap;
use std::ops::Range;

fn symbol(tokens: &[LexedToken], at: usize, expected: &str) -> bool {
    matches!(tokens.get(at).map(|token| &token.kind), Some(TokenKind::Symbol(s)) if s == expected)
}
fn refusal(view: &SourceView, tokens: &[LexedToken], at: usize) -> NatDefinitionParseError {
    NatDefinitionParseError::OutsideSeedGrammar {
        at: original_position(view, tokens, at),
        expected: NatDefinitionExpectation::MatchAlternative,
    }
}

/// `Term.tuple`, `"(" [p "," [q "," …]] ")"`. Out of line, off the planner's heap loop frame
/// (small-stack bound).
#[inline(never)]
fn tuple(
    leaves: &Leaves,
    open: usize,
    close: usize,
    commas: &[usize],
    elements: Vec<Syntax>,
) -> Result<Syntax, NatDefinitionParseError> {
    let mut elements = elements.into_iter();
    let first = elements.next().expect("a tuple's first element");
    let mut rest = Vec::with_capacity(commas.len() * 2);
    for (index, element) in elements.enumerate() {
        if index > 0 {
            rest.push(leaves.leaf(commas[index])?);
        }
        rest.push(element);
    }
    Ok(Syntax::node(
        parser_kind(&["Term", "tuple"]),
        vec![
            hygienic_lparen(leaves.leaf(open)?),
            null_node(vec![first, leaves.leaf(commas[0])?, null_node(rest)]),
            leaves.leaf(close)?,
        ],
    ))
}

/// `Term.anonymousCtor`, `"⟨" [p "," …] "⟩"`, out of line as [`tuple`] is.
#[inline(never)]
fn anonymous(
    leaves: &Leaves,
    open: usize,
    close: usize,
    commas: &[usize],
    elements: Vec<Syntax>,
) -> Result<Syntax, NatDefinitionParseError> {
    let mut items = Vec::with_capacity(elements.len() * 2);
    for (index, element) in elements.into_iter().enumerate() {
        if index > 0 {
            items.push(leaves.leaf(commas[index - 1])?);
        }
        items.push(element);
    }
    Ok(Syntax::node(
        parser_kind(&["Term", "anonymousCtor"]),
        vec![leaves.leaf(open)?, null_node(items), leaves.leaf(close)?],
    ))
}

pub(crate) fn pattern(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    range: Range<usize>,
) -> Result<Syntax, NatDefinitionParseError> {
    enum Task {
        Parse(Range<usize>),
        Group(usize, usize),
        Named(usize, usize, Option<(usize, usize)>),
        /// `(p, q, …)` (`Term.tuple`) and `⟨p, …⟩` (`Term.anonymousCtor`): the brackets, the
        /// commas, and the number of elements.
        Tuple(usize, usize, Vec<usize>, usize),
        Anonymous(usize, usize, Vec<usize>, usize),
        Application(usize),
        Cons(usize, Vec<usize>),
        List(usize, usize, usize, Vec<usize>),
    }
    let mut pairs = HashMap::new();
    let mut opens = Vec::new();
    for at in range.clone() {
        if symbol(tokens, at, "(") || symbol(tokens, at, "[") || symbol(tokens, at, "⟨") {
            opens.push(at);
        } else if symbol(tokens, at, ")") || symbol(tokens, at, "]") || symbol(tokens, at, "⟩") {
            let open = opens.pop().ok_or_else(|| refusal(view, tokens, at))?;
            let close = if symbol(tokens, open, "(") {
                ")"
            } else if symbol(tokens, open, "[") {
                "]"
            } else {
                "⟩"
            };
            if !symbol(tokens, at, close) {
                return Err(refusal(view, tokens, at));
            }
            pairs.insert(open, at);
        }
    }
    // The elements between `open` and `close`, split at their own commas.
    let elements = |open: usize, close: usize| {
        let mut parts = Vec::new();
        let mut separators = Vec::new();
        let mut start = open + 1;
        let mut at = start;
        while at < close {
            if let Some(&end) = pairs.get(&at) {
                at = end + 1;
            } else if symbol(tokens, at, ",") {
                if start == at {
                    return Err(refusal(view, tokens, at));
                }
                parts.push(start..at);
                separators.push(at);
                start = at + 1;
                at += 1;
            } else {
                at += 1;
            }
        }
        // A list may end in a comma (`[a, b,]`, `sepBy … (allowTrailingSep := true)`).
        if start < close {
            parts.push(start..close);
        }
        Ok((parts, separators))
    };
    if !opens.is_empty() {
        return Err(refusal(view, tokens, range.end));
    }
    let mut tasks = vec![Task::Parse(range)];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Named(name, at, eq_name) => {
                let pattern = values.pop().expect("planned named collection pattern");
                let assumption = match eq_name {
                    Some((eq_ident, colon)) => {
                        null_node(vec![leaves.leaf(eq_ident)?, leaves.leaf(colon)?])
                    }
                    None => null_node(Vec::new()),
                };
                values.push(Syntax::node(
                    parser_kind(&["Term", "namedPattern"]),
                    vec![leaves.leaf(name)?, leaves.leaf(at)?, assumption, pattern],
                ));
            }
            Task::Tuple(open, close, commas, count) => {
                let elements = values.split_off(values.len() - count);
                values.push(tuple(leaves, open, close, &commas, elements)?);
            }
            Task::Anonymous(open, close, commas, count) => {
                let elements = values.split_off(values.len() - count);
                values.push(anonymous(leaves, open, close, &commas, elements)?);
            }
            Task::Group(open, close) => {
                let inner = values.pop().expect("planned collection pattern group");
                values.push(Syntax::node(
                    parser_kind(&["Term", "paren"]),
                    vec![
                        hygienic_lparen(leaves.leaf(open)?),
                        inner,
                        leaves.leaf(close)?,
                    ],
                ));
            }
            Task::Application(start) => {
                let arguments = values.split_off(start + 1);
                let head = values.pop().expect("planned collection constructor head");
                values.push(Syntax::node(
                    parser_kind(&["Term", "app"]),
                    vec![head, null_node(arguments)],
                ));
            }
            Task::Cons(start, operators) => {
                let mut parts = values.split_off(start);
                if parts.len() != operators.len() + 1 {
                    return Err(refusal(view, tokens, operators[0]));
                }
                let mut tail = parts.pop().expect("nonempty cons chain");
                for (head, operator) in parts.into_iter().zip(operators).rev() {
                    tail = Syntax::node(
                        Name::from_components(["term_::_"]),
                        vec![head, leaves.leaf(operator)?, tail],
                    );
                }
                values.push(tail);
            }
            Task::List(start, open, close, separators) => {
                // `[a, b]` is `Init.Data.List.Notation`'s syntax, in patterns as in terms.
                if !crate::extensions::declares_kind(&list_kind()) {
                    return Err(refusal(view, tokens, open));
                }
                let elements = values.split_off(start);
                let mut args = Vec::new();
                for (index, element) in elements.into_iter().enumerate() {
                    args.push(element);
                    if let Some(separator) = separators.get(index) {
                        args.push(leaves.leaf(*separator)?);
                    }
                }
                values.push(Syntax::node(
                    list_kind(),
                    vec![leaves.leaf(open)?, null_node(args), leaves.leaf(close)?],
                ));
            }
            Task::Parse(range) => {
                if range.is_empty() {
                    return Err(refusal(view, tokens, range.start));
                }
                // `x@p` binds one maximal-precedence pattern. In particular,
                // `x@p :: ps` names p, not the whole cons; grouping names the
                // whole list. Every alias and group stays on this heap planner.
                let touches = |left: usize, right: usize| {
                    right < range.end && tokens[left].extent.end() == tokens[right].extent.start()
                };
                if range.len() >= 3
                    && matches!(tokens[range.start].kind, TokenKind::Ident(_))
                    && symbol(tokens, range.start + 1, "@")
                    && touches(range.start, range.start + 1)
                {
                    let (eq_name, payload) = if range.start + 4 < range.end
                        && matches!(tokens[range.start + 2].kind, TokenKind::Ident(_))
                        && symbol(tokens, range.start + 3, ":")
                    {
                        (Some((range.start + 2, range.start + 3)), range.start + 4)
                    } else {
                        (None, range.start + 2)
                    };
                    if payload + 1 == range.end
                        || pairs.get(&payload) == Some(&(range.end - 1))
                        || (payload + 2 == range.end
                            && symbol(tokens, payload, ".")
                            && touches(payload, payload + 1))
                    {
                        tasks.push(Task::Named(range.start, range.start + 1, eq_name));
                        tasks.push(Task::Parse(payload..range.end));
                        continue;
                    }
                }
                // An entire delimited atom is handled before the infix scan,
                // so nested singleton lists/groups do not rescan their interiors.
                if let Some(&close) = pairs.get(&range.start)
                    && close + 1 == range.end
                {
                    let (parts, commas) = elements(range.start, close)?;
                    if symbol(tokens, range.start, "⟨") {
                        tasks.push(Task::Anonymous(range.start, close, commas, parts.len()));
                        tasks.extend(parts.into_iter().rev().map(Task::Parse));
                    } else if symbol(tokens, range.start, "(") && !commas.is_empty() {
                        tasks.push(Task::Tuple(range.start, close, commas, parts.len()));
                        tasks.extend(parts.into_iter().rev().map(Task::Parse));
                    } else if symbol(tokens, range.start, "(") {
                        tasks.push(Task::Group(range.start, close));
                        tasks.push(Task::Parse(range.start + 1..close));
                    } else {
                        let mut parts = Vec::new();
                        let mut separators = Vec::new();
                        let mut start = range.start + 1;
                        let mut at = start;
                        while at < close {
                            if let Some(&end) = pairs.get(&at) {
                                at = end + 1;
                            } else if symbol(tokens, at, ",") {
                                if start == at {
                                    return Err(refusal(view, tokens, at));
                                }
                                parts.push(start..at);
                                separators.push(at);
                                start = at + 1;
                                at += 1;
                            } else {
                                at += 1;
                            }
                        }
                        if start < close {
                            parts.push(start..close);
                        }
                        tasks.push(Task::List(values.len(), range.start, close, separators));
                        tasks.extend(parts.into_iter().rev().map(Task::Parse));
                    }
                    continue;
                }
                let mut parts = Vec::new();
                let mut operators = Vec::new();
                let mut start = range.start;
                let mut at = start;
                while at < range.end {
                    if let Some(&end) = pairs.get(&at) {
                        if end >= range.end {
                            return Err(refusal(view, tokens, at));
                        }
                        at = end + 1;
                    } else if symbol(tokens, at, "::") {
                        if start == at {
                            return Err(refusal(view, tokens, at));
                        }
                        parts.push(start..at);
                        operators.push(at);
                        start = at + 1;
                        at += 1;
                    } else {
                        at += 1;
                    }
                }
                if !operators.is_empty() {
                    if start == range.end {
                        return Err(refusal(view, tokens, range.end));
                    }
                    parts.push(start..range.end);
                    tasks.push(Task::Cons(values.len(), operators));
                    tasks.extend(parts.into_iter().rev().map(Task::Parse));
                    continue;
                }
                let mut cursor = range.start;
                let dot = symbol(tokens, cursor, ".");
                if dot {
                    cursor += 1;
                }
                if cursor >= range.end {
                    return Err(refusal(view, tokens, cursor));
                }
                let head = if symbol(tokens, cursor, "_") && !dot {
                    Syntax::node(parser_kind(&["Term", "hole"]), vec![leaves.leaf(cursor)?])
                } else if !dot
                    && matches!(
                        tokens[cursor].kind,
                        TokenKind::Literal(LiteralKind::Nat | LiteralKind::Str)
                    )
                {
                    if cursor + 1 != range.end {
                        return Err(refusal(view, tokens, cursor + 1));
                    }
                    bounded_term_leaf(leaves, view, tokens, cursor, DefinitionGrammar::Scalar)?
                } else if matches!(tokens[cursor].kind, TokenKind::Ident(_)) {
                    if dot {
                        Syntax::node(
                            parser_kind(&["Term", "dotIdent"]),
                            vec![leaves.leaf(range.start)?, leaves.leaf(cursor)?],
                        )
                    } else {
                        leaves.leaf(cursor)?
                    }
                } else {
                    return Err(refusal(view, tokens, cursor));
                };
                cursor += 1;
                let start = values.len();
                values.push(head);
                let mut arguments = Vec::new();
                while cursor < range.end {
                    let begin = cursor;
                    if cursor + 2 < range.end
                        && matches!(tokens[cursor].kind, TokenKind::Ident(_))
                        && symbol(tokens, cursor + 1, "@")
                        && tokens[cursor].extent.end() == tokens[cursor + 1].extent.start()
                    {
                        cursor += 2;
                    }
                    if let Some(&close) = pairs.get(&cursor) {
                        cursor = close + 1;
                    } else if symbol(tokens, cursor, ".") {
                        cursor += 2;
                    } else {
                        cursor += 1;
                    }
                    if cursor > range.end {
                        return Err(refusal(view, tokens, begin));
                    }
                    arguments.push(begin..cursor);
                }
                if !arguments.is_empty() {
                    tasks.push(Task::Application(start));
                    tasks.extend(arguments.into_iter().rev().map(Task::Parse));
                }
            }
        }
    }
    if values.len() != 1 {
        return Err(refusal(view, tokens, tokens.len()));
    }
    Ok(values.pop().expect("one completed collection pattern"))
}
