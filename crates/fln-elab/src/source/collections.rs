//! Native collection notation expands to ordinary source applications.
//!
//! No declaration, type, recursor, or proof is created here. Existing implicit
//! inference, constructor typing, pattern coverage and both admission seats
//! remain authoritative. Traversal and list construction use explicit stacks.
use super::*;
use fln_syntax::source::{ByteSpan, SourceInfo};

fn null(args: Vec<Syntax>) -> Syntax {
    Syntax::node(Name::from_components(["null"]), args)
}
fn atom(text: &str) -> Syntax {
    Syntax::atom(SourceInfo::None, text)
}
fn constructor(label: &str) -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::default().into(),
        // Notation refers to the root constructor, even inside a namespace
        // defining its own List or an opened namespace containing cons/nil.
        val: Name::from_components(["_root_", "List", label]),
        preresolved: Vec::new(),
    }
}
fn application(head: Syntax, arguments: Vec<Syntax>) -> Syntax {
    Syntax::node(parser_kind(&["Term", "app"]), vec![head, null(arguments)])
}
fn nil(pattern: bool) -> Syntax {
    let head = constructor("nil");
    if pattern {
        return head;
    }
    // Force a type argument even when no expected type is available. Leaving
    // bare List.nil here could silently turn [] into an unapplied polymorphic
    // function under the bounded source frontend's implicit insertion policy.
    application(
        Syntax::node(parser_kind(&["Term", "explicit"]), vec![atom("@"), head]),
        vec![Syntax::node(
            parser_kind(&["Term", "hole"]),
            vec![atom("_")],
        )],
    )
}
fn cons(head: Syntax, tail: Syntax) -> Syntax {
    application(constructor("cons"), vec![head, tail])
}

/// The index notations of `Init/GetElem.lean`.
const INDEX_KINDS: [&str; 4] = ["term__[_]", "term__[_]'_", "term__[_]_?", "term__[_]_!"];

/// `Std.Legacy.Range`'s range literals (`Init/Data/Range/Basic.lean:69-72`).
const RANGE_KINDS: [&str; 4] = ["term[:_]", "term[_:_]", "term[:_:_]", "term[_:_:_]"];

fn range_kind(form: &str) -> Name {
    Name::from_components(["Std", "Legacy", "Range", form])
}

pub(super) fn is_notation(syntax: &Syntax) -> bool {
    syntax.kind().is_some_and(|kind| {
        INDEX_KINDS
            .iter()
            .any(|index| crate::is_spelled(kind, &[*index]))
            || RANGE_KINDS
                .iter()
                .any(|form| crate::is_spelled(kind, &["Std", "Legacy", "Range", form]))
            || crate::is_spelled(kind, &["term[_]"])
            || crate::is_spelled(kind, &["term#[_,]"])
            || crate::is_spelled(kind, &["Vector", "term#v[_,]"])
            || crate::is_spelled(kind, &["term{_:_//_}"])
            || crate::is_spelled(kind, &["term{_}"])
            || crate::is_spelled(kind, &["term_::_"])
            || crate::is_parser_kind(kind, &["Term", "tuple"])
    })
}

fn root_ident(components: &[&str]) -> Syntax {
    Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::default().into(),
        val: Name::from_components(std::iter::once("_root_").chain(components.iter().copied())),
        preresolved: Vec::new(),
    }
}

/// `by get_elem_tactic`, the proof `x[i]` leaves out.
fn get_elem_tactic() -> Syntax {
    let tactic = Syntax::node(
        Name::from_components(["tacticGet_elem_tactic"]),
        vec![atom("get_elem_tactic")],
    );
    Syntax::node(
        parser_kind(&["Term", "byTactic"]),
        vec![
            atom("by"),
            Syntax::node(
                parser_kind(&["Tactic", "tacticSeq"]),
                vec![Syntax::node(
                    parser_kind(&["Tactic", "tacticSeq1Indented"]),
                    vec![null(vec![tactic])],
                )],
            ),
        ],
    )
}

/// The index notations' macros (`Init/GetElem.lean`), each to its exported method resolved where
/// it is defined:
/// - `x[i]` is `getElem x i (by get_elem_tactic)`;
/// - `x[i]'h` is `getElem x i h`;
/// - `x[i]?` is `getElem? x i`;
/// - `x[i]!` is `getElem! x i`.
///
/// None is a pattern.
fn expand_index(
    kind: &Name,
    args: Vec<Syntax>,
    pattern: bool,
) -> Result<Syntax, NatDefinitionElabError> {
    if pattern {
        return Err(failure(SourceInferenceError::Scope));
    }
    if kind == &Name::from_components(["term__[_]"]) {
        let Ok([x, open, i, close]) = <[Syntax; 4]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "index opener")?;
        expect_atom(&close, "]", "index closer")?;
        return Ok(application(
            root_ident(&["GetElem", "getElem"]),
            vec![x, i, get_elem_tactic()],
        ));
    }
    if kind == &Name::from_components(["term__[_]'_"]) {
        let Ok([x, open, i, close, proof]) = <[Syntax; 5]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "index opener")?;
        expect_atom(&close, "]'", "index closer")?;
        return Ok(application(
            root_ident(&["GetElem", "getElem"]),
            vec![x, i, proof],
        ));
    }
    let Ok([x, _, open, i, close, _, mark]) = <[Syntax; 7]>::try_from(args) else {
        return Err(failure(SourceInferenceError::Scope));
    };
    expect_atom(&open, "[", "index opener")?;
    expect_atom(&close, "]", "index closer")?;
    let method = if kind == &Name::from_components(["term__[_]_?"]) {
        expect_atom(&mark, "?", "optional index mark")?;
        "getElem?"
    } else {
        expect_atom(&mark, "!", "checked index mark")?;
        "getElem!"
    };
    Ok(application(root_ident(&["GetElem?", method]), vec![x, i]))
}

/// The range literals' macros (`Init/Data/Range/Basic.lean:74-78`) build a `Range` structure
/// instance, with `start` and `step` at their declared defaults (`0` and `1`) when omitted and
/// `step_pos` given as `Nat.zero_lt_one`, or `by decide` when a step is written. Here that is
/// `Std.Legacy.Range.mk start stop step step_pos` directly, the term the instance elaborates
/// to: the pin prints `[1:5]` under `pp.all` as `Std.Legacy.Range.mk 1 5 1 Nat.zero_lt_one`.
/// Not a pattern.
fn expand_range(
    kind: &Name,
    args: Vec<Syntax>,
    pattern: bool,
) -> Result<Syntax, NatDefinitionElabError> {
    if pattern {
        return Err(failure(SourceInferenceError::Scope));
    }
    let numeral = |text: &str| Syntax::node(Name::from_components(["num"]), vec![atom(text)]);
    fn colon(syntax: &Syntax) -> Result<(), NatDefinitionElabError> {
        expect_atom(syntax, ":", "range separator").map(|_| ())
    }
    let (start, stop, step) = if kind == &range_kind("term[:_]") {
        let Ok([open, c, stop, close]) = <[Syntax; 4]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "range opener")?;
        colon(&c)?;
        expect_atom(&close, "]", "range closer")?;
        (numeral("0"), stop, None)
    } else if kind == &range_kind("term[_:_]") {
        let Ok([open, start, c, stop, close]) = <[Syntax; 5]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "range opener")?;
        colon(&c)?;
        expect_atom(&close, "]", "range closer")?;
        (start, stop, None)
    } else if kind == &range_kind("term[:_:_]") {
        let Ok([open, c, stop, d, step, close]) = <[Syntax; 6]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "range opener")?;
        colon(&c)?;
        colon(&d)?;
        expect_atom(&close, "]", "range closer")?;
        (numeral("0"), stop, Some(step))
    } else {
        let Ok([open, start, c, stop, d, step, close]) = <[Syntax; 7]>::try_from(args) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(&open, "[", "range opener")?;
        colon(&c)?;
        colon(&d)?;
        expect_atom(&close, "]", "range closer")?;
        (start, stop, Some(step))
    };
    let (step, positive) = match step {
        None => (numeral("1"), root_ident(&["Nat", "zero_lt_one"])),
        Some(step) => {
            // `by decide`: `syntax (name := decide) "decide" optConfig : tactic`.
            let decide = Syntax::node(
                parser_kind(&["Tactic", "decide"]),
                vec![
                    atom("decide"),
                    Syntax::node(
                        parser_kind(&["Tactic", "optConfig"]),
                        vec![null(Vec::new())],
                    ),
                ],
            );
            let proof = Syntax::node(
                parser_kind(&["Term", "byTactic"]),
                vec![
                    atom("by"),
                    Syntax::node(
                        parser_kind(&["Tactic", "tacticSeq"]),
                        vec![Syntax::node(
                            parser_kind(&["Tactic", "tacticSeq1Indented"]),
                            vec![null(vec![decide])],
                        )],
                    ),
                ],
            );
            (step, proof)
        }
    };
    Ok(application(
        root_ident(&["Std", "Legacy", "Range", "mk"]),
        vec![start, stop, step, positive],
    ))
}

/// `{x // p}` is `Subtype (fun (x : _) => p)` and `{x : T // p}` is `Subtype (fun (x : T) =>
/// p)`, the macro's quoted `Subtype` resolved where it is defined (`Init/Core.lean`). Not a
/// pattern here.
fn expand_subtype(args: Vec<Syntax>, pattern: bool) -> Result<Syntax, NatDefinitionElabError> {
    if pattern {
        return Err(failure(SourceInferenceError::Scope));
    }
    let Ok([open, name, type_, separator, predicate, close]) = <[Syntax; 6]>::try_from(args) else {
        return Err(failure(SourceInferenceError::Scope));
    };
    expect_atom(&open, "{", "subtype opener")?;
    expect_atom(&separator, "//", "subtype separator")?;
    expect_atom(&close, "}", "subtype closer")?;
    if !matches!(name, Syntax::Ident { .. }) {
        return Err(failure(SourceInferenceError::Scope));
    }
    let annotation = match expect_null_args(&type_, "subtype binder type")? {
        [] => null(Vec::new()),
        [colon, domain] => {
            expect_atom(colon, ":", "subtype binder colon")?;
            null(vec![Syntax::node(
                parser_kind(&["Term", "typeSpec"]),
                vec![atom(":"), domain.clone()],
            )])
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let lambda = Syntax::node(
        parser_kind(&["Term", "fun"]),
        vec![
            atom("fun"),
            Syntax::node(
                parser_kind(&["Term", "basicFun"]),
                vec![null(vec![name]), annotation, atom("=>"), predicate],
            ),
        ],
    );
    let head = Syntax::Ident {
        info: SourceInfo::None,
        raw_val: ByteSpan::default().into(),
        val: Name::from_components(["_root_", "Subtype"]),
        preresolved: Vec::new(),
    };
    Ok(application(head, vec![lambda]))
}

fn pair(first: Syntax, second: Syntax, info: SourceInfo) -> Syntax {
    let head = Syntax::Ident {
        info,
        raw_val: ByteSpan::default().into(),
        // The macro's quoted `Prod.mk` is resolved where the macro is defined.
        val: Name::from_components(["_root_", "Prod", "mk"]),
        preresolved: Vec::new(),
    };
    application(head, vec![first, second])
}

impl Context {
    /// A tuple's body `[e "," [es,*]]` as `mkPairs` builds it (`expandTuple`,
    /// `Lean/Elab/BuiltinNotation.lean:414`): `Prod.mk e₀ (Prod.mk e₁ … eₙ)`, nested right.
    fn expand_pairs(
        &mut self,
        mut body: Syntax,
        info: SourceInfo,
    ) -> Result<Syntax, NatDefinitionElabError> {
        let parts = expect_null_args(&body, "tuple body")?;
        let [_, separator, rest] = parts else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(separator, ",", "tuple separator")?;
        // `sepBy1 term ", " (allowTrailingSep := true)`: terms at even positions, at least one.
        let rest = expect_null_args(rest, "tuple elements")?;
        if rest.is_empty() {
            return Err(failure(SourceInferenceError::Scope));
        }
        for (index, element) in rest.iter().enumerate() {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(element, ",", "tuple separator")?;
            }
        }
        let Syntax::Node { args: parts, .. } = &mut body else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut rest = parts.pop().expect("validated tuple elements");
        let first = parts.swap_remove(0);
        let Syntax::Node { args: rest, .. } = &mut rest else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut elements: Vec<Syntax> = std::mem::take(rest).into_iter().step_by(2).collect();
        elements.insert(0, first);
        let mut tuple = elements.pop().expect("a tuple has two elements");
        while let Some(element) = elements.pop() {
            self.tick()?;
            tuple = pair(element, tuple, info);
        }
        Ok(tuple)
    }

    /// `{a, b, c}` is `insert a (insert b (singleton c))` (`Init/NotationExtra.lean:347-354`), the
    /// macro's quoted names resolved where it is defined. Not a pattern.
    fn expand_set(
        &mut self,
        mut args: Vec<Syntax>,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if pattern {
            return Err(failure(SourceInferenceError::Scope));
        }
        expect_atom(&args[0], "{", "set opener")?;
        expect_atom(&args[2], "}", "set closer")?;
        for (index, element) in expect_null_args(&args[1], "set elements")?
            .iter()
            .enumerate()
        {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(element, ",", "set element separator")?;
            }
        }
        let Syntax::Node { args: elements, .. } = &mut args[1] else {
            return Err(failure(SourceInferenceError::Scope));
        };
        // The grammar has no trailing separator, so the last child is an element.
        if elements.len() % 2 == 0 {
            return Err(failure(SourceInferenceError::Scope));
        }
        let mut elements = std::mem::take(elements).into_iter().step_by(2).rev();
        let last = elements.next().expect("an odd number of children");
        let mut set = application(root_ident(&["Singleton", "singleton"]), vec![last]);
        for element in elements {
            self.tick()?;
            set = application(root_ident(&["Insert", "insert"]), vec![element, set]);
        }
        Ok(set)
    }

    /// Called by the existing inside-out pattern-planning traversal. Children
    /// are already lowered; the pattern flag comes from matchAlt's pattern slot.
    /// This leaves that traversal's recursion-root and source-row witnesses intact.
    pub(super) fn expand_collection_node(
        &mut self,
        mut syntax: Syntax,
        pattern: bool,
    ) -> Result<Syntax, NatDefinitionElabError> {
        if !is_notation(&syntax) {
            return Ok(syntax);
        }
        let Syntax::Node { kind, args, .. } = &mut syntax else {
            return Err(failure(SourceInferenceError::Scope));
        };
        if kind == &Name::from_components(["term{_:_//_}"]) {
            return expand_subtype(std::mem::take(args), pattern);
        }
        if INDEX_KINDS
            .iter()
            .any(|index| kind == &Name::from_components([*index]))
        {
            return expand_index(kind, std::mem::take(args), pattern);
        }
        if RANGE_KINDS.iter().any(|form| kind == &range_kind(form)) {
            return expand_range(kind, std::mem::take(args), pattern);
        }
        if args.len() != 3 {
            return Err(failure(SourceInferenceError::Scope));
        }
        if kind == &Name::from_components(["term{_}"]) {
            return self.expand_set(std::mem::take(args), pattern);
        }
        if kind == &parser_kind(&["Term", "tuple"]) {
            parenthesis_hygiene_name(&args[0])?;
            expect_atom(&args[2], ")", "empty tuple closer")?;
            let tuple_info = match (
                deprecated::syntax_span(&args[0]),
                deprecated::syntax_span(&args[2]),
            ) {
                (Some((pos, _)), Some((_, end_pos))) => SourceInfo::Synthetic {
                    pos: fln_syntax::source::BytePos(pos),
                    end_pos: fln_syntax::source::BytePos(end_pos),
                    canonical: false,
                },
                _ => SourceInfo::None,
            };
            if !expect_null_args(&args[1], "tuple optional body")?.is_empty() {
                return self.expand_pairs(
                    std::mem::replace(&mut args[1], null(Vec::new())),
                    tuple_info,
                );
            }
            // The pinned expandTuple macro chooses Unit.unit, whose universe
            // is fixed. A generic PUnit.unit would accept additional types.
            // Root qualification preserves that macro reference under local
            // binders and namespaces; ordinary constant checking still applies.
            return Ok(Syntax::Ident {
                info: tuple_info,
                raw_val: ByteSpan::default().into(),
                val: Name::from_components(["_root_", "Unit", "unit"]),
                preresolved: Vec::new(),
            });
        }
        // `#[a, b]` is `List.toArray [a, b]` (`Init/Data/Array/Basic.lean`) and `#v[a, b]` is
        // `Vector.mk (n := 2) #[a, b] rfl` (`Init/Data/Vector/Basic.lean`); not patterns here.
        let vector = kind == &Name::from_components(["Vector", "term#v[_,]"]);
        let array = vector || kind == &Name::from_components(["term#[_,]"]);
        if array && pattern {
            return Err(failure(SourceInferenceError::Scope));
        }
        let literal = array || kind == &Name::from_components(["term[_]"]);
        let mut args = std::mem::take(args);
        if literal {
            expect_atom(
                &args[0],
                match (vector, array) {
                    (true, _) => "#v[",
                    (false, true) => "#[",
                    (false, false) => "[",
                },
                "list literal opener",
            )?;
            expect_atom(&args[2], "]", "list literal closer")?;
            // Validate separators before taking ownership. A hand-constructed
            // malformed tree must not hide a term in a separator slot.
            let elements = expect_null_args(&args[1], "list elements")?;
            for (index, element) in elements.iter().enumerate() {
                self.tick()?;
                if index % 2 == 1 {
                    expect_atom(element, ",", "list element separator")?;
                }
            }
            let mut sequence = args.swap_remove(1);
            let Syntax::Node { args: elements, .. } = &mut sequence else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let count = elements.len().div_ceil(2);
            let mut tail = nil(pattern);
            // Element positions stay even, also with a trailing comma. Reverse
            // folding preserves source order without host-language recursion.
            for (index, element) in std::mem::take(elements).into_iter().enumerate().rev() {
                self.tick()?;
                if index % 2 == 0 {
                    tail = cons(element, tail);
                }
            }
            // The macros' quoted names are resolved where they are defined.
            if array {
                tail = application(root_ident(&["List", "toArray"]), vec![tail]);
            }
            if vector {
                let size = Syntax::node(
                    parser_kind(&["Term", "namedArgument"]),
                    vec![
                        atom("("),
                        Syntax::Ident {
                            info: SourceInfo::None,
                            raw_val: ByteSpan::default().into(),
                            val: Name::from_components(["n"]),
                            preresolved: Vec::new(),
                        },
                        atom(":="),
                        Syntax::node(
                            Name::from_components(["num"]),
                            vec![atom(&count.to_string())],
                        ),
                        atom(")"),
                    ],
                );
                tail = application(
                    root_ident(&["Vector", "mk"]),
                    vec![size, tail, root_ident(&["rfl"])],
                );
            }
            Ok(tail)
        } else {
            expect_atom(&args[1], "::", "list cons operator")?;
            let tail = args.pop().expect("validated cons tail");
            let _separator = args.pop().expect("validated cons separator");
            let head = args.pop().expect("validated cons head");
            Ok(cons(head, tail))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context() -> Context {
        Context::new(
            &Environment::new(),
            Budget::for_stack_bytes(2 * 1024 * 1024),
        )
    }
    fn literal(elements: Vec<Syntax>) -> Syntax {
        Syntax::node(
            Name::from_components(["term[_]"]),
            vec![atom("["), null(elements), atom("]")],
        )
    }
    fn number(n: &str) -> Syntax {
        Syntax::node(Name::from_components(["num"]), vec![atom(n)])
    }

    fn empty_tuple() -> Syntax {
        empty_tuple_with_hygiene(Name::anonymous())
    }

    fn empty_tuple_with_hygiene(name: Name) -> Syntax {
        let hygiene = Syntax::node(
            Name::from_components(["hygieneInfo"]),
            vec![Syntax::Ident {
                info: SourceInfo::None,
                raw_val: ByteSpan::default().into(),
                val: name,
                preresolved: Vec::new(),
            }],
        );
        Syntax::node(
            parser_kind(&["Term", "tuple"]),
            vec![
                Syntax::node(
                    parser_kind(&["Term", "hygienicLParen"]),
                    vec![atom("("), hygiene],
                ),
                null(vec![]),
                atom(")"),
            ],
        )
    }

    #[test]
    fn empty_tuple_expands_to_the_fixed_global_unit_constant() {
        let quoted = fln_syntax::hygiene::add_macro_scope(
            &Name::from_components(["ImportedQuotation"]),
            &Name::anonymous(),
            7,
        )
        .unwrap();
        for hygiene in [Name::anonymous(), quoted] {
            let expanded = context()
                .expand_collection_node(empty_tuple_with_hygiene(hygiene), false)
                .unwrap();
            assert!(matches!(&expanded, Syntax::Ident { val, .. }
                if val == &Name::from_components(["_root_", "Unit", "unit"])));
        }
    }

    #[test]
    fn empty_tuple_expansion_cannot_discard_a_body_or_malformed_delimiters() {
        for replacement in [number("42"), null(vec![number("42")])] {
            let mut tuple = empty_tuple();
            let Syntax::Node { args, .. } = &mut tuple else {
                unreachable!();
            };
            args[1] = replacement;
            assert!(context().expand_collection_node(tuple, false).is_err());
        }
        for index in [0, 2] {
            let mut tuple = empty_tuple();
            let Syntax::Node { args, .. } = &mut tuple else {
                unreachable!();
            };
            args[index] = atom("not a delimiter");
            assert!(context().expand_collection_node(tuple, false).is_err());
        }
        let mut tuple = empty_tuple();
        let Syntax::Node { args, .. } = &mut tuple else {
            unreachable!();
        };
        let Syntax::Node { args, .. } = &mut args[0] else {
            unreachable!();
        };
        args[1] = null(vec![]);
        assert!(context().expand_collection_node(tuple, false).is_err());
    }

    fn tuple(body: Vec<Syntax>) -> Syntax {
        let mut tuple = empty_tuple();
        let Syntax::Node { args, .. } = &mut tuple else {
            unreachable!();
        };
        args[1] = null(body);
        tuple
    }

    /// `Prod.mk head tail`, or `None` for anything else.
    fn pair_parts(syntax: &Syntax) -> Option<(&Syntax, &Syntax)> {
        let Syntax::Node { kind, args, .. } = syntax else {
            return None;
        };
        if kind != &parser_kind(&["Term", "app"]) {
            return None;
        }
        let Syntax::Ident { val, .. } = &args[0] else {
            return None;
        };
        if val != &Name::from_components(["_root_", "Prod", "mk"]) {
            return None;
        }
        match expect_null_args(&args[1], "pair arguments").ok()? {
            [head, tail] => Some((head, tail)),
            _ => None,
        }
    }

    #[test]
    fn a_tuple_expands_to_right_nested_root_pairs() {
        let body = || {
            vec![
                number("1"),
                atom(","),
                null(vec![number("2"), atom(","), number("3")]),
            ]
        };
        let expanded = context()
            .expand_collection_node(tuple(body()), false)
            .unwrap();
        let (first, rest) = pair_parts(&expanded).expect("an outer pair");
        assert_eq!(first, &number("1"));
        let (second, third) = pair_parts(rest).expect("an inner pair");
        assert_eq!((second, third), (&number("2"), &number("3")));
        // A trailing comma adds no element.
        let trailing = vec![number("1"), atom(","), null(vec![number("2"), atom(",")])];
        let expanded = context()
            .expand_collection_node(tuple(trailing), false)
            .unwrap();
        assert_eq!(pair_parts(&expanded), Some((&number("1"), &number("2"))));
    }

    #[test]
    fn a_malformed_tuple_body_is_refused_not_reinterpreted() {
        for body in [
            vec![number("1")],
            vec![number("1"), atom(",")],
            vec![number("1"), atom(","), null(vec![])],
            vec![number("1"), atom(";"), null(vec![number("2")])],
            vec![number("1"), atom(","), null(vec![number("2"), number("3")])],
            vec![number("1"), atom(","), number("2")],
        ] {
            assert!(
                context()
                    .expand_collection_node(tuple(body), false)
                    .is_err()
            );
        }
    }

    #[test]
    fn term_nil_has_a_type_hole_but_pattern_nil_has_no_hidden_field() {
        let mut context = context();
        let term = context
            .expand_collection_node(literal(vec![]), false)
            .unwrap();
        let pattern = context
            .expand_collection_node(literal(vec![]), true)
            .unwrap();
        assert_eq!(term.kind(), Some(&parser_kind(&["Term", "app"])));
        assert_eq!(pattern, constructor("nil"));
        assert_ne!(term, pattern);
    }

    #[test]
    fn list_expansion_keeps_order_with_or_without_a_trailing_comma() {
        let mut context = context();
        for trailing in [false, true] {
            let mut elements = vec![number("1"), atom(","), number("2")];
            if trailing {
                elements.push(atom(","));
            }
            for pattern in [false, true] {
                let actual = context
                    .expand_collection_node(literal(elements.clone()), pattern)
                    .unwrap();
                assert_eq!(actual, cons(number("1"), cons(number("2"), nil(pattern))));
            }
        }
    }

    #[test]
    fn malformed_external_syntax_cannot_hide_an_element_as_a_separator() {
        let mut context = context();
        for elements in [
            vec![number("1"), number("2")],
            vec![number("1"), atom(";"), number("2")],
            vec![number("1"), number("2"), number("3"), atom(",")],
        ] {
            assert!(
                context
                    .expand_collection_node(literal(elements), false)
                    .is_err()
            );
        }
        let cons = |args| Syntax::node(Name::from_components(["term_::_"]), args);
        for syntax in [
            cons(vec![]),
            cons(vec![number("1"), atom("++"), literal(vec![])]),
            Syntax::node(
                Name::from_components(["term[_]"]),
                vec![atom("["), null(vec![])],
            ),
        ] {
            assert!(context.expand_collection_node(syntax, false).is_err());
        }
    }
}
