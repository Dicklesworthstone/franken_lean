//! Checked custom categories retain their own identifier and Pratt boundaries.
use super::*;

fn atom(head: &str, include_ident: bool, scope: Option<&str>) -> ImportedSyntaxEntry {
    parser(
        "Library.itemWord",
        "artifactItem",
        scope,
        Descr::Node {
            kind: name("Library.itemWord"),
            prec: MAX_PREC,
            body: Box::new(Descr::NonReservedSymbol(head.to_owned(), include_ident)),
        },
    )
}

fn wrapper() -> ImportedSyntaxEntry {
    parser(
        "Library.itemTerm",
        "term",
        None,
        Descr::Node {
            kind: name("Library.itemTerm"),
            prec: MAX_PREC,
            body: Box::new(sequence(
                symbol("artifactCategory!"),
                Descr::Cat(name("artifactItem"), 0),
            )),
        },
    )
}

fn node<'a>(syntax: &'a Syntax, expected: &str) -> &'a Syntax {
    let expected = name(expected);
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if *kind == expected {
                return syntax;
            }
            pending.extend(args.iter().rev());
        }
    }
    panic!("missing {expected:?}: {syntax:?}")
}

#[test]
fn nonreserved_categories_keep_custom_pratt_endpoints_inside_terms() {
    // `Elab.Syntax.processAtom` emits this nonReservedSymbol(false) for both
    // symbol and both. Neither registration adds the identifier to the lexer.
    for behavior in [IdentBehavior::Symbol, IdentBehavior::Both] {
        let mut file = grammar();
        file.import_artifact(&ImportedSyntaxModule {
            entries: vec![
                category(behavior),
                token("artifactCategory!", None),
                token("%%>", None),
                atom("artifactWord", false, None),
                parser(
                    "Library.itemOperator",
                    "artifactItem",
                    None,
                    Descr::TrailingNode {
                        kind: name("Library.itemOperator"),
                        prec: 65,
                        lhs_prec: 65,
                        body: Box::new(sequence(
                            symbol("%%>"),
                            Descr::Cat(name("artifactItem"), 66),
                        )),
                    },
                ),
                wrapper(),
            ],
        })
        .unwrap();
        assert!(!file.grammar().table().contains("artifactWord"));
        parse(&file, "def artifactWord := 7").unwrap();
        for source in [
            "def value := artifactCategory! artifactWord + 1",
            "def value := artifactCategory! artifactWord %%> artifactWord + 1",
            "def value := (artifactCategory! artifactWord) + 1",
        ] {
            let syntax = parse(&file, source).unwrap();
            // Source commands use the generated engine; scalar term reentry
            // uses ActiveGrammar's bounded category dispatcher. Both must
            // leave the enclosing addition outside the category wrapper.
            let scalar = with_grammar(&file.grammar(), || {
                crate::parse_definition_with_grammar(
                    source.as_bytes(),
                    crate::DefinitionGrammar::Scalar,
                )
            })
            .unwrap();
            for syntax in [&syntax, scalar.syntax()] {
                let wrapper = node(syntax, "Library.itemTerm");
                assert!(contains(wrapper, "Library.itemWord"));
                assert!(contains(syntax, "term_+_"));
                assert!(!contains(wrapper, "term_+_"));
                assert_eq!(
                    contains(wrapper, "Library.itemOperator"),
                    source.contains("%%>"),
                );
            }
        }
        assert!(parse(&file, "def value := artifactCategory! «artifactWord»").is_err());
    }
}

#[test]
fn custom_category_behavior_replay_preserves_the_first_active_row() {
    for first in [
        IdentBehavior::Default,
        IdentBehavior::Symbol,
        IdentBehavior::Both,
    ] {
        let mut file = grammar();
        file.import_artifact(&ImportedSyntaxModule {
            entries: vec![category(first)],
        })
        .unwrap();
        let before = file.grammar();
        let result = file.import_artifact(&ImportedSyntaxModule {
            entries: vec![
                category(IdentBehavior::Both),
                token("artifactCategory!", None),
                atom("artifactWord", false, None),
                wrapper(),
            ],
        });
        assert_eq!(file.categories[&name("artifactItem")], first);
        if first == IdentBehavior::Default {
            assert_eq!(
                result,
                Err("artifact leading parser has unsupported first-token behavior"),
            );
            assert!(Arc::ptr_eq(&before, &file.grammar()));
            assert!(!file.grammar().table().contains("artifactCategory!"));
        } else {
            result.unwrap();
            assert!(contains(
                &parse(&file, "def value := artifactCategory! artifactWord").unwrap(),
                "Library.itemWord",
            ));
        }
    }
}

#[test]
fn nonreserved_compound_spelling_requires_an_independent_token_row() {
    // Basic.nonReservedSymbolInfo has no collectTokens callback. A spelling
    // split into an identifier and punctuation cannot match its single token.
    for reserved in [false, true] {
        let mut entries = vec![
            category(IdentBehavior::Symbol),
            token("artifactCategory!", None),
            atom("artifactWord%", false, None),
            wrapper(),
        ];
        if reserved {
            entries.push(token("artifactWord%", None));
        }
        let mut file = grammar();
        file.import_artifact(&ImportedSyntaxModule { entries })
            .unwrap();
        assert_eq!(file.grammar().table().contains("artifactWord%"), reserved);
        let parsed = parse(&file, "def value := artifactCategory! artifactWord%");
        assert_eq!(parsed.is_ok(), reserved);
        if let Ok(syntax) = parsed {
            assert!(contains(&syntax, "Library.itemWord"));
        }
    }
}

#[test]
fn custom_category_heads_keep_identifier_overlap_and_include_ident_refusals() {
    for include_ident in [false, true] {
        let mut file = grammar();
        let before = file.grammar();
        let mut entries = vec![
            category(IdentBehavior::Both),
            token("mustNotLeak!", None),
            atom("artifactWord", include_ident, None),
        ];
        if !include_ident {
            entries.push(parser(
                "Library.itemIdent",
                "artifactItem",
                None,
                Descr::Node {
                    kind: name("Library.itemIdent"),
                    prec: MAX_PREC,
                    body: Box::new(Descr::Const(name("ident"))),
                },
            ));
        }
        assert_eq!(
            file.import_artifact(&ImportedSyntaxModule { entries }),
            Err(if include_ident {
                "artifact leading parser has unsupported first-token behavior"
            } else {
                "overlapping artifact parser productions"
            }),
        );
        assert!(Arc::ptr_eq(&before, &file.grammar()));
        assert!(!file.grammar().table().contains("mustNotLeak!"));
        assert!(!file.categories.contains_key(&name("artifactItem")));
    }
}

#[test]
fn custom_category_endpoints_require_prior_registration_and_scoped_parsers() {
    let mut file = grammar();
    let before = file.grammar();
    assert!(
        file.import_artifact(&ImportedSyntaxModule {
            entries: vec![
                token("artifactCategory!", None),
                wrapper(),
                category(IdentBehavior::Both),
                atom("artifactWord", false, None),
            ],
        })
        .is_err()
    );
    assert!(Arc::ptr_eq(&before, &file.grammar()));
    file.import_artifact(&ImportedSyntaxModule {
        entries: vec![
            category(IdentBehavior::Both),
            token("artifactCategory!", None),
            atom("artifactWord", false, Some("WordScope")),
            wrapper(),
        ],
    })
    .unwrap();
    let source = "def value := artifactCategory! artifactWord";
    assert!(parse(&file, source).is_err());
    file.apply(&ScopeCommand::Section(None));
    file.apply(&ScopeCommand::OpenScoped(vec![name("WordScope")]));
    assert!(contains(&parse(&file, source).unwrap(), "Library.itemWord"));
    file.apply(&ScopeCommand::End(None));
    assert!(parse(&file, source).is_err());
    assert!(!file.grammar().table().contains("artifactWord"));
}
