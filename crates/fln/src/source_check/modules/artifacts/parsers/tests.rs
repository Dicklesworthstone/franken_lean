use super::*;
use crate::{Budget, EngineAdmissionLimits};

fn meter() -> Meter {
    Meter {
        work: 0,
        bytes: 0,
        limits: SourceModuleCheckLimits::new(crate::SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        )),
    }
}

fn declaration(spelling: &str, body: Descr) -> SyntaxDecl {
    let decl = Name::from_components(["Library", spelling]);
    SyntaxDecl {
        module: name("Library"),
        decl: decl.clone(),
        category: Some(name("term")),
        leading: true,
        priority: 1234,
        scope: None,
        descr: Descr::Node {
            kind: decl,
            prec: 37,
            body: Box::new(body),
        },
    }
}

fn module(declarations: Vec<SyntaxDecl>) -> NativeSyntaxModule {
    NativeSyntaxModule {
        declarations: declarations.into_iter().map(Arc::new).collect(),
        ..NativeSyntaxModule::default()
    }
}

fn capability(error: SourceModuleCheckError) {
    assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
}

#[test]
fn scoped_registration_preserves_duplicate_tokens_but_exports_kinds_globally() {
    let mut declaration = declaration(
        "atom",
        Descr::Binary(
            name("andthen"),
            Box::new(Descr::Symbol(" atom% ".into())),
            Box::new(Descr::UnicodeSymbol("atom%".into(), "other%".into(), true)),
        ),
    );
    declaration.scope = Some(name("Library"));
    let rows = registrations(
        &name("Library"),
        &module(vec![declaration.clone()]),
        &[],
        &BTreeMap::new(),
        &mut meter(),
    )
    .unwrap();
    assert_eq!(
        rows,
        vec![
            ParserEntry {
                scope: declaration.scope.clone(),
                kind: ParserEntryKind::Token("atom%".into()),
            },
            ParserEntry {
                scope: declaration.scope.clone(),
                kind: ParserEntryKind::Token("atom%".into()),
            },
            ParserEntry {
                scope: declaration.scope.clone(),
                kind: ParserEntryKind::Token("other%".into()),
            },
            ParserEntry {
                scope: None,
                kind: ParserEntryKind::Kind(declaration.decl.clone()),
            },
            ParserEntry {
                scope: declaration.scope,
                kind: ParserEntryKind::Parser {
                    category: name("term"),
                    declaration: declaration.decl,
                    priority: 1234,
                },
            },
        ]
    );
}

#[test]
fn kind_collision_vectors_keep_insertion_order_until_the_fourth_key() {
    let mut colliding = Vec::new();
    let mut second_slots = BTreeSet::new();
    let mut first_slot = None;
    for index in 0..10_000 {
        let candidate = Name::str(name("Kinds"), format!("k{index}"));
        let first = candidate.hash() & 31;
        let second = (candidate.hash() >> 5) & 31;
        if first_slot.is_none() {
            first_slot = Some(first);
        }
        if Some(first) == first_slot && second_slots.insert(second) {
            colliding.push(candidate);
            if colliding.len() == 4 {
                break;
            }
        }
    }
    assert_eq!(colliding.len(), 4);
    colliding.sort_by_key(|kind| std::cmp::Reverse((kind.hash() >> 5) & 31));
    let mut events = colliding[..3].to_vec();
    events.push(colliding[0].clone());
    assert_eq!(ordered_kinds(events, &mut meter()).unwrap(), colliding[..3]);
    let mut expanded = colliding.clone();
    expanded.sort_by_key(|kind| (kind.hash() >> 5) & 31);
    assert_eq!(ordered_kinds(colliding, &mut meter()).unwrap(), expanded);
}

#[test]
fn constant_alias_collectors_cover_the_grammar_and_preserve_kind_traversal() {
    let expected: BTreeSet<_> = fln_parse::reference_tokens::GRAMMAR_CENSUS
        .lines()
        .filter_map(|line| {
            let mut fields = line.strip_prefix("parser-alias\t")?.split('\t');
            let alias = fields.next()?;
            (fields.next()? == "const").then_some(alias)
        })
        .collect();
    let aliases = alias_collectors().unwrap();
    assert!(!expected.is_empty());
    assert_eq!(aliases.keys().copied().collect::<BTreeSet<_>>(), expected);
    let module = name("Library");
    let mut meter = meter();
    let mut collector = Collector {
        module: &module,
        descriptions: BTreeMap::new(),
        active: BTreeSet::new(),
        meter: &mut meter,
    };
    for (alias, row) in aliases {
        let info = collector.descr(&Descr::Const(name(alias)), 0).unwrap();
        assert_eq!(info.tokens.join(" "), row.tokens, "{alias}");
        let kinds = ordered_kinds(info.kinds, collector.meter).unwrap();
        let expected: Vec<_> = row
            .kinds
            .split_ascii_whitespace()
            .map(|key| Name::from_components(key.split('.')))
            .collect();
        assert_eq!(kinds, expected, "{alias}");
    }
    let block = collector.descr(&Descr::Const(name("doSeq")), 0).unwrap();
    assert_eq!(block.tokens.iter().filter(|s| *s == ";").count(), 2);
    assert!(block.kinds.contains(&Name::from_components([
        "Lean", "Parser", "Term", "doSeq", "pseudo", "antiquot",
    ])));
    let doc = collector
        .descr(&Descr::Const(name("plainDocComment")), 0)
        .unwrap();
    assert_eq!(doc.tokens, ["$", "$", "_", "(", ")", ":", "/--"]);
    assert!(doc.kinds.contains(&Name::from_components([
        "Lean", "Doc", "Parser", "Inline", "bold",
    ])));
}

#[test]
fn layout_checks_add_no_tokens_or_kinds_to_a_registration() {
    let module = name("Layout");
    let mut meter = meter();
    let mut collector = Collector {
        module: &module,
        descriptions: BTreeMap::new(),
        active: BTreeSet::new(),
        meter: &mut meter,
    };
    for alias in [
        "ws",
        "noWs",
        "linebreak",
        "colGt",
        "colGe",
        "colEq",
        "lineEq",
    ] {
        let checked = Descr::Binary(
            name("andthen"),
            Box::new(Descr::Symbol("$".into())),
            Box::new(Descr::Const(name(alias))),
        );
        let info = collector.descr(&checked, 0).unwrap();
        assert_eq!(info.tokens, ["$"]);
        assert!(info.kinds.is_empty());
    }
    assert!(
        collector
            .descr(&Descr::Const(Name::from_components(["Other", "ws"])), 0)
            .is_err()
    );
}

#[test]
fn term_hole_alias_collects_the_pinned_literal_and_antiquotation() {
    let module = name("Library");
    let mut meter = meter();
    let mut collector = Collector {
        module: &module,
        descriptions: BTreeMap::new(),
        active: BTreeSet::new(),
        meter: &mut meter,
    };
    let info = collector.descr(&Descr::Const(name("hole")), 0).unwrap();
    // ParserAttribute.add visits collectTokens [] and then (collectKinds {}).forM.
    // PersistentHashMap.toList would reverse the latter order.
    assert_eq!(info.tokens, ["$", "$", "_", "(", ")", ":", "_"]);
    assert_eq!(
        ordered_kinds(info.kinds, collector.meter).unwrap(),
        [
            name("antiquotName"),
            name("antiquotNestedExpr"),
            Name::from_components(["Lean", "Parser", "Term", "hole", "antiquot"]),
            Name::from_components(["Lean", "Parser", "Term", "hole"]),
        ]
    );
    assert!(
        collector
            .descr(&Descr::Const(Name::from_components(["Other", "hole"])), 0)
            .is_err()
    );
}

#[test]
fn aliases_expand_their_exact_antiquotation_collectors_without_registering_the_alias() {
    let mut alias = declaration(
        "word",
        Descr::NodeWithAntiquot(
            "word".into(),
            Name::from_components(["Library", "word"]),
            Box::new(Descr::Symbol("word%".into())),
        ),
    );
    // An abbreviation's ParserDescr is the nodeWithAntiquot itself.
    alias.category = None;
    if let Descr::Node { body, .. } = alias.descr {
        alias.descr = *body;
    }
    let exported = declaration("useWord", Descr::Parser(alias.decl.clone()));
    let imported = BTreeMap::from([(alias.decl.clone(), alias.clone())]);
    let rows = registrations(
        &name("Library"),
        &module(vec![exported.clone()]),
        &[],
        &imported,
        &mut meter(),
    )
    .unwrap();
    let tokens: Vec<_> = rows
        .iter()
        .filter_map(|entry| match &entry.kind {
            ParserEntryKind::Token(token) => Some(token.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(tokens, ["$", "$", "_", "(", ")", ":", "word%"]);
    let kinds: BTreeSet<_> = rows
        .iter()
        .filter_map(|entry| match &entry.kind {
            ParserEntryKind::Kind(kind) => Some(kind.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        kinds,
        BTreeSet::from([
            name("antiquotName"),
            name("antiquotNestedExpr"),
            alias.decl.clone(),
            Name::str(alias.decl, "antiquot"),
            exported.decl.clone(),
        ])
    );
    assert_eq!(
        rows.iter()
            .filter(|row| matches!(row.kind, ParserEntryKind::Parser { .. }))
            .count(),
        1
    );
    assert!(matches!(&rows.last().unwrap().kind,
        ParserEntryKind::Parser { declaration, .. } if declaration == &exported.decl));
}

#[test]
fn flattened_aliases_retain_only_used_static_helpers_for_override_checks() {
    // These are data products for the producer walk, not import receipts.
    // The real receipt/admission door is covered by alias_source_tests.
    let first = declaration("firstAlias", Descr::Symbol("first%".into()));
    let second = declaration("secondAlias", Descr::Symbol("second%".into()));
    let unused = declaration("unusedAlias", Descr::Symbol("unused%".into()));
    let helper = Name::from_components(["Dependency", "helper"]);
    let unused_helper = Name::from_components(["Dependency", "unusedHelper"]);
    let imported = [first.clone(), second.clone(), unused.clone()]
        .into_iter()
        .map(|declaration| (declaration.decl.clone(), declaration))
        .collect();
    let dependencies = BTreeMap::from([
        (
            first.decl.clone(),
            BTreeSet::from([second.decl.clone(), helper.clone()]),
        ),
        (second.decl.clone(), BTreeSet::from([helper.clone()])),
        (unused.decl.clone(), BTreeSet::from([unused_helper.clone()])),
    ]);
    let own = module(vec![declaration(
        "useAliases",
        Descr::Binary(
            name("andthen"),
            Box::new(Descr::Parser(first.decl.clone())),
            Box::new(Descr::Parser(second.decl.clone())),
        ),
    )]);
    let producers = code_producers(
        &name("Library"),
        &own,
        &imported,
        &dependencies,
        &mut meter(),
    )
    .unwrap();
    assert_eq!(
        producers,
        BTreeSet::from([
            own.declarations[0].decl.clone(),
            first.decl.clone(),
            second.decl.clone(),
            helper,
        ]),
    );
    assert!(!producers.contains(&unused.decl));
    assert!(!producers.contains(&unused_helper));
    let mut bounded = meter();
    bounded.limits.max_work = 1;
    assert!(matches!(
        code_producers(
            &name("Library"),
            &own,
            &imported,
            &dependencies,
            &mut bounded
        ),
        Err(SourceModuleCheckError::Limit { .. })
    ));
}

#[test]
fn repetition_registers_splice_tokens_and_kinds_in_pinned_composition_order() {
    let repeated = declaration(
        "manyAtoms",
        Descr::Unary(name("many1"), Box::new(Descr::Symbol("item%".into()))),
    );
    let rows = registrations(
        &name("Library"),
        &module(vec![repeated]),
        &[],
        &BTreeMap::new(),
        &mut meter(),
    )
    .unwrap();
    let tokens: Vec<_> = rows
        .iter()
        .filter_map(|row| match &row.kind {
            ParserEntryKind::Token(token) => Some(token.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(tokens, ["$", "$", "[", "]", "*", "item%", "*"]);
    assert!(
        rows.iter()
            .any(|row| row.kind == ParserEntryKind::Kind(name("null")))
    );
    assert!(rows.iter().any(|row| {
        row.kind == ParserEntryKind::Kind(Name::str(name("many"), "antiquot_scope"))
    }));
}

#[test]
fn tokens_use_the_pinned_four_character_whitespace_predicate() {
    assert_eq!(trim_symbol(" \t\r\nvalue \n"), "value");
    assert_eq!(trim_symbol("\u{b}value\u{c}"), "\u{b}value\u{c}");
    assert_eq!(trim_symbol("\u{a0}value\u{a0}"), "\u{a0}value\u{a0}");
    let token = declaration("nonAscii", Descr::Symbol("\u{a0}value\u{a0}".into()));
    let rows = registrations(
        &name("Library"),
        &module(vec![token]),
        &[],
        &BTreeMap::new(),
        &mut meter(),
    )
    .unwrap();
    assert_eq!(
        rows[0].kind,
        ParserEntryKind::Token("\u{a0}value\u{a0}".into())
    );
}

#[test]
fn unsupported_aliases_missing_receipts_and_cycles_are_capability_refusals() {
    for body in [
        Descr::Const(name("unknownParser")),
        Descr::Unary(
            Name::from_components(["Other", "group"]),
            Box::new(Descr::Symbol("x".into())),
        ),
        Descr::Binary(
            name("unknownCombine"),
            Box::new(Descr::Symbol("x".into())),
            Box::new(Descr::Symbol("y".into())),
        ),
        Descr::Parser(Name::from_components(["Missing", "alias"])),
        Descr::Node {
            kind: Name::anonymous(),
            prec: 0,
            body: Box::new(Descr::Symbol("x".into())),
        },
        Descr::Symbol(" \t\r\n".into()),
    ] {
        capability(
            registrations(
                &name("Library"),
                &module(vec![declaration("bad", body)]),
                &[],
                &BTreeMap::new(),
                &mut meter(),
            )
            .unwrap_err(),
        );
    }
    let recursive_name = Name::from_components(["Library", "recursive"]);
    let recursive = declaration("recursive", Descr::Parser(recursive_name));
    capability(
        registrations(
            &name("Library"),
            &module(vec![recursive]),
            &[],
            &BTreeMap::new(),
            &mut meter(),
        )
        .unwrap_err(),
    );
}

#[test]
fn registration_work_bytes_and_recursive_alias_expansion_remain_bounded() {
    let own = module(vec![declaration(
        "bounded",
        Descr::Symbol("bounded%".into()),
    )]);
    let mut bounded = meter();
    bounded.limits.max_work = 2;
    assert!(matches!(
        registrations(&name("Library"), &own, &[], &BTreeMap::new(), &mut bounded),
        Err(SourceModuleCheckError::Limit { .. })
    ));
    let mut bounded = meter();
    bounded.limits.max_extension_bytes = 0;
    assert!(matches!(
        registrations(&name("Library"), &own, &[], &BTreeMap::new(), &mut bounded),
        Err(SourceModuleCheckError::Limit { .. })
    ));
    let mut nested = Descr::Symbol("leaf%".into());
    for _ in 0..=MAX_DEPTH {
        nested = Descr::Unary(name("group"), Box::new(nested));
    }
    assert!(matches!(
        registrations(
            &name("Library"),
            &module(vec![declaration("deep", nested)]),
            &[],
            &BTreeMap::new(),
            &mut meter(),
        ),
        Err(SourceModuleCheckError::Limit {
            resource: "parser registration depth",
            ..
        })
    ));
}

#[test]
fn categories_precede_their_quotations_and_keep_source_order_with_attribute_builders() {
    // Qualified source names have separate components. The collector's helper
    // deliberately constructs a single leaf for parser-combinator spellings.
    let name = |value: &str| Name::from_components(value.split('.'));
    let categories = [
        ArtifactCategory {
            category: name("Zebra.expr"),
            declaration: name("Lean.Parser.Category.Zebra.expr"),
            behavior: IdentBehavior::Both,
            quotation: name("Library.Zebra.expr.quot"),
        },
        ArtifactCategory {
            category: name("Alpha.expr"),
            declaration: name("Lean.Parser.Category.Alpha.expr"),
            behavior: IdentBehavior::Symbol,
            quotation: name("Library.Alpha.expr.quot"),
        },
    ];
    let own = module(vec![
        declaration("before", Descr::Symbol("before%".into())),
        declaration("Zebra.expr.quot", Descr::Cat(name("Zebra.expr"), 0)),
        declaration("between", Descr::Symbol("between%".into())),
        declaration("Alpha.expr.quot", Descr::Cat(name("Alpha.expr"), 0)),
    ]);
    // The helper's spelling is one leaf; use the real structural quotation names.
    let mut own = own;
    for (index, category) in [(1, &categories[0]), (3, &categories[1])] {
        let declaration = Arc::make_mut(&mut own.declarations[index]);
        declaration.decl = category.quotation.clone();
        if let Descr::Node { kind, .. } = &mut declaration.descr {
            *kind = category.quotation.clone();
        }
    }
    let rows = registrations(
        &name("Library"),
        &own,
        &categories,
        &BTreeMap::new(),
        &mut meter(),
    )
    .unwrap();
    let events: Vec<_> = rows
        .iter()
        .filter_map(|row| match &row.kind {
            ParserEntryKind::Category {
                category, behavior, ..
            } => Some((category.clone(), Some(*behavior))),
            ParserEntryKind::Parser { declaration, .. } => Some((declaration.clone(), None)),
            _ => None,
        })
        .collect();
    assert_eq!(
        events,
        vec![
            (name("Library.before"), None),
            (name("Zebra.expr"), Some(LeadingIdentBehavior::Both)),
            (name("Library.Zebra.expr.quot"), None),
            (name("Library.between"), None),
            (name("Alpha.expr"), Some(LeadingIdentBehavior::Symbol)),
            (name("Library.Alpha.expr.quot"), None),
        ],
    );
    let attributes = category_attributes(&name("Library"), &categories, &mut meter()).unwrap();
    assert_eq!(
        attributes,
        vec![
            ParserAttributeEntry {
                attribute: name("Zebra.expr_parser"),
                category: name("Zebra.expr"),
                declaration: name("Lean.Parser.Category.Zebra.expr"),
            },
            ParserAttributeEntry {
                attribute: name("Alpha.expr_parser"),
                category: name("Alpha.expr"),
                declaration: name("Lean.Parser.Category.Alpha.expr"),
            },
        ],
    );
    let reversed = [categories[1].clone(), categories[0].clone()];
    capability(
        registrations(
            &name("Library"),
            &own,
            &reversed,
            &BTreeMap::new(),
            &mut meter(),
        )
        .unwrap_err(),
    );
    let mut bounded = meter();
    bounded.limits.max_extension_bytes = 0;
    assert!(matches!(
        category_attributes(&name("Library"), &categories, &mut bounded),
        Err(SourceModuleCheckError::Limit { .. })
    ));
}

#[test]
fn hygiene_info_collects_its_ordinary_kind_before_antiquotation_kinds() {
    let owner = name("Library");
    let mut metered = meter();
    let mut collector = Collector {
        module: &owner,
        descriptions: BTreeMap::new(),
        active: BTreeSet::new(),
        meter: &mut metered,
    };
    let info = collector
        .descr(&Descr::Const(name("hygieneInfo")), 0)
        .unwrap();
    assert_eq!(info.tokens, ["$", "$", "_", "(", ")", ":"]);
    assert_eq!(
        info.kinds,
        vec![
            name("hygieneInfo"),
            name("antiquotName"),
            name("antiquotNestedExpr"),
            Name::str(name("hygieneInfo"), "antiquot"),
        ]
    );
}
