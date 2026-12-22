use super::super::tests::{declare, grammar, parses};
use super::*;

fn normalized(file: &FileGrammar) -> NativeSyntaxModule {
    let mut module = file.export_native().unwrap();
    module.declarations = module
        .declarations
        .iter()
        .map(|declaration| Arc::new(file.preserve_parser_references(declaration).unwrap()))
        .collect();
    module
}

fn references(description: &Descr) -> Vec<Name> {
    let mut pending = vec![description];
    let mut names = Vec::new();
    while let Some(description) = pending.pop() {
        match description {
            Descr::Parser(name) => names.push(name.clone()),
            Descr::Unary(_, body)
            | Descr::Node { body, .. }
            | Descr::TrailingNode { body, .. }
            | Descr::NodeWithAntiquot(_, _, body) => pending.push(body),
            Descr::Binary(_, left, right) => {
                pending.push(right);
                pending.push(left);
            }
            Descr::SepBy { item, parser, .. } => {
                pending.push(parser);
                pending.push(item);
            }
            _ => {}
        }
    }
    names
}

fn abbreviation(name: &str, body: Descr) -> Arc<SyntaxDecl> {
    let name = Name::from_components([name]);
    Arc::new(SyntaxDecl {
        module: Name::from_components(["Library"]),
        decl: name.clone(),
        category: None,
        leading: true,
        priority: 0,
        scope: None,
        descr: Descr::NodeWithAntiquot(name.to_display_string(), name, Box::new(body)),
    })
}

#[test]
fn parser_choices_keep_distinct_constant_references() {
    let mut library = grammar("Library");
    declare(&mut library, "namespace N");
    declare(&mut library, "syntax left := \"leftToken\"");
    declare(&mut library, "syntax right := \"rightToken\"");
    for owner in ["pick", "other"] {
        let source =
            format!("public meta def {owner} := left.binary `orelse (right.binary `orelse left)");
        let parsed = library.parse_source_command(source.as_bytes()).unwrap();
        let (name, term, public) = FileGrammar::parser_choice_definition(parsed.syntax()).unwrap();
        assert!(public);
        library
            .declare_parser_choice(name, term, |_, _| true)
            .unwrap()
            .unwrap();
    }
    declare(&mut library, "syntax pair := pick other");
    declare(
        &mut library,
        "syntax (name := wrapped) \"wrapped \" pair : term",
    );
    let logical = normalized(&library);
    let n = |leaf| Name::from_components(["N", leaf]);
    assert_eq!(
        references(&logical.declarations[2].descr),
        [n("left"), n("right"), n("left")]
    );
    assert_eq!(
        references(&logical.declarations[4].descr),
        [n("pick"), n("other")]
    );
    let mut consumer = grammar("Consumer");
    consumer.import_native(&logical).unwrap();
    for input in ["leftToken rightToken", "rightToken leftToken"] {
        let source = format!("def test := wrapped {input}");
        assert!(parses(&library, &source));
        assert!(parses(&consumer, &source));
    }
    assert!(!parses(&consumer, "def test := wrapped leftToken"));
}

#[test]
fn malformed_or_unresolved_choices_never_install_a_parser() {
    let mut file = grammar("Choices");
    declare(&mut file, "syntax first := \"one%\"");
    let before = normalized(&file);
    for source in [
        "private meta def pick := first.binary `orelse first",
        "meta def pick (x : Nat) := first.binary `orelse first",
        "def pick := first.binary `orelse first",
    ] {
        let parsed = file.parse_source_command(source.as_bytes()).unwrap();
        assert!(FileGrammar::parser_choice_definition(parsed.syntax()).is_none());
    }
    for (body, shadow) in [
        ("first.binary `orelse absent", false),
        ("first.binary `andthen first", false),
        ("first.binary `orelse first", true),
        ("first.binary `orelse first extra", false),
    ] {
        let source = format!("meta def pick := {body}");
        let parsed = file.parse_source_command(source.as_bytes()).unwrap();
        let (name, term, _) = FileGrammar::parser_choice_definition(parsed.syntax()).unwrap();
        let result =
            file.declare_parser_choice(name, term, |_, target| !shadow || target.is_some());
        assert!(!matches!(result, Ok(Some(_))), "{source}");
        assert_eq!(normalized(&file), before);
    }
    // Repeated sharing can exceed the expansion budget with a tiny input.
    let mut prior = "first".to_owned();
    for i in 0..=MAX_DESCR_DEPTH {
        let source = format!("meta def p{i} := {prior}.binary `orelse {prior}");
        let parsed = file.parse_source_command(source.as_bytes()).unwrap();
        let (name, term, _) = FileGrammar::parser_choice_definition(parsed.syntax()).unwrap();
        let before = file.declared.len();
        match file.declare_parser_choice(name, term, |_, _| true) {
            Ok(Some(_)) => prior = format!("p{i}"),
            Err(error) => {
                assert!(error.ends_with("past the budget"), "{error}");
                assert_eq!(file.declared.len(), before);
                assert!(!file.abbreviations.contains_key(name));
                assert!(!file.constants.contains(name));
                return;
            }
            Ok(None) => panic!("lost the choice shape"),
        }
    }
    panic!("unbounded parser expansion");
}

#[test]
fn logical_alias_edges_survive_imports_while_runtime_parsers_remain_expanded() {
    let mut library = grammar("Library");
    for source in [
        "namespace N",
        "syntax piece := \"atom\"",
        "syntax pair := piece piece",
        "syntax (name := wrapped) \"wrapped \" pair : term",
        "end N",
    ] {
        declare(&mut library, source);
    }
    let runtime = library.export_native().unwrap();
    let logical = normalized(&library);
    let piece = Name::from_components(["N", "piece"]);
    let pair = Name::from_components(["N", "pair"]);
    assert_eq!(logical.declarations[0], runtime.declarations[0]);
    assert_eq!(
        references(&logical.declarations[1].descr),
        [piece.clone(), piece]
    );
    assert_eq!(
        references(&logical.declarations[2].descr).as_slice(),
        std::slice::from_ref(&pair),
    );
    assert!(
        runtime
            .declarations
            .iter()
            .all(|declaration| references(&declaration.descr).is_empty())
    );
    assert!(parses(&library, "def x := wrapped atom atom"));

    let mut consumer = grammar("Consumer");
    consumer.import_native(&logical).unwrap();
    assert_eq!(
        consumer.native_imported,
        [Arc::clone(&runtime.declarations[2])]
    );
    assert_eq!(consumer.abbreviations[&pair], runtime.declarations[1].descr);
    assert!(parses(&consumer, "def x := wrapped atom atom"));
    assert!(consumer.export_native().unwrap().is_empty());

    // Successors use the registered data even though their logical declarations
    // only refer to opaque imported aliases by name.
    declare(&mut consumer, "open N");
    declare(
        &mut consumer,
        "syntax (name := again) \"again \" pair : term",
    );
    let successor = normalized(&consumer);
    assert_eq!(references(&successor.declarations[0].descr), [pair]);
    let mut fresh = grammar("Fresh");
    fresh.import_native(&logical).unwrap();
    fresh.import_native(&successor).unwrap();
    assert!(parses(&fresh, "def x := again atom atom"));
}

#[test]
fn literal_alternative_nodes_remain_data_and_matching_alias_kinds_require_exact_values() {
    let mut file = grammar("Library");
    declare(&mut file, "syntax choice := \"left\" <|> \"right\"");
    let exported = file.export_native().unwrap();
    assert_eq!(normalized(&file).declarations, exported.declarations);
    declare(
        &mut file,
        "syntax (name := wrapped) \"wrapped \" choice : term",
    );
    let wrapped = file.export_native().unwrap().declarations[1].clone();
    assert_eq!(
        references(&file.preserve_parser_references(&wrapped).unwrap().descr),
        [Name::from_components(["choice"])]
    );
    let mut forged = wrapped.as_ref().clone();
    let Descr::Node { body, .. } = &mut forged.descr else {
        panic!("leading syntax has a node root")
    };
    **body = Descr::NodeWithAntiquot(
        "choice".into(),
        Name::from_components(["choice"]),
        Box::new(Descr::Symbol("different".into())),
    );
    assert_eq!(
        file.preserve_parser_references(&forged),
        Err("a native parser alias differs from its registered description")
    );
    assert!(parses(&file, "def x := wrapped left"));
    assert!(parses(&file, "def x := wrapped right"));
}

#[test]
fn missing_forward_and_self_references_refuse_before_any_import_mutation() {
    let base = abbreviation("first", Descr::Symbol("first".into()));
    let dependent = abbreviation("second", Descr::Parser(base.decl.clone()));
    let mut valid = NativeSyntaxModule {
        declarations: vec![Arc::clone(&base), Arc::clone(&dependent)],
        ..NativeSyntaxModule::default()
    };
    let category = Name::from_components(["fresh"]);
    valid
        .categories
        .insert(category.clone(), IdentBehavior::Default);
    for invalid in [
        vec![Arc::clone(&dependent)],
        vec![Arc::clone(&dependent), Arc::clone(&base)],
        vec![abbreviation("first", Descr::Parser(base.decl.clone()))],
    ] {
        let mut consumer = grammar("Consumer");
        let generation = consumer.generation;
        let mut module = valid.clone();
        module.declarations = invalid;
        assert_eq!(
            consumer.import_native(&module),
            Err("a native parser reference has no earlier syntax abbreviation")
        );
        assert_eq!(consumer.generation, generation);
        assert!(!consumer.categories.contains_key(&category));
        assert!(!consumer.constants.contains(&base.decl));
        assert!(!consumer.abbreviations.contains_key(&dependent.decl));
        assert!(consumer.native_imported.is_empty());
        consumer.import_native(&valid).unwrap();
        assert!(consumer.categories.contains_key(&category));
        assert!(consumer.native_abbreviations.contains(&dependent.decl));
    }
}

#[test]
fn cyclic_registry_references_and_invalid_abbreviation_roots_are_refused_atomically() {
    let first = Name::from_components(["first"]);
    let second = Name::from_components(["second"]);
    let mut consumer = grammar("Consumer");
    consumer
        .abbreviations
        .insert(first.clone(), Descr::Parser(second.clone()));
    consumer
        .abbreviations
        .insert(second, Descr::Parser(first.clone()));
    let alias = abbreviation("third", Descr::Parser(first));
    let generation = consumer.generation;
    let mut module = NativeSyntaxModule {
        declarations: vec![Arc::clone(&alias)],
        ..NativeSyntaxModule::default()
    };
    assert_eq!(
        consumer.import_native(&module),
        Err("cyclic native parser abbreviation references")
    );
    assert_eq!(consumer.generation, generation);
    assert!(!consumer.constants.contains(&alias.decl));
    Arc::make_mut(&mut module.declarations[0]).descr = Descr::Symbol("third".into());
    assert_eq!(
        consumer.import_native(&module),
        Err("an imported syntax abbreviation has no matching root node")
    );
    assert_eq!(consumer.generation, generation);
    module.declarations[0] = abbreviation("third", Descr::Symbol("third".into()));
    consumer.import_native(&module).unwrap();
}

#[test]
fn expanded_aliases_share_work_depth_and_byte_limits_before_publication() {
    let mut deep = Descr::Symbol("leaf".into());
    for _ in 0..=MAX_DESCR_DEPTH {
        deep = Descr::Unary(Name::from_components(["group"]), Box::new(deep));
    }
    let mut wide = Descr::Symbol("leaf".into());
    for _ in 0..12 {
        wide = Descr::Binary(
            Name::from_components(["andthen"]),
            Box::new(wide.clone()),
            Box::new(wide),
        );
    }
    for (body, reason) in [
        (deep, "native parser description depth past the budget"),
        (wide, "native parser description work past the budget"),
        (
            Descr::Symbol("x".repeat(MAX_DESCRIPTION_BYTES + 1)),
            "native parser description bytes past the budget",
        ),
    ] {
        let mut consumer = grammar("Consumer");
        let generation = consumer.generation;
        let mut module = NativeSyntaxModule {
            declarations: vec![
                abbreviation("good", Descr::Symbol("good".into())),
                abbreviation("oversized", body),
            ],
            ..NativeSyntaxModule::default()
        };
        assert_eq!(consumer.import_native(&module), Err(reason));
        assert_eq!(consumer.generation, generation);
        assert!(
            !consumer
                .abbreviations
                .contains_key(&module.declarations[0].decl)
        );
        assert!(!consumer.constants.contains(&module.declarations[1].decl));
        assert_eq!(
            consumer.preserve_parser_references(&module.declarations[1]),
            Err(reason)
        );
        module.declarations[1] = abbreviation("oversized", Descr::Symbol("small".into()));
        consumer.import_native(&module).unwrap();
    }
}
