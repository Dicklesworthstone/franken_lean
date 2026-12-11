//! Isolated importer ownership/budget models, using the parent codec fixtures.
//! These synthetic module markers and phase-name inputs do not establish source
//! authority; the artifact alias-source test separately checks real admission,
//! metaExt retention, opacity, downstream publication and physical reimport.

use super::*;
use crate::source_check::modules::ImportedMetaAnnotations;

fn alias_body(owner: &str, body: Expr) -> Expr {
    app(
        "Lean.ParserDescr.nodeWithAntiquot",
        [text(owner), literal_name(owner), body],
    )
}

fn symbol(value: &str) -> Expr {
    app("Lean.ParserDescr.symbol", [text(value)])
}

fn prepare(
    modules: &[&CheckedOleanModule],
    environment: &Environment,
    selected: &[&str],
    tagged: &[&str],
    limits: ParserRegistryLimits,
) -> Result<RegisteredParsers, ParserRegistrationError> {
    let inputs: Vec<_> = modules
        .iter()
        .map(|checked| ParserRegistrationModule {
            checked,
            extensions: &[],
        })
        .collect();
    RegisteredParsers::prepare_source(
        &inputs,
        &Engine::from_environment(environment.clone()),
        limits,
        &selected.iter().map(|selected| name(selected)).collect(),
        &ImportedMetaAnnotations {
            names: tagged.iter().map(|tagged| name(tagged)).collect(),
            work: tagged.len(),
            bytes: tagged.iter().map(|tagged| tagged.len()).sum(),
        },
        None,
    )
}

#[test]
fn alias_only_module_retains_receipt_without_fabricating_registration_rows() {
    let owner = checked(
        "A",
        &[definition(
            "A.piece",
            parsers::PARSER_DESCR_TYPE,
            alias_body("A.piece", symbol("piece%")),
        )],
        &[],
    );
    let environment = environment(&[&owner]);
    let registry = prepare(
        &[&owner],
        &environment,
        &["A"],
        &["A.piece"],
        ParserRegistryLimits::default(),
    )
    .unwrap();
    let prepared = &registry.modules[&name("A")];
    assert!(prepared.syntax.is_empty());
    let alias = &prepared.aliases[&name("A.piece")].source;
    assert_eq!(alias.owner().base.name, name("A.piece"));
    let declaration = alias.declaration();
    assert_eq!(declaration.module, name("A"));
    assert_eq!(declaration.category, None);
    assert_eq!(declaration.scope, None);
    assert!(declaration.leading);
    assert!(matches!(
        &declaration.descr,
        Descr::NodeWithAntiquot(_, kind, body)
            if *kind == name("A.piece")
                && matches!(body.as_ref(), Descr::Symbol(value) if value == "piece%")
    ));
    let engine = projected_engine(environment, &[name("A")]);
    assert!(
        registry
            .project_imports(&[name("A")], &engine)
            .unwrap()
            .is_empty(),
        "the public registration-only API cannot grant abbreviation authority",
    );
}

#[test]
fn selection_phase_and_exact_root_identity_are_independent_alias_requirements() {
    let owner = checked(
        "A",
        &[
            definition(
                "A.selected",
                parsers::PARSER_DESCR_TYPE,
                alias_body("A.selected", symbol("selected%")),
            ),
            definition(
                "A.untagged",
                parsers::PARSER_DESCR_TYPE,
                alias_body("A.untagged", symbol("untagged%")),
            ),
            definition(
                "A.counterfeit",
                parsers::PARSER_DESCR_TYPE,
                alias_body("A.someoneElse", symbol("counterfeit%")),
            ),
        ],
        &[],
    );
    let environment = environment(&[&owner]);
    let tagged = ["A.selected", "A.counterfeit"];
    let registry = prepare(
        &[&owner],
        &environment,
        &["A"],
        &tagged,
        ParserRegistryLimits::default(),
    )
    .unwrap();
    assert_eq!(
        registry.modules[&name("A")]
            .aliases
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([name("A.selected")]),
    );
    let unselected = prepare(
        &[&owner],
        &environment,
        &[],
        &tagged,
        ParserRegistryLimits::default(),
    )
    .unwrap();
    assert!(unselected.modules[&name("A")].aliases.is_empty());
}

fn helper_modules() -> (CheckedOleanModule, CheckedOleanModule) {
    let helper = checked(
        "Helpers",
        &[
            definition("Helpers.leaf", "String", text("not evaluated")),
            definition("Helpers.forward", "String", c("Helpers.leaf")),
            definition("Helpers.replacement", "String", text("replacement")),
            definition(
                "Helpers.piece",
                parsers::PARSER_DESCR_TYPE,
                Expr::let_e(
                    name("ignored"),
                    c("String"),
                    c("Helpers.forward"),
                    alias_body("Helpers.piece", symbol("helper%")),
                    true,
                ),
            ),
        ],
        &[],
    );
    let owner = checked(
        "A",
        &[definition(
            "A.piece",
            parsers::PARSER_DESCR_TYPE,
            alias_body("A.piece", reference("Helpers.piece")),
        )],
        &["Helpers"],
    );
    (helper, owner)
}

#[test]
fn named_parser_edges_retain_discarded_helpers_and_their_transitive_bodies() {
    let (helper, owner) = helper_modules();
    let environment = environment(&[&helper, &owner]);
    let registry = prepare(
        &[&helper, &owner],
        &environment,
        &["A"],
        &["A.piece"],
        ParserRegistryLimits::default(),
    )
    .unwrap();
    assert!(registry.modules[&name("Helpers")].aliases.is_empty());
    let prepared = &registry.modules[&name("A")].aliases[&name("A.piece")];
    for dependency in [
        "A.piece",
        "Helpers.piece",
        "Helpers.forward",
        "Helpers.leaf",
    ] {
        assert!(
            prepared
                .source
                .code_dependencies()
                .contains(&name(dependency)),
            "static dependency {dependency} was lost during pure-data reduction",
        );
        assert_eq!(
            prepared.bindings.get(&name(dependency)),
            environment.find(&name(dependency)),
        );
    }
}

#[test]
fn all_executable_overrides_refuse_on_unselected_discarded_transitive_helpers() {
    use fln_elab::externs::ExternEntry;

    let (helper, owner) = helper_modules();
    let environment = environment(&[&helper, &owner]);
    let changed = [
        fln_elab::externs::register(
            &environment,
            &name("Helpers.leaf"),
            vec![ExternEntry::Standard {
                backend: Name::anonymous(),
                symbol: "changed_helper".into(),
            }],
        )
        .unwrap(),
        fln_elab::implemented_by::register(
            &environment,
            &name("Helpers.leaf"),
            &name("Helpers.replacement"),
        )
        .unwrap(),
        fln_elab::noncomputable::register(&environment, &name("Helpers.leaf")).unwrap(),
    ];
    for environment in changed {
        let error = prepare(
            &[&helper, &owner],
            &environment,
            &["A"],
            &["A.piece"],
            ParserRegistryLimits::default(),
        )
        .unwrap_err();
        assert!(matches!(
            error,
            ParserRegistrationError::Owner { declaration, reason, .. }
                if declaration == name("Helpers.leaf")
                    && reason == "parser abbreviation dependency has an executable override"
        ));
    }
}

#[test]
fn initialization_of_an_unselected_transitive_helper_refuses_preparation() {
    let (helper, owner) = helper_modules();
    let environment = environment(&[&helper, &owner]);
    let mut engine = Engine::from_environment(environment);
    // This private boundary fixture models the importer's retained initializer
    // set; source callers cannot supply a replacement initializer registry.
    engine.runtime_initializers = Arc::new(BTreeSet::from([name("Helpers.leaf")]));
    let inputs = [
        ParserRegistrationModule {
            checked: &helper,
            extensions: &[],
        },
        ParserRegistrationModule {
            checked: &owner,
            extensions: &[],
        },
    ];
    let error = RegisteredParsers::prepare_source(
        &inputs,
        &engine,
        ParserRegistryLimits::default(),
        &BTreeSet::from([name("A")]),
        &ImportedMetaAnnotations {
            names: BTreeSet::from([name("A.piece")]),
            work: 1,
            bytes: "A.piece".len(),
        },
        None,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ParserRegistrationError::Owner { declaration, reason, .. }
            if declaration == name("Helpers.leaf")
                && reason == "parser abbreviation dependency requires runtime initialization"
    ));
}

#[test]
fn static_helper_uses_its_own_import_world_not_the_consumers_wider_world() {
    let hidden = checked(
        "Hidden",
        &[definition("Hidden.value", "String", text("hidden"))],
        &[],
    );
    let helper = checked(
        "Helpers",
        &[definition(
            "Helpers.piece",
            parsers::PARSER_DESCR_TYPE,
            Expr::let_e(
                name("ignored"),
                c("String"),
                c("Hidden.value"),
                alias_body("Helpers.piece", symbol("helper%")),
                true,
            ),
        )],
        &[],
    );
    let owner = checked(
        "A",
        &[definition(
            "A.piece",
            parsers::PARSER_DESCR_TYPE,
            alias_body("A.piece", reference("Helpers.piece")),
        )],
        &["Hidden", "Helpers"],
    );
    let environment = environment(&[&hidden, &helper, &owner]);
    let error = prepare(
        &[&hidden, &helper, &owner],
        &environment,
        &["A"],
        &["A.piece"],
        ParserRegistryLimits::default(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ParserRegistrationError::Owner { declaration, reason, .. }
            if declaration == name("Hidden.value")
                && reason == "description dependency is outside its checked import closure"
    ));
}

#[test]
fn aliases_and_phase_reads_share_preparation_allowances() {
    let first = checked(
        "A",
        &[definition(
            "A.piece",
            parsers::PARSER_DESCR_TYPE,
            alias_body("A.piece", symbol("first%")),
        )],
        &[],
    );
    let second = checked(
        "B",
        &[definition(
            "B.piece",
            parsers::PARSER_DESCR_TYPE,
            alias_body("B.piece", symbol("second%")),
        )],
        &[],
    );
    let environment = environment(&[&first, &second]);
    for module in [&first, &second] {
        let module_name = module.name.to_display_string();
        let declaration = format!("{module_name}.piece");
        prepare(
            &[module],
            &environment,
            &[&module_name],
            &[&declaration],
            ParserRegistryLimits {
                max_description_nodes: 2,
                ..Default::default()
            },
        )
        .unwrap();
    }
    let error = prepare(
        &[&first, &second],
        &environment,
        &["A", "B"],
        &["A.piece", "B.piece"],
        ParserRegistryLimits {
            max_description_nodes: 3,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(error.is_resource(), "{error}");

    let inputs = [ParserRegistrationModule {
        checked: &first,
        extensions: &[],
    }];
    for meta in [
        ImportedMetaAnnotations {
            names: BTreeSet::from([name("A.piece")]),
            work: 101,
            bytes: 0,
        },
        ImportedMetaAnnotations {
            names: BTreeSet::from([name("A.piece")]),
            work: 0,
            bytes: 101,
        },
    ] {
        let error = RegisteredParsers::prepare_source(
            &inputs,
            &Engine::from_environment(environment.clone()),
            ParserRegistryLimits {
                max_steps: 100,
                max_bytes: 100,
                ..Default::default()
            },
            &BTreeSet::from([name("A")]),
            &meta,
            None,
        )
        .unwrap_err();
        assert!(error.is_resource(), "{error}");
    }
}

#[test]
fn registered_rule_keys_need_their_selected_owner_meta_and_complete_macro_receipt() {
    let owner = checked(
        "Key",
        &[
            definition(
                "Key.probe",
                parsers::PARSER_DESCR_TYPE,
                node("Key.probe", symbol("probe%")),
            ),
            definition(
                "Key.ordinary",
                parsers::PARSER_DESCR_TYPE,
                node("Key.ordinary", symbol("ordinary%")),
            ),
            definition(
                "Key.other",
                parsers::PARSER_DESCR_TYPE,
                node("Key.someKind", symbol("other%")),
            ),
        ],
        &[],
    );
    let fallback = checked("Fallback", &[], &["Key"]);
    let environment = environment(&[&owner, &fallback]);
    let engine = projected_engine(environment, &[name("Key"), name("Fallback")]);
    let mut parser_rows = journal("Key.probe", "Key.probe");
    for (declaration, kind) in [
        ("Key.ordinary", "Key.ordinary"),
        ("Key.other", "Key.someKind"),
    ] {
        parser_rows[0]
            .entries
            .append(&mut journal(declaration, kind)[0].entries);
    }
    let inputs = [
        ParserRegistrationModule {
            checked: &owner,
            extensions: &parser_rows,
        },
        ParserRegistrationModule {
            checked: &fallback,
            extensions: &[],
        },
    ];
    let selected = BTreeSet::from([name("Key")]);
    let meta = ImportedMetaAnnotations {
        names: BTreeSet::from([name("Key.probe"), name("Key.other")]),
        work: 2,
        bytes: 18,
    };
    let scoped = Obj::mk_ctor(
        wire::SCOPE_SCOPED,
        vec![
            inject_name(&name("Inactive")),
            Obj::mk_ctor(
                0,
                vec![
                    inject_name(&name("Key.probe")),
                    inject_name(&name("Fallback.rule")),
                ],
                &[],
            ),
        ],
        &[],
    );
    let journals = [
        (name("Key"), vec![]),
        (
            name("Fallback"),
            vec![OpaqueExtensionBlock {
                name: name(fln_olean::source_extensions::macros::MACRO_EXTENSION),
                entries: vec![compact(&scoped, 0).unwrap()],
            }],
        ),
    ];
    let prepare = |journals: Option<&[(Name, Vec<OpaqueExtensionBlock>)]>| {
        RegisteredParsers::prepare_source(
            &inputs,
            &engine,
            ParserRegistryLimits::default(),
            &selected,
            &meta,
            journals,
        )
    };
    // The parser journal exactly consumes this metadata allowance. Without
    // candidate meta keys, an unrelated macro journal costs no extra entries.
    let mut parser_only = ParserRegistryLimits::default();
    parser_only.metadata.max_entries = parser_rows[0].entries.len();
    let no_keys = RegisteredParsers::prepare_source(
        &inputs,
        &engine,
        parser_only,
        &selected,
        &ImportedMetaAnnotations {
            names: BTreeSet::new(),
            work: 0,
            bytes: 0,
        },
        Some(&journals),
    )
    .unwrap();
    assert!(no_keys.modules[&name("Key")].rule_keys.is_empty());
    assert!(no_keys.macro_keys.is_none());

    let registry = prepare(Some(&journals)).unwrap();
    let keys = &registry.modules[&name("Key")].rule_keys;
    assert_eq!(keys.keys().collect::<Vec<_>>(), [&name("Key.probe")]);
    let macros = registry.macro_keys.as_ref().unwrap();
    assert!(macros[&name("Key")].is_empty());
    assert_eq!(
        macros[&name("Fallback")],
        BTreeSet::from([name("Key.probe")])
    );
    // Checked selection alone cannot certify absence if the complete macro
    // journals were not supplied. An incomplete or shuffled receipt is invalid.
    assert!(
        prepare(None).unwrap().modules[&name("Key")]
            .rule_keys
            .is_empty()
    );
    assert!(matches!(
        prepare(Some(&journals[..1])),
        Err(ParserRegistrationError::Owner { .. })
    ));
    let mut reversed = journals.clone();
    reversed.reverse();
    assert!(matches!(
        prepare(Some(&reversed)),
        Err(ParserRegistrationError::Owner { .. })
    ));
    let syntax = registry.project_imports(&[name("Key")], &engine).unwrap();
    assert!(
        SourceParserProjection::from_syntax(syntax)
            .rule_keys()
            .is_empty()
    );

    // The raw logical body remains present, but this synthetic projection has
    // no imported meta journal. Retaining an old preparation is insufficient.
    assert!(
        matches!(registry.project_source_imports(&[name("Key")], &engine),
        Err(ParserRegistrationError::Owner { declaration, reason, .. })
            if declaration == name("Key.probe") && reason == "source parser rule key lost its checked meta annotation")
    );
}
