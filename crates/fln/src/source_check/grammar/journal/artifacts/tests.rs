use super::*;
use crate::{Budget, Engine, EngineAdmissionLimits, KVMap};
use fln_env::constants::AxiomVal;
use fln_kernel::Declaration;
use std::sync::OnceLock;

fn n(spelling: &str) -> Name {
    Name::from_components(spelling.split('.'))
}

fn admit(base: &Engine, declarations: &[Declaration]) -> Engine {
    base.admit_declarations(
        declarations,
        &KVMap::new(),
        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
    )
    .unwrap()
    .into_complete()
    .unwrap()
    .engine
}

fn base() -> &'static Engine {
    static BASE: OnceLock<Engine> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut declarations = vec![
            fln_elab::seed::nat_inductive_seed_declaration(),
            fln_elab::seed::string_seed_declaration(),
            fln_elab::seed::bool_seed_declaration(),
        ];
        declarations.extend(crate::imported_parsers::fixture_declarations());
        admit(&Engine::builder().build_empty(), &declarations)
    })
}

fn parser(owner: &str, spelling: &str, body: Descr) -> SyntaxDecl {
    let declaration = n(spelling);
    SyntaxDecl {
        module: n(owner),
        decl: declaration.clone(),
        category: Some(n("term")),
        leading: true,
        priority: 1000,
        scope: None,
        descr: Descr::Node {
            kind: declaration,
            prec: 0,
            body: Box::new(body),
        },
    }
}

fn module(declaration: &SyntaxDecl) -> NativeSyntaxModule {
    NativeSyntaxModule {
        declarations: vec![Arc::new(declaration.clone())],
        ..NativeSyntaxModule::default()
    }
}

fn candidate(base: &Environment, declaration: &SyntaxDecl, metas: &BTreeSet<Name>) -> Declaration {
    super::super::super::declarations::generate_with_meta(
        declaration,
        base,
        Default::default(),
        metas,
    )
    .unwrap()
}

fn header(candidate: &Declaration) -> Declaration {
    let Declaration::Defn(definition) = candidate else {
        panic!()
    };
    Declaration::Axiom(AxiomVal {
        base: definition.base.clone(),
        is_unsafe: false,
    })
}

fn record(environment: &Environment, declaration: &SyntaxDecl, complete: bool) -> Environment {
    super::super::publish_module(
        environment,
        &module(declaration),
        &BTreeMap::new(),
        true,
        complete,
    )
    .unwrap()
}

const SCAN: ParserArtifactLimits = ParserArtifactLimits {
    work: MAX_BYTES * 4,
    bytes: MAX_BYTES,
};

fn export(
    owner: &Name,
    predecessor: &Environment,
    private: &Environment,
    public: Option<&Environment>,
) -> Result<ArtifactParserData, EngineExecutionError> {
    artifact_export(owner, predecessor, private, public, None, SCAN, SCAN)
}

fn supported(environment: &Environment) -> Result<bool, EngineExecutionError> {
    let state = environment.extension(&name()).unwrap();
    supports_artifact_journal(
        &state.descriptor,
        state.entries().map(|entry| entry.payload.as_ref()),
    )
}

#[test]
fn complete_owned_parser_data_is_bound_to_both_checked_logical_views() {
    let declaration = parser("Owned", "Owned.parser", Descr::Symbol("checked".into()));
    let definition = candidate(base().environment(), &declaration, &BTreeSet::new());
    let signature = header(&definition);
    let private = record(
        admit(base(), &[definition]).environment(),
        &declaration,
        true,
    );
    let public = record(
        admit(base(), &[signature]).environment(),
        &declaration,
        true,
    );
    assert!(supported(&private).unwrap());
    let data = export(&n("Owned"), base().environment(), &private, Some(&public)).unwrap();
    assert_eq!(data.own, module(&declaration));
    assert!(data.imported_descriptions.is_empty());
    assert_eq!(
        data.all_meta_names,
        BTreeSet::from([declaration.decl.clone()])
    );
    assert!(data.work > data.bytes);
    assert!(data.bytes > 0);

    for limits in [(data.work - 1, data.bytes), (data.work, data.bytes - 1)] {
        assert!(matches!(
            artifact_export(
                &n("Owned"),
                base().environment(),
                &private,
                Some(&public),
                None,
                SCAN,
                ParserArtifactLimits {
                    work: limits.0,
                    bytes: limits.1,
                },
            ),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    let exact = artifact_export(
        &n("Owned"),
        base().environment(),
        &private,
        Some(&public),
        None,
        SCAN,
        ParserArtifactLimits {
            work: data.work,
            bytes: data.bytes,
        },
    )
    .unwrap();
    assert_eq!(exact.own, data.own);
    assert_eq!((exact.work, exact.bytes), (data.work, data.bytes));

    let mut changed = declaration.clone();
    changed.descr = Descr::Node {
        kind: changed.decl.clone(),
        prec: 0,
        body: Box::new(Descr::Symbol("different".into())),
    };
    let altered = record(
        // Start from the checked declarations, without their original journal.
        admit(
            base(),
            &[candidate(
                base().environment(),
                &declaration,
                &BTreeSet::new(),
            )],
        )
        .environment(),
        &changed,
        true,
    );
    assert!(matches!(
        export(&n("Owned"), base().environment(), &altered, Some(&public)),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    assert!(matches!(
        export(
            &n("SomeoneElse"),
            base().environment(),
            &private,
            Some(&public)
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
}

#[test]
fn old_incomplete_and_missing_owned_markers_cannot_authorize_artifacts() {
    let declaration = parser("Owned", "Owned.parser", Descr::Symbol("value".into()));
    let definition = candidate(base().environment(), &declaration, &BTreeSet::new());
    let checked = admit(base(), &[definition]);
    let old = super::super::publish(
        checked.environment(),
        &module(&declaration),
        &BTreeMap::new(),
        true,
        true,
    )
    .unwrap();
    let incomplete = record(checked.environment(), &declaration, false);
    for environment in [&old, &incomplete] {
        assert!(!supported(environment).unwrap());
        assert!(matches!(
            export(&n("Owned"), base().environment(), environment, None),
            Err(EngineExecutionError::NotImplemented { .. })
        ));
    }
    let complete = record(checked.environment(), &declaration, true);
    let row = complete
        .extension(&name())
        .unwrap()
        .entries()
        .nth(1)
        .unwrap()
        .payload
        .clone();
    let unmarked = checked
        .environment()
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&name(), row.clone())
        .unwrap();
    assert!(!supported(&unmarked).unwrap());
    assert!(matches!(
        export(&n("Owned"), base().environment(), &unmarked, None),
        Err(EngineExecutionError::NotImplemented { .. })
    ));

    // Even a valid complete predecessor marker ends at the exact base boundary.
    let predecessor = super::super::publish_module(
        base().environment(),
        &NativeSyntaxModule::default(),
        &BTreeMap::new(),
        true,
        true,
    )
    .unwrap();
    let marker = predecessor
        .extension(&name())
        .unwrap()
        .entries()
        .next()
        .unwrap()
        .payload
        .clone();
    let inherited = checked
        .environment()
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&name(), marker)
        .unwrap()
        .push_extension_entry(&name(), row)
        .unwrap();
    assert!(matches!(
        export(&n("Owned"), &predecessor, &inherited, None),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
}

#[test]
fn imported_opaque_meta_aliases_come_only_from_the_exact_predecessor_journal() {
    let alias_name = n("Imported.atom");
    let alias = SyntaxDecl {
        module: n("Imported"),
        decl: alias_name.clone(),
        category: None,
        leading: true,
        priority: 1000,
        scope: None,
        descr: Descr::NodeWithAntiquot(
            "atom".into(),
            alias_name.clone(),
            Box::new(Descr::Symbol("atom".into())),
        ),
    };
    let alias_definition = candidate(base().environment(), &alias, &BTreeSet::new());
    // Its producing world really admits the implementation before the consumer
    // receives only the independently admitted public signature.
    let producer = admit(base(), std::slice::from_ref(&alias_definition));
    assert!(matches!(
        producer.environment().find(&alias_name),
        Some(ConstantInfo::Defn(_))
    ));
    let consumer_base = admit(base(), &[header(&alias_definition)]);
    let old_prefix = |environment: &Environment| {
        super::super::publish(environment, &module(&alias), &BTreeMap::new(), true, true).unwrap()
    };
    let predecessor = old_prefix(consumer_base.environment());
    let declaration = parser("Owned", "Owned.parser", Descr::Parser(alias_name.clone()));
    let definition = candidate(
        &predecessor,
        &declaration,
        &BTreeSet::from([alias_name.clone()]),
    );
    let signature = header(&definition);
    let private = record(
        &old_prefix(admit(&consumer_base, &[definition]).environment()),
        &declaration,
        true,
    );
    let public = record(
        &old_prefix(admit(&consumer_base, &[signature]).environment()),
        &declaration,
        true,
    );
    let data = export(&n("Owned"), &predecessor, &private, Some(&public)).unwrap();
    assert_eq!(data.own, module(&declaration));
    assert_eq!(
        data.imported_descriptions,
        BTreeMap::from([(alias_name.clone(), alias.clone())])
    );
    assert_eq!(
        data.all_meta_names,
        BTreeSet::from([alias_name.clone(), declaration.decl.clone()])
    );
    let no_own = export(&n("Empty"), &predecessor, &predecessor, Some(&predecessor)).unwrap();
    assert!(no_own.own.is_empty());
    assert_eq!(no_own.all_meta_names, BTreeSet::from([alias_name.clone()]));
    assert_eq!(no_own.imported_descriptions, data.imported_descriptions);
    assert_eq!((no_own.work, no_own.bytes), (0, 0));

    let capture = |scan, remaining| {
        artifact_export(
            &n("Owned"),
            &predecessor,
            &private,
            Some(&public),
            None,
            scan,
            remaining,
        )
    };
    let owned = ParserArtifactLimits {
        work: data.work,
        bytes: data.bytes,
    };
    assert!(owned.work > 0 && owned.bytes > 0);
    assert_eq!(capture(SCAN, owned).unwrap().own, data.own);
    // The inherited prefix is still fully compared and decoded. A scan that
    // only fits the new rows cannot authorize either dimension of the export.
    for limit in [
        ParserArtifactLimits {
            work: owned.work,
            ..SCAN
        },
        ParserArtifactLimits {
            bytes: owned.bytes,
            ..SCAN
        },
    ] {
        assert!(matches!(
            capture(limit, SCAN),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    for remaining in [
        ParserArtifactLimits {
            work: owned.work - 1,
            ..owned
        },
        ParserArtifactLimits {
            bytes: owned.bytes - 1,
            ..owned
        },
    ] {
        assert!(matches!(
            capture(SCAN, remaining),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }

    let different_prefix = super::super::publish(
        consumer_base.environment(),
        &module(&alias),
        &BTreeMap::new(),
        true,
        false,
    )
    .unwrap();
    assert!(matches!(
        export(&n("Owned"), &different_prefix, &private, Some(&public)),
        Err(EngineExecutionError::NotImplemented { .. })
    ));

    // A same-typed axiom with no meta journal cannot authorize the data alias.
    let unbound_private = record(
        admit(
            &consumer_base,
            &[candidate(
                consumer_base.environment(),
                &declaration,
                &BTreeSet::from([alias_name]),
            )],
        )
        .environment(),
        &declaration,
        true,
    );
    assert!(matches!(
        export(
            &n("Owned"),
            consumer_base.environment(),
            &unbound_private,
            None
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
}

#[test]
fn the_structural_gate_preserves_resource_errors_and_refuses_legacy_rows() {
    let declaration = parser("Legacy", "Legacy.parser", Descr::Symbol("legacy".into()));
    let legacy = super::super::publish(
        &Environment::new(),
        &module(&declaration),
        &BTreeMap::new(),
        true,
        false,
    )
    .unwrap();
    assert!(!supported(&legacy).unwrap());
    let oversized = vec![0_u8; MAX_ROW_BYTES + 1];
    assert!(matches!(
        supports_artifact_journal(&descriptor(), [oversized.as_slice()]),
        Err(EngineExecutionError::SourceScopeLimit { .. })
    ));
    assert!(matches!(
        supports_artifact_journal(&descriptor(), [b"broken".as_slice()]),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    assert!(!supports_artifact_journal(&descriptor(), std::iter::empty::<&[u8]>(),).unwrap());
}

fn category_base() -> Engine {
    use fln_elab::inductive::{ConstructorSpec, InductiveSpec, inductive_declaration};
    let family = inductive_declaration(
        &InductiveSpec {
            name: n("Lean.Parser.Category"),
            level_params: Vec::new(),
            parameters: Vec::new(),
            indices: Vec::new(),
            constructors: vec![ConstructorSpec {
                name: n("mk"),
                fields: Vec::new(),
                result_indices: Vec::new(),
            }],
            result_level: fln_core::level::Level::one(),
        },
        Default::default(),
    )
    .unwrap();
    admit(base(), &[family])
}

fn category_module() -> NativeSyntaxModule {
    let quotation = |category: &str| {
        super::super::super::categories::quotation(
            &n("Owned"),
            &n(&format!("Namespace.{category}.quot")),
            &n(category),
        )
        .unwrap()
    };
    NativeSyntaxModule {
        categories: BTreeMap::from([
            (n("alphaCategory"), IdentBehavior::Symbol),
            (n("zetaCategory"), IdentBehavior::Both),
        ]),
        declarations: vec![
            Arc::new(parser(
                "Owned",
                "Owned.before",
                Descr::Symbol("before%".into()),
            )),
            Arc::new(quotation("zetaCategory")),
            Arc::new(parser(
                "Owned",
                "Owned.useZeta",
                Descr::Cat(n("zetaCategory"), 0),
            )),
            Arc::new(quotation("alphaCategory")),
        ],
        ..NativeSyntaxModule::default()
    }
}

fn category_candidates(base: &Environment, own: &NativeSyntaxModule) -> Vec<Declaration> {
    let mut candidates = Vec::new();
    for declaration in &own.declarations {
        candidates.push(candidate(base, declaration, &BTreeSet::new()));
        if let Some(category) = super::super::super::categories::quotation_category(declaration) {
            candidates.push(Declaration::Defn(
                super::super::super::categories::definition(&category, base, Default::default())
                    .unwrap(),
            ));
        }
    }
    candidates
}

fn record_categories(environment: &Environment, own: &NativeSyntaxModule) -> Environment {
    super::super::publish_module(environment, own, &BTreeMap::new(), true, true).unwrap()
}

#[test]
fn category_artifacts_bind_both_companions_and_preserve_command_order() {
    let replay = |env: &Environment| {
        let mut file = fln_parse::extensions::FileGrammar::new(true, &[], Some(n("Client")))
            .unwrap()
            .own_syntax_only();
        super::super::load(env, &mut file, true)
    };
    let base = category_base();
    let own = category_module();
    let candidates = category_candidates(base.environment(), &own);
    let private = admit(&base, &candidates);
    let public = admit(&base, &candidates.iter().map(header).collect::<Vec<_>>());
    let private = record_categories(private.environment(), &own);
    let public = record_categories(public.environment(), &own);
    for world in [&private, &public] {
        let meta = replay(world).unwrap();
        assert!(meta.contains(&n("Lean.Parser.Category.zetaCategory")));
        assert!(meta.contains(&n("Namespace.alphaCategory.quot")));
    }
    assert!(supported(&private).unwrap());
    let data = export(&n("Owned"), base.environment(), &private, Some(&public)).unwrap();
    assert_eq!(data.own, own);
    assert_eq!(
        data.own_categories,
        vec![
            ArtifactCategory {
                category: n("zetaCategory"),
                declaration: n("Lean.Parser.Category.zetaCategory"),
                behavior: IdentBehavior::Both,
                quotation: n("Namespace.zetaCategory.quot"),
            },
            ArtifactCategory {
                category: n("alphaCategory"),
                declaration: n("Lean.Parser.Category.alphaCategory"),
                behavior: IdentBehavior::Symbol,
                quotation: n("Namespace.alphaCategory.quot"),
            },
        ]
    );
    for category in &data.own_categories {
        assert!(data.all_meta_names.contains(&category.declaration));
        assert!(data.all_meta_names.contains(&category.quotation));
    }
    for (work, bytes) in [(data.work - 1, data.bytes), (data.work, data.bytes - 1)] {
        assert!(matches!(
            artifact_export(
                &n("Owned"),
                base.environment(),
                &private,
                Some(&public),
                None,
                SCAN,
                ParserArtifactLimits { work, bytes }
            ),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    for remove in [1, 3] {
        let mut missing_quotation = own.clone();
        missing_quotation.declarations.remove(remove);
        let bad = record_categories(admit(&base, &candidates).environment(), &missing_quotation);
        assert!(replay(&bad).is_err());
        assert!(export(&n("Owned"), base.environment(), &bad, Some(&public)).is_err());
    }
    let mut reordered = own.clone();
    reordered.declarations.swap(1, 2);
    let reordered = record_categories(admit(&base, &candidates).environment(), &reordered);
    assert!(replay(&reordered).is_err());
    assert!(
        export(&n("Owned"), base.environment(), &reordered, Some(&public)).is_err(),
        "sorted category rows must not authorize a use before the category command"
    );
    let signatures: Vec<_> = candidates.iter().map(header).collect();
    let fake_private = record_categories(admit(&base, &signatures).environment(), &own);
    assert!(
        export(
            &n("Owned"),
            base.environment(),
            &fake_private,
            Some(&public)
        )
        .is_err(),
        "checked signatures cannot replace generated private implementations"
    );
    let mut wrong_public = signatures;
    let marker = n("Lean.Parser.Category.zetaCategory");
    for declaration in &mut wrong_public {
        if let Declaration::Axiom(value) = declaration
            && value.base.name == marker
        {
            value.base.type_ = Expr::const_(n("Nat"), Vec::new());
        }
    }
    let wrong_public = record_categories(admit(&base, &wrong_public).environment(), &own);
    assert!(
        export(
            &n("Owned"),
            base.environment(),
            &private,
            Some(&wrong_public)
        )
        .is_err()
    );
}

#[test]
fn imported_categories_require_their_predecessor_journal_and_public_visibility() {
    let base = category_base();
    let own = category_module();
    let candidates = category_candidates(base.environment(), &own);
    let public = admit(&base, &candidates.iter().map(header).collect::<Vec<_>>());
    let predecessor = record_categories(public.environment(), &own);
    let imported = Engine::from_environment(predecessor.clone());
    let declaration = parser("Consumer", "Consumer.use", Descr::Cat(n("zetaCategory"), 0));
    let definition = candidate(&predecessor, &declaration, &BTreeSet::new());
    let signature = header(&definition);
    let private = record(
        admit(&imported, std::slice::from_ref(&definition)).environment(),
        &declaration,
        true,
    );
    let visible_public = record(
        admit(&imported, std::slice::from_ref(&signature)).environment(),
        &declaration,
        true,
    );
    let data = export(
        &n("Consumer"),
        &predecessor,
        &private,
        Some(&visible_public),
    )
    .unwrap();
    assert!(data.own_categories.is_empty());
    assert!(data.own.categories.is_empty());
    assert!(
        data.all_meta_names
            .contains(&n("Lean.Parser.Category.zetaCategory"))
    );
    let hidden_public = record(admit(&base, &[signature]).environment(), &declaration, true);
    assert!(export(&n("Consumer"), &predecessor, &private, Some(&hidden_public)).is_err());
    let unproven = record(
        admit(&public, &[definition]).environment(),
        &declaration,
        true,
    );
    assert!(
        export(&n("Consumer"), public.environment(), &unproven, None).is_err(),
        "a category marker signature is not imported parser registration provenance"
    );
}

#[test]
fn physical_category_projection_binds_the_checked_predecessor_and_public_import() {
    use fln_parse::extensions::{ImportedSyntaxEntry, ImportedSyntaxModule};

    let base = category_base();
    let producer = category_module();
    let candidates = category_candidates(base.environment(), &producer);
    // Physical imports retain their checked public interfaces and registered
    // parser projection, but do not invent a native source grammar journal.
    let imported = admit(&base, &candidates.iter().map(header).collect::<Vec<_>>());
    let declaration = parser("Consumer", "Consumer.use", Descr::Cat(n("zetaCategory"), 0));
    let definition = candidate(imported.environment(), &declaration, &BTreeSet::new());
    let signature = header(&definition);
    let private = record(
        admit(&imported, &[definition]).environment(),
        &declaration,
        true,
    );
    let public = record(
        admit(&imported, std::slice::from_ref(&signature)).environment(),
        &declaration,
        true,
    );
    let owner = n("Lean.Parser.Category.zetaCategory");
    let projection = ImportedSyntaxModule {
        entries: vec![ImportedSyntaxEntry::Category {
            scope: None,
            category: n("zetaCategory"),
            declaration: owner.clone(),
            behavior: IdentBehavior::Both,
        }],
    };
    let capture =
        |projection: &ImportedSyntaxModule, predecessor: &Environment, public: &Environment| {
            let projection =
                crate::imported_parsers::SourceParserProjection::from_syntax(projection.clone());
            artifact_export(
                &n("Consumer"),
                predecessor,
                &private,
                Some(public),
                Some(&projection),
                SCAN,
                SCAN,
            )
        };
    let data = capture(&projection, imported.environment(), &public).unwrap();
    assert_eq!(data.own, module(&declaration));
    assert!(data.own_categories.is_empty());
    assert!(data.imported_descriptions.is_empty());
    assert_eq!(
        data.all_meta_names,
        BTreeSet::from([owner, declaration.decl.clone()])
    );
    assert!(
        export(
            &n("Consumer"),
            imported.environment(),
            &private,
            Some(&public)
        )
        .is_err(),
        "a checked marker interface alone grants no physical registration provenance"
    );
    assert!(
        capture(&projection, base.environment(), &public).is_err(),
        "the receipt projection must bind to this exact predecessor"
    );
    let hidden = record(admit(&base, &[signature]).environment(), &declaration, true);
    assert!(
        capture(&projection, imported.environment(), &hidden).is_err(),
        "a private physical category import cannot enter a public parser interface"
    );

    let mut wrong_owner = projection.clone();
    let ImportedSyntaxEntry::Category { declaration, .. } = &mut wrong_owner.entries[0] else {
        panic!()
    };
    *declaration = n("Lean.Parser.Category.alphaCategory");
    assert!(capture(&wrong_owner, imported.environment(), &public).is_err());
    let mut scoped = projection.clone();
    let ImportedSyntaxEntry::Category { scope, .. } = &mut scoped.entries[0] else {
        panic!()
    };
    *scope = Some(n("Hidden"));
    assert!(capture(&scoped, imported.environment(), &public).is_err());
    let mut duplicate = projection.clone();
    duplicate.entries.extend(projection.entries.clone());
    assert!(capture(&duplicate, imported.environment(), &public).is_err());
}

#[test]
fn category_seeding_preserves_receipt_requirement_row_order_and_parser_conflicts() {
    use crate::source_check::grammar::SourceGrammar;
    use fln_parse::extensions::{ImportedSyntaxEntry, ImportedSyntaxModule};

    let base = category_base();
    let producer = category_module();
    let mut physical = parser(
        "Physical",
        "Physical.atom",
        Descr::Symbol("physicalAtom%".into()),
    );
    physical.category = Some(n("zetaCategory"));
    let native = NativeSyntaxModule {
        declarations: vec![
            Arc::new(parser(
                "Consumer",
                "Consumer.use",
                Descr::Cat(n("zetaCategory"), 0),
            )),
            Arc::new(parser(
                "Consumer",
                "Consumer.shared",
                Descr::Symbol("sharedHead%".into()),
            )),
        ],
        ..NativeSyntaxModule::default()
    };
    let mut conflict = parser(
        "Physical",
        "Physical.conflict",
        Descr::Symbol("sharedHead%".into()),
    );
    let Descr::Node { prec, .. } = &mut conflict.descr else {
        panic!()
    };
    *prec = 1;
    let mut definitions = category_candidates(base.environment(), &producer);
    for declaration in native
        .declarations
        .iter()
        .map(Arc::as_ref)
        .chain([&physical, &conflict])
    {
        definitions.push(candidate(base.environment(), declaration, &BTreeSet::new()));
    }
    let checked = admit(&base, &definitions);
    let checked = Engine::from_environment(record_categories(checked.environment(), &native));
    let projection = ImportedSyntaxModule {
        entries: vec![
            ImportedSyntaxEntry::Category {
                scope: None,
                category: n("zetaCategory"),
                declaration: n("Lean.Parser.Category.zetaCategory"),
                behavior: IdentBehavior::Both,
            },
            ImportedSyntaxEntry::Parser(Arc::new(physical)),
        ],
    };
    let restore = |projection: Option<&ImportedSyntaxModule>| {
        let projection = projection
            .cloned()
            .map(crate::imported_parsers::SourceParserProjection::from_syntax);
        SourceGrammar::for_engine_with_parsers(
            &checked,
            Some(&n("Next")),
            true,
            true,
            &[],
            projection.as_ref(),
        )
    };
    assert!(
        restore(None).is_err(),
        "checked constants do not replace an imported category receipt"
    );
    assert!(restore(Some(&ImportedSyntaxModule::default())).is_err());
    assert!(
        restore(Some(&projection)).is_ok(),
        "the complete physical receipt supplies the native parser's prerequisite"
    );
    let mut out_of_order = projection.clone();
    out_of_order.entries.swap(0, 1);
    assert!(
        restore(Some(&out_of_order)).is_err(),
        "category seeding cannot repair an invalid physical row order"
    );
    let mut duplicate = projection.clone();
    duplicate.entries.push(projection.entries[1].clone());
    assert!(
        restore(Some(&duplicate)).is_err(),
        "the complete projection still rejects duplicate parsers"
    );
    let mut overlap = projection;
    overlap
        .entries
        .push(ImportedSyntaxEntry::Parser(Arc::new(conflict)));
    assert!(
        restore(Some(&overlap)).is_err(),
        "native/artifact shared-head conflicts are checked after source replay"
    );
}

#[test]
fn rule_only_suffix_requires_a_registered_parser_from_the_claimed_predecessor() {
    let key = parser("Syntax", "Syntax.probe", Descr::Symbol("probe!".into()));
    let definition = candidate(base().environment(), &key, &BTreeSet::new());
    let with_header = admit(base(), &[header(&definition)]);
    let predecessor = record(with_header.environment(), &key, true);
    let macro_rule = super::super::super::SourceMacroDefinition {
        module: n("Extension"),
        key_module: n("Syntax"),
        declaration: n("Extension.expand"),
        key: key.decl.clone(),
        scope: None,
        uses_scalar_coercions: false,
        uses_raw_coercions: false,
        rule: Arc::new(NotationRule {
            variables: Vec::new(),
            rhs: Syntax::Missing,
            throws_unsupported: true,
            prechecked: false,
            pattern: None,
            source: Some(Arc::from(&b""[..])),
            starts_registration: true,
            fallbacks: Vec::new(),
        }),
    };
    let record_rule = |world: &Environment, rule| {
        let marked = super::super::publish_module(
            world,
            &NativeSyntaxModule::default(),
            &BTreeMap::new(),
            true,
            true,
        )
        .unwrap();
        // This deliberately unbound suffix has no checked producer. Production
        // publication now requires its actual height before encoding the row.
        let payload = super::super::macro_payload(&rule, 1).unwrap();
        marked
            .push_extension_entry(&super::super::name(), payload)
            .unwrap()
    };
    // A standalone record can carry a dependency for later binding, but
    // even a kernel-checked parser header supplies no registration by itself.
    let suffix = record_rule(with_header.environment(), macro_rule.clone());
    assert!(supported(&suffix).unwrap());
    let missing =
        "a source macro artifact without its earlier registered parser and fresh owned producer";
    let rejected = |base: &Environment, private: &Environment| {
        assert!(matches!(
            export(&n("Extension"), base, private, None),
            Err(EngineExecutionError::NotImplemented { feature }) if feature == missing
        ));
    };
    rejected(with_header.environment(), &suffix);
    // The parser does exist, but its actual registration belongs to Syntax.
    let mut wrong_owner = macro_rule.clone();
    wrong_owner.key_module = n("OtherSyntax");
    rejected(&predecessor, &record_rule(&predecessor, wrong_owner));
    // An alias has the same ParserDescr header and a checked native row, but
    // no registered node of its own to which this rule could attach.
    let mut abbreviation = key.clone();
    abbreviation.category = None;
    abbreviation.descr = Descr::NodeWithAntiquot(
        "probe".into(),
        key.decl.clone(),
        Box::new(Descr::Symbol("probe!".into())),
    );
    let alias_world = record(with_header.environment(), &abbreviation, true);
    rejected(&alias_world, &record_rule(&alias_world, macro_rule.clone()));

    let same_module = super::super::super::SourceMacroDefinition {
        key_module: macro_rule.module.clone(),
        ..macro_rule
    };
    assert!(!supported(&record_rule(with_header.environment(), same_module)).unwrap());
}
