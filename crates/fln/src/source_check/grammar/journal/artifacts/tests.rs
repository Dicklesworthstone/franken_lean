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

fn export(
    owner: &Name,
    predecessor: &Environment,
    private: &Environment,
    public: Option<&Environment>,
) -> Result<ArtifactParserData, EngineExecutionError> {
    artifact_export(
        owner,
        predecessor,
        private,
        public,
        MAX_BYTES * 4,
        MAX_BYTES,
    )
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
                limits.0,
                limits.1,
            ),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    let exact = artifact_export(
        &n("Owned"),
        base().environment(),
        &private,
        Some(&public),
        data.work,
        data.bytes,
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
