//! Registration data never substitutes for either checked logical world.
use super::*;
use crate::{Budget, Engine, EngineAdmissionLimits, Expr, KVMap};
use fln_core::expr::{BinderInfo, Literal, NatLit};
use fln_core::level::Level;
use fln_env::constants::{AxiomVal, ConstantVal};
use fln_kernel::Declaration;
use fln_parse::extensions::SyntaxDecl;
use std::sync::{Arc, OnceLock};

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn admission() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn admit(base: &Engine, candidate: Declaration) -> Engine {
    base.admit_declaration(candidate, &KVMap::new(), admission())
        .unwrap()
        .into_complete()
        .unwrap()
        .engine
}

fn base() -> &'static Engine {
    static BASE: OnceLock<Engine> = OnceLock::new();
    BASE.get_or_init(|| {
        let candidates: Vec<_> = [
            fln_elab::seed::nat_inductive_seed_declaration(),
            fln_elab::seed::string_seed_declaration(),
            fln_elab::seed::bool_seed_declaration(),
        ]
        .into_iter()
        .chain(crate::imported_parsers::fixture_declarations())
        .collect();
        Engine::builder()
            .build_empty()
            .admit_declarations(&candidates, &KVMap::new(), admission())
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
    })
}

fn parser(owner: &str, spelling: &str, body: Descr) -> SyntaxDecl {
    let decl = name(spelling);
    SyntaxDecl {
        module: name(owner),
        decl: decl.clone(),
        category: Some(name("term")),
        leading: true,
        priority: 1000,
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

fn signature(candidate: &Declaration) -> Declaration {
    let Declaration::Defn(definition) = candidate else {
        panic!("generated parsers are definitions")
    };
    Declaration::Axiom(AxiomVal {
        base: definition.base.clone(),
        is_unsafe: false,
    })
}

fn capability(error: EngineExecutionError) {
    assert!(
        matches!(error, EngineExecutionError::NotImplemented { .. }),
        "{error:?}"
    );
}

fn app(symbol: &str, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter()
        .fold(Expr::const_(name(symbol), vec![]), Expr::app)
}

fn text(s: &str) -> Expr {
    Expr::lit(Literal::Str(s.to_owned()))
}

fn raw(n: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(n)))
}

fn numeral(n: u64) -> Expr {
    [app("Nat", []), raw(n), app("instOfNatNat", [raw(n)])]
        .into_iter()
        .fold(
            Expr::const_(name("OfNat.ofNat"), vec![Level::zero()]),
            Expr::app,
        )
}

fn numeric_declarations() -> impl Iterator<Item = Declaration> {
    fln_elab::instances::numeric::declarations()
        .unwrap()
        .declarations
        .into_iter()
        .take(3)
}

#[test]
fn generated_parser_literals_match_the_pin_and_rebind_to_the_admitted_body() {
    let mut engine = base().clone();
    for candidate in numeric_declarations().chain((1..=8).map(|arity| {
        crate::imported_parsers::string_function(&format!("Lean.Name.mkStr{arity}"), arity, false)
    })) {
        engine = admit(&engine, candidate);
    }
    let parts = ["a.b", "β", "c", "d", "e", "f", "g", "h", "i"];
    let mut cases = vec![(Name::anonymous(), app("Lean.Name.anonymous", []))];
    let mut chain = app("Lean.Name.anonymous", []);
    for (i, part) in parts.iter().enumerate() {
        let arity = i + 1;
        chain = app("Lean.Name.str", [chain, text(part)]);
        let value = if arity <= 8 {
            app(
                &format!("Lean.Name.mkStr{arity}"),
                parts[..arity].iter().map(|s| text(s)),
            )
        } else {
            chain.clone()
        };
        cases.push((Name::from_components(parts[..arity].iter().copied()), value));
    }
    cases.push((
        Name::num(name("root"), u64::MAX),
        app(
            "Lean.Name.num",
            [
                app(
                    "Lean.Name.str",
                    [app("Lean.Name.anonymous", []), text("root")],
                ),
                numeral(u64::MAX),
            ],
        ),
    ));
    for (category, expected) in cases {
        let decl = parser("P", "P.atom", Descr::Cat(category, 1024));
        let generated =
            declarations::generate(&decl, engine.environment(), declarations::Limits::default())
                .unwrap();
        let Declaration::Defn(def) = &generated else {
            panic!("expected a definition")
        };
        assert_eq!(
            def.value,
            app(
                "Lean.ParserDescr.node",
                [
                    app("Lean.Name.mkStr2", [text("P"), text("atom")]),
                    numeral(37),
                    app("Lean.ParserDescr.cat", [expected, numeral(1024)]),
                ]
            )
        );
        let private = admit(&engine, generated);
        declarations::validate_admitted(
            &decl,
            private.environment(),
            declarations::Limits::default(),
            &BTreeSet::new(),
        )
        .unwrap();
    }
    let decl = parser("P", "P.atom", Descr::Cat(name("term"), 1024));
    for (resource, limits) in [
        (
            "source parser declaration nodes",
            declarations::Limits {
                max_nodes: 10,
                ..declarations::Limits::default()
            },
        ),
        (
            "source parser declaration bytes",
            declarations::Limits {
                max_bytes: "Lean.Name.mkStr2".len(),
                ..declarations::Limits::default()
            },
        ),
        (
            "source parser declaration depth",
            declarations::Limits {
                max_depth: 1,
                ..declarations::Limits::default()
            },
        ),
    ] {
        assert!(matches!(
            declarations::generate(&decl, engine.environment(), limits),
            Err(EngineExecutionError::SourceScopeLimit { resource: actual, .. })
                if actual == resource
        ));
    }
}

#[test]
fn parser_literals_cannot_change_meaning_through_same_named_helpers() {
    let decl = parser("P", "P.atom", Descr::Symbol("atom%".into()));
    let generate = |engine: &Engine| {
        declarations::generate(&decl, engine.environment(), declarations::Limits::default())
    };
    let reversed = admit(
        base(),
        crate::imported_parsers::string_function("Lean.Name.mkStr2", 2, true),
    );
    capability(generate(&reversed).unwrap_err());

    let mut changed = base().clone();
    for mut candidate in numeric_declarations() {
        if let Declaration::Defn(def) = &mut candidate
            && def.base.name == name("instOfNatNat")
        {
            let zero = [app("Nat", []), Expr::bvar(0).unwrap(), raw(0)]
                .into_iter()
                .fold(
                    Expr::const_(name("OfNat.mk"), vec![Level::zero()]),
                    Expr::app,
                );
            def.value = Expr::lam(name("n"), app("Nat", []), zero, BinderInfo::Default);
        }
        changed = admit(&changed, candidate);
    }
    capability(generate(&changed).unwrap_err());

    let Declaration::Defn(bootstrap) = generate(base()).unwrap() else {
        panic!("expected a definition")
    };
    let prefix = app("Lean.Name.str", [app("Lean.Name.anonymous", []), text("P")]);
    assert_eq!(
        bootstrap.value,
        app(
            "Lean.ParserDescr.node",
            [
                app("Lean.Name.str", [prefix, text("atom")]),
                raw(37),
                app("Lean.ParserDescr.symbol", [text("atom%")]),
            ]
        )
    );
}

#[test]
fn registration_requires_the_exact_private_body_and_public_signature() {
    let declaration = parser("Library", "Library.atom", Descr::Symbol("atom%".into()));
    let generated = declarations::generate(
        &declaration,
        base().environment(),
        declarations::Limits::default(),
    )
    .unwrap();
    let private = admit(base(), generated.clone());
    let public = admit(base(), signature(&generated));
    let module = module(vec![declaration]);
    validate_module_parsers(private.environment(), Some(public.environment()), &module).unwrap();
    assert!(!base().environment().contains(&name("Library.atom")));

    capability(
        validate_module_parsers(public.environment(), Some(public.environment()), &module)
            .unwrap_err(),
    );
    capability(
        validate_module_parsers(private.environment(), Some(base().environment()), &module)
            .unwrap_err(),
    );
    let mut different = module.clone();
    Arc::make_mut(&mut different.declarations[0]).descr = Descr::Node {
        kind: name("Library.atom"),
        prec: 37,
        body: Box::new(Descr::Symbol("other%".into())),
    };
    capability(
        validate_module_parsers(
            private.environment(),
            Some(public.environment()),
            &different,
        )
        .unwrap_err(),
    );
    validate_module_parsers(private.environment(), Some(public.environment()), &module).unwrap();
}

#[test]
fn exposed_parser_interfaces_require_the_exact_checked_generated_definition() {
    let declaration = parser("Library", "Library.atom", Descr::Symbol("atom%".into()));
    let generated = declarations::generate(
        &declaration,
        base().environment(),
        declarations::Limits::default(),
    )
    .unwrap();
    let private = admit(base(), generated.clone());
    let exposed = admit(base(), generated.clone());
    let module = module(vec![declaration.clone()]);
    validate_module_parsers(private.environment(), Some(exposed.environment()), &module).unwrap();

    let mut other = declaration;
    other.descr = Descr::Node {
        kind: other.decl.clone(),
        prec: 37,
        body: Box::new(Descr::Symbol("different%".into())),
    };
    let different = declarations::generate(
        &other,
        base().environment(),
        declarations::Limits::default(),
    )
    .unwrap();
    let wrong_body = admit(base(), different);
    let Some(ConstantInfo::Defn(original)) = private.environment().find(&other.decl) else {
        panic!("the real generated implementation was admitted");
    };
    let Some(ConstantInfo::Defn(wrong)) = wrong_body.environment().find(&other.decl) else {
        panic!("the changed body independently passed both checking seats");
    };
    assert_eq!(wrong.base, original.base);
    assert_ne!(wrong.value, original.value);
    for (private, public) in [
        (private.environment(), wrong_body.environment()),
        (wrong_body.environment(), wrong_body.environment()),
        (wrong_body.environment(), exposed.environment()),
    ] {
        capability(validate_module_parsers(private, Some(public), &module).unwrap_err());
    }

    let Declaration::Defn(mut changed_hints) = generated else {
        panic!("a generated parser is a definition");
    };
    changed_hints.hints = fln_env::constants::ReducibilityHints::Abbrev;
    let wrong_hints = admit(base(), Declaration::Defn(changed_hints));
    capability(
        validate_module_parsers(
            private.environment(),
            Some(wrong_hints.environment()),
            &module,
        )
        .unwrap_err(),
    );
    validate_module_parsers(private.environment(), Some(exposed.environment()), &module).unwrap();
    let opaque = admit(base(), signature(&Declaration::Defn(original.clone())));
    validate_module_parsers(private.environment(), Some(opaque.environment()), &module).unwrap();
}

#[test]
fn imported_parser_aliases_require_explicit_checked_meta_provenance() {
    let alias = name("Library.word");
    let mut declaration = parser("Library", "Library.word", Descr::Symbol("word%".into()));
    declaration.category = None;
    declaration.descr = Descr::NodeWithAntiquot(
        "word".into(),
        alias.clone(),
        Box::new(Descr::Symbol("word%".into())),
    );
    let generated = declarations::generate(
        &declaration,
        base().environment(),
        declarations::Limits::default(),
    )
    .unwrap();
    // An importing public world receives only the admitted signature. The
    // description is retained by the independently checked native journal.
    let imported = admit(base(), signature(&generated));
    let wrapper = parser("Wrapper", "Wrapper.use", Descr::Parser(alias.clone()));
    capability(
        declarations::generate(
            &wrapper,
            imported.environment(),
            declarations::Limits::default(),
        )
        .unwrap_err(),
    );
    capability(
        declarations::generate_with_meta(
            &wrapper,
            imported.environment(),
            declarations::Limits::default(),
            &BTreeSet::new(),
        )
        .unwrap_err(),
    );

    let meta_names = BTreeSet::from([alias.clone()]);
    let candidate = declarations::generate_with_meta(
        &wrapper,
        imported.environment(),
        declarations::Limits::default(),
        &meta_names,
    )
    .unwrap();
    let private = admit(&imported, candidate.clone());
    let public = admit(&imported, signature(&candidate));
    let hidden_dependency = admit(base(), signature(&candidate));
    let module = module(vec![wrapper]);
    assert_eq!(parser_dependencies(&module).unwrap(), meta_names);
    validate_module_parsers(private.environment(), Some(public.environment()), &module).unwrap();
    capability(
        validate_module_parsers(
            private.environment(),
            Some(hidden_dependency.environment()),
            &module,
        )
        .unwrap_err(),
    );
    assert!(matches!(
        private.environment().find(&alias),
        Some(ConstantInfo::Axiom(_))
    ));

    // The phase receipt cannot turn a different logical interface into a
    // ParserDescr, nor grant legacy parser declarations opaque-body access.
    let wrong = admit(
        base(),
        Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: alias.clone(),
                level_params: Vec::new(),
                type_: Expr::const_(name("Nat"), Vec::new()),
            },
            is_unsafe: false,
        }),
    );
    capability(
        declarations::generate_with_meta(
            &module.declarations[0],
            wrong.environment(),
            declarations::Limits::default(),
            &meta_names,
        )
        .unwrap_err(),
    );
}

#[test]
fn parser_dependency_scanning_is_structural_and_cumulative() {
    let quoted = Name::str(name("Alias"), "with.dot");
    let segmented = name("Alias.with.dot");
    assert_ne!(quoted, segmented);
    let declaration = parser(
        "Library",
        "Library.references",
        Descr::Binary(
            name("Lean.Parser.andthen"),
            Box::new(Descr::Parser(quoted.clone())),
            Box::new(Descr::Binary(
                name("Quoted.combinator"),
                Box::new(Descr::Parser(segmented.clone())),
                Box::new(Descr::Cat(name("term"), 0)),
            )),
        ),
    );
    let module = module(vec![declaration]);
    assert_eq!(
        parser_dependencies(&module).unwrap(),
        BTreeSet::from([quoted, segmented])
    );
    for limits in [
        declarations::Limits {
            max_nodes: 0,
            ..declarations::Limits::default()
        },
        declarations::Limits {
            max_bytes: 0,
            ..declarations::Limits::default()
        },
        declarations::Limits {
            max_depth: 0,
            ..declarations::Limits::default()
        },
    ] {
        assert!(matches!(
            scan(&module, limits),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
    assert_eq!(parser_dependencies(&module).unwrap().len(), 2);
}

#[test]
fn unsupported_or_ambiguous_registration_metadata_stays_refused() {
    let declaration = parser("Library", "Library.atom", Descr::Symbol("atom%".into()));
    let mut duplicate = module(vec![declaration.clone(), declaration.clone()]);
    capability(parser_dependencies(&duplicate).unwrap_err());
    Arc::make_mut(&mut duplicate.declarations[1]).decl = name("Other.atom");
    Arc::make_mut(&mut duplicate.declarations[1]).module = name("Other");
    capability(parser_dependencies(&duplicate).unwrap_err());

    let mut unexpected = module(vec![declaration]);
    unexpected
        .rule_scopes
        .insert(name("Library.atom"), vec![None]);
    capability(parser_dependencies(&unexpected).unwrap_err());

    let custom = module(vec![parser(
        "Library",
        "Library.custom",
        Descr::Cat(name("PrivateImport.category"), 0),
    )]);
    assert_eq!(
        parser_dependencies(&custom).unwrap(),
        BTreeSet::from([name("Lean.Parser.Category.PrivateImport.category")])
    );
    let mut custom_target = module(vec![parser(
        "Library",
        "Library.customTarget",
        Descr::Symbol("target%".into()),
    )]);
    Arc::make_mut(&mut custom_target.declarations[0]).category =
        Some(name("PrivateImport.category"));
    assert_eq!(
        parser_dependencies(&custom_target).unwrap(),
        BTreeSet::from([name("Lean.Parser.Category.PrivateImport.category")])
    );
}
