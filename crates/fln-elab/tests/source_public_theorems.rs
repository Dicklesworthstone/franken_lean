//! A split theorem elaboration is an untrusted candidate with a fixed public
//! signature. The engine integration target checks publication through both seats.
#![forbid(unsafe_code)]

use fln_core::{
    expr::{BinderInfo, Expr},
    level::Level,
    name::Name,
    outcome::Outcome,
};
use fln_elab::source::{
    self, TheoremWorlds,
    scope::{SourceScope, simp},
};
use fln_env::{
    constants::{AxiomVal, ConstantInfo, ConstantVal},
    environment::Environment,
};
use fln_kernel::{
    Declaration, check,
    verdict::{Budget, Verdict},
};

fn n(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

fn module() -> SourceScope {
    SourceScope {
        namespace: n("API"),
        private_module: Some(n("Main")),
        ..SourceScope::default()
    }
}

fn checked_info(environment: &Environment, declaration: Declaration) -> Environment {
    assert!(matches!(
        check(environment, &declaration, budget()),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    let info = match declaration {
        Declaration::Axiom(value) => ConstantInfo::Axiom(value),
        Declaration::Defn(value) => ConstantInfo::Defn(value),
        _ => panic!("fixture must be an axiom or definition"),
    };
    environment.add_decl(info).unwrap()
}

fn axiom(environment: &Environment, name: &str, parameters: Vec<Name>, type_: Expr) -> Environment {
    checked_info(
        environment,
        Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(name),
                level_params: parameters,
                type_,
            },
            is_unsafe: false,
        }),
    )
}

#[test]
fn theorem_candidate_retains_private_proof_but_exact_public_statement() {
    let public = Environment::new();
    let scope = module();
    let helper = fln_parse::parse_definition(b"def helper (P : Prop) (h : P) : P := h").unwrap();
    let helper =
        source::scope::elaborate_definition(helper.syntax(), &public, budget(), &scope).unwrap();
    let private = checked_info(&public, helper);
    let syntax =
        fln_parse::parse_definition(b"public theorem witness (P : Prop) (h : P) : P := helper P h")
            .unwrap();
    let worlds = TheoremWorlds {
        public: &public,
        private: &private,
        public_scope: &scope,
        private_scope: &scope,
    };
    let elaborated = source::elaborate_public_theorem(syntax.syntax(), &worlds, budget()).unwrap();
    assert!(elaborated.local_functions.is_empty());
    let theorem = elaborated.declaration;
    let Declaration::Thm(value) = &theorem else {
        panic!("the proof remains a theorem candidate")
    };
    assert_eq!(value.base.name, n("API.witness"));
    assert!(matches!(
        check(&private, &theorem, budget()),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    assert!(matches!(
        check(&public, &theorem, budget()),
        Outcome::Complete(Verdict::Rejected { .. })
    ));
    let signature = Declaration::Axiom(AxiomVal {
        base: value.base.clone(),
        is_unsafe: false,
    });
    assert!(matches!(
        check(&public, &signature, budget()),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    assert!(!private.contains(&n("API.witness")));
    assert!(public.is_empty());
}

#[test]
fn the_statement_alone_is_that_of_the_whole_theorem() {
    let world = checked_info(
        &Environment::new(),
        source::scope::elaborate_definition(
            fln_parse::parse_definition(b"def twice (P : Prop) : Prop := P -> P -> P")
                .unwrap()
                .syntax(),
            &Environment::new(),
            budget(),
            &SourceScope::default(),
        )
        .unwrap(),
    );
    let worlds = |scope| TheoremWorlds {
        public: &world,
        private: &world,
        public_scope: scope,
        private_scope: scope,
    };
    let public_scope = module();
    let mut universal = module();
    universal.universes = vec![n("w")];
    for text in [
        "theorem t (P : Prop) (h : P) : P := h",
        "theorem t : (P : Prop) -> P -> P := fun P h => h",
        "theorem t {P Q : Prop} (h : P) : Q -> P := fun _ => h",
        "theorem t (P : Prop) : twice P := fun h _ => h",
        "theorem t.{u} (a : Sort u) (P : a -> Prop) (x : a) (h : P x) : P x := h",
        "theorem t (a : Sort w) (P : a -> Prop) (x : a) (h : P x) : P x := h",
        "theorem t (a : Type _) (P : a -> Prop) (x : a) (h : P x) : P x := h",
        "theorem t (h : P) : P := h",
        "theorem t (P : Prop) : let Q := P; Q -> Q := fun h => h",
        "protected theorem x.t (P : Prop) (h : P) : P := h",
        // A header's proof that is more than a variable becomes a theorem of its own
        // (`runTactic`'s `mkAuxTheorem`).
        "theorem t (Q : (P : Prop) -> P -> Prop) (P : Prop) (h : P) \
         (q : Q P (by exact (fun r : P => r) h)) : Q P (by exact (fun r : P => r) h) := q",
    ] {
        let public = fln_parse::parse_definition(format!("public {text}").as_bytes());
        let public = public.expect(text);
        let syntax = fln_parse::parse_definition(text.as_bytes()).expect(text);
        let syntax = syntax.syntax();
        for scope in [&public_scope, &universal] {
            let whole = source::elaborate_public_theorem(public.syntax(), &worlds(scope), budget());
            let alone = source::public_theorem_statement(public.syntax(), &worlds(scope), budget());
            let plain = source::theorem_statement(syntax, &world, budget(), scope);
            let Ok(whole) = whole else {
                // Only for want of the universe that the other scope has.
                assert!(
                    text.contains('w') && scope.universes.is_empty(),
                    "{text}: {whole:?}"
                );
                assert!(alone.is_err() && plain.is_err(), "{text}");
                continue;
            };
            let alone = alone.expect(text);
            assert!(
                whole
                    .auxiliary_declarations
                    .starts_with(&alone.auxiliary_declarations),
                "{text}: {alone:?}"
            );
            assert_eq!(
                alone.auxiliary_declarations.is_empty(),
                !text.contains("by"),
                "{text}"
            );
            let Declaration::Thm(whole) = whole.declaration else {
                panic!("{text}: not a theorem")
            };
            assert_eq!(alone.base, whole.base, "{text}");
            let whole =
                source::scope::elaborate_definition_with_effects(syntax, &world, budget(), scope)
                    .expect(text);
            let plain = plain.expect(text);
            assert!(
                whole
                    .auxiliary_declarations
                    .starts_with(&plain.auxiliary_declarations),
                "{text}: {plain:?}"
            );
            let Declaration::Thm(whole) = whole.declaration else {
                panic!("{text}: not a theorem")
            };
            assert_eq!(plain.base, whole.base, "{text}");
        }
    }
    // Whether the proof is right does not matter, and neither does what it needs.
    for wrong in [
        "public theorem t (P Q : Prop) (h : P) : Q := h",
        "public theorem t (P Q : Prop) (h : P) : Q := missing h",
    ] {
        let syntax = fln_parse::parse_definition(wrong.as_bytes()).unwrap();
        let scope = &public_scope;
        assert!(
            source::elaborate_public_theorem(syntax.syntax(), &worlds(scope), budget()).is_err()
        );
        let statement =
            source::public_theorem_statement(syntax.syntax(), &worlds(scope), budget()).unwrap();
        assert_eq!(statement.base.name, n("API.t"));
        assert_eq!(
            source::theorem_statement(syntax.syntax(), &world, budget(), scope).unwrap(),
            statement
        );
    }
    // Not a type.
    let syntax = fln_parse::parse_definition(b"public theorem t : twice := missing").unwrap();
    assert!(
        source::public_theorem_statement(syntax.syntax(), &worlds(&public_scope), budget())
            .is_err()
    );
}

#[test]
fn private_header_names_are_refused_before_proof_elaboration() {
    let public = Environment::new();
    let hidden = Name::num(n("_private.Main"), 0).append_core(&n("API.Secret"));
    let private = checked_info(
        &public,
        Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: hidden,
                level_params: Vec::new(),
                type_: Expr::sort(Level::zero()),
            },
            is_unsafe: false,
        }),
    );
    let scope = module();
    let syntax =
        fln_parse::parse_definition(b"public theorem leak (h : Secret) : Secret := h").unwrap();
    assert!(
        source::elaborate_public_theorem(
            syntax.syntax(),
            &TheoremWorlds {
                public: &public,
                private: &private,
                public_scope: &scope,
                private_scope: &scope
            },
            budget()
        )
        .is_err()
    );
    assert!(public.is_empty());
}

#[test]
fn forward_simp_interfaces_classify_propositions_and_reject_data_axioms() {
    let env = axiom(
        &Environment::new(),
        "P",
        Vec::new(),
        Expr::sort(Level::zero()),
    );
    let env = axiom(&env, "proof", Vec::new(), Expr::const_(n("P"), Vec::new()));
    let env = axiom(&env, "Data", Vec::new(), Expr::sort(Level::one()));
    let env = axiom(
        &env,
        "value",
        Vec::new(),
        Expr::const_(n("Data"), Vec::new()),
    );
    let telescope = Expr::forall_e(
        n("Q"),
        Expr::sort(Level::zero()),
        Expr::forall_e(
            n("h"),
            Expr::bvar(0).unwrap(),
            Expr::bvar(1).unwrap(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let env = axiom(&env, "identityProof", Vec::new(), telescope);
    let applied_predicate = Expr::forall_e(
        n("Q"),
        Expr::forall_e(
            n("x"),
            Expr::const_(n("Data"), Vec::new()),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        ),
        Expr::forall_e(
            n("x"),
            Expr::const_(n("Data"), Vec::new()),
            Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let env = axiom(&env, "predicateProof", Vec::new(), applied_predicate);
    for name in ["proof", "identityProof", "predicateProof"] {
        let next = simp::update(&env, &n(name), Some((1000, false))).unwrap();
        assert_eq!(simp::read(&next).unwrap()[0].declaration, n(name));
        assert!(simp::read(&env).unwrap().is_empty());
    }
    for name in ["P", "Data", "value"] {
        assert!(
            matches!(
                simp::update(&env, &n(name), Some((1000, false))),
                Err(simp::SimpSetError::UnsupportedDeclaration(_))
            ),
            "{name}"
        );
    }
    assert!(simp::update(&env, &n("proof"), Some((1000, true))).is_err());
}

#[test]
fn simp_proposition_classifier_instantiates_universes_once() {
    let u = n("u");
    let env = axiom(
        &Environment::new(),
        "Family",
        vec![u.clone()],
        Expr::sort(Level::param(u.clone())),
    );
    let env = axiom(
        &env,
        "proposition",
        Vec::new(),
        Expr::const_(n("Family"), vec![Level::zero()]),
    );
    let env = axiom(
        &env,
        "data",
        Vec::new(),
        Expr::const_(n("Family"), vec![Level::one()]),
    );
    let env = axiom(
        &env,
        "polymorphic",
        vec![u.clone()],
        Expr::const_(n("Family"), vec![Level::param(u)]),
    );
    assert!(simp::update(&env, &n("proposition"), Some((1000, false))).is_ok());
    for name in ["data", "polymorphic"] {
        assert!(matches!(
            simp::update(&env, &n(name), Some((1000, false))),
            Err(simp::SimpSetError::UnsupportedDeclaration(_))
        ));
    }
}
