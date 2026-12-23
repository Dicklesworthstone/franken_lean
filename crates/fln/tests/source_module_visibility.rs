//! Modern imports retain module visibility; legacy imports load checked private
//! implementations while private declarations retain their mangled names.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::{SourceOleanImportError, SourceOleanImportLimits};
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheck, SourceModuleCheckError, SourceModuleCheckLimits,
    SourceModuleSession,
};
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckError, OleanCheckLimits,
    OleanModuleInput, OleanWriteBudget, Outcome, SourceCheckLimits, SourceModuleInput,
};

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn private(module: &str, declaration: &str) -> Name {
    Name::num(n(&format!("_private.{module}")), 0).append_core(&n(declaration))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(2 * 1024 * 1024),
    )))
}

fn check(
    base: &Engine,
    files: &[(&str, &str)],
) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
    let names: Vec<_> = files.iter().map(|(name, _)| n(name)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    base.check_source_modules(&inputs, &n("Main"), &KVMap::new(), limits())
}

fn checked(base: &Engine, files: &[(&str, &str)]) -> SourceModuleCheck {
    check(base, files)
        .unwrap_or_else(|error| panic!("{files:?}: {error:?}"))
        .into_complete()
        .unwrap()
}

fn check_in_both_import_contexts(
    files: &[(&str, &str)],
) -> [Result<Outcome<SourceModuleCheck>, SourceModuleCheckError>; 2] {
    let names: Vec<_> = files.iter().map(|(name, _)| n(name)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    let options = KVMap::new();
    let initial = Engine::builder().build_empty();
    let receipt = fln::source_check::modules::imported::SourceOleanImport::empty(&options);
    [
        initial.check_source_modules(&inputs, &names[0], &options, limits()),
        receipt.check_source_modules(&inputs, &names[0], &options, limits(), None),
    ]
}

const ID: &str = "def identity.{u} {A : Sort u} (x : A) : A := x";
// A `module` file may import only `module` files, so its libraries say what they publish.
const PUBLIC_ID: &str =
    "module\nprelude\n@[expose] public def identity.{u} {A : Sort u} (x : A) : A := x";
const PUBLIC_HIDDEN: &str =
    "module\nprelude\n@[expose] public def hidden.{u} {A : Sort u} (x : A) : A := x";
const PRIVATE_ID: &str = "module\nprelude\ndef identity.{u} {A : Sort u} (x : A) : A := x";

#[test]
fn private_declarations_resolve_within_their_module_and_keep_user_namespaces() {
    // PrivateName.lean's mkPrivateNameCore uses a numeric zero component.
    let initial = Engine::builder().build_empty();
    let source = "\u{feff}module\r\nprelude\r\nnamespace Local\r\ndef identity.{u} {A : Sort u} (x : A) : A := x\r\ndef again.{u} {A : Sort u} (x : A) : A := identity x\r\nend Local\r\nopen Local\r\ndef use.{u} {A : Sort u} (x : A) : A := again x\r\ndef rooted.{u} {A : Sort u} (x : A) : A := _root_.Local.identity x";
    let result = checked(&initial, &[("Main", source)]);
    let environment = result.checked.engine.environment();
    for declaration in ["Local.identity", "Local.again", "use", "rooted"] {
        assert!(
            environment.contains(&private("Main", declaration)),
            "{declaration}"
        );
        assert!(!environment.contains(&n(declaration)), "{declaration}");
    }
    assert_eq!(result.checked.scope.private_module, Some(n("Main")));
    assert!(result.checked.scope.namespace.is_anonymous());
    assert!(initial.environment().is_empty());
}

#[test]
fn generated_theorems_export_checked_signatures_to_modern_importers() {
    use fln::ConstantInfo;
    use fln_elab::original_const_kinds::{OriginalConstKind, OriginalConstKinds};

    let seed = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let library = "module\nprelude\n@[expose] public section\n\
                   structure Prod (A B : Type) where\n  fst : A\n  snd : B\n\
                   inductive Chain where | nil | cons (head : Nat) (tail : Chain)\n\
                   axiom genuine : Prop";
    let equation = n("Chain.brecOn.eq");
    let legacy = checked(&seed, &[("Lib", library), ("Main", "prelude\nimport Lib")]);
    let modern = checked(
        &seed,
        &[
            ("Lib", library),
            ("Main", "module\nprelude\npublic import Lib"),
        ],
    );
    let public = modern.checked.engine.environment();
    let complete = legacy.checked.engine.environment();
    let Some(ConstantInfo::Thm(proof)) = complete.find(&equation) else {
        panic!("the private companion must contain the generated proof");
    };
    let Some(ConstantInfo::Axiom(header)) = public.find(&equation) else {
        panic!("a module import exposed the body of a generated theorem");
    };
    assert_eq!(header.base, proof.base);
    assert!(!header.is_unsafe);
    assert!(matches!(
        public.find(&n("Chain.brecOn")),
        Some(ConstantInfo::Defn(_))
    ));
    let kinds = OriginalConstKinds::read(public).unwrap();
    assert_eq!(kinds.get(&equation), Some(OriginalConstKind::Thm));
    assert_eq!(kinds.get(&n("genuine")), None);
}

#[test]
fn private_sibling_definitions_do_not_collide_or_escape() {
    let initial = Engine::builder().build_empty();
    let result = checked(
        &initial,
        &[
            ("Main", "module\nprelude\npublic import A\npublic import B"),
            ("A", PRIVATE_ID),
            ("B", PRIVATE_ID),
        ],
    );
    assert_eq!(result.module_order, [n("A"), n("B"), n("Main")]);
    assert_eq!(result.checked.commands, 2);
    assert!(result.checked.engine.environment().is_empty());
    let error = check(
        &initial,
        &[
            (
                "Main",
                "prelude\nimport A\ndef stolen.{u} {A : Sort u} (x : A) : A := identity x",
            ),
            ("A", PRIVATE_ID),
        ],
    )
    .unwrap_err();
    assert!(matches!(error, SourceModuleCheckError::Source { module, .. } if module == n("Main")));
    assert!(initial.environment().is_empty());
}

#[test]
fn private_imports_are_checked_but_do_not_transitively_export_names() {
    let initial = Engine::builder().build_empty();
    let library =
        "module\nprelude\nimport A\ndef localUse.{u} {A : Sort u} (x : A) : A := identity x";
    let main = "module\nprelude\npublic import B\npublic def use.{u} {A : Sort u} (x : A) : A := identity x";
    let error = check(
        &initial,
        &[("Main", main), ("B", library), ("A", PUBLIC_ID)],
    )
    .unwrap_err();
    assert!(matches!(error, SourceModuleCheckError::Source { module, .. } if module == n("Main")));
    let visible = "module\nprelude\npublic import B\npublic import A\npublic def use.{u} {A : Sort u} (x : A) : A := identity x";
    let result = checked(
        &initial,
        &[("Main", visible), ("B", library), ("A", PUBLIC_ID)],
    );
    assert_eq!(result.module_order, [n("A"), n("B"), n("Main")]);
    assert!(result.checked.engine.environment().contains(&n("identity")));
    assert!(
        !result
            .checked
            .engine
            .environment()
            .contains(&private("B", "localUse"))
    );
    // Even an unused private dependency must pass checking before publication.
    let error = check(
        &initial,
        &[
            ("Main", "prelude\nimport B"),
            ("B", "module\nprelude\nimport A"),
            ("A", "module\nprelude\ndef broken := absent"),
        ],
    )
    .unwrap_err();
    assert!(matches!(error, SourceModuleCheckError::Source { module, .. } if module == n("A")));
}

#[test]
fn private_records_inductives_recursion_and_simp_rules_work_locally() {
    let initial = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let source = "module\nprelude\nnamespace Local\nstructure Box where\n  value : Nat\ninductive Choice where\n| left\n| right\ndef tag (x : Choice) : Nat := match x with | Choice.left => 1 | Choice.right => 2\ndef record : Box := { value := 9 }\ndef count : Nat → Nat\n| 0 => 0\n| n + 1 => count n + 1\n@[simp] theorem unwrap (n : Nat) : count n = count n := by rfl\ntheorem field : record.value = 9 := by rfl\ntheorem chosen : tag Choice.left = 1 := by rfl\nend Local";
    let result = checked(&initial, &[("Main", source)]);
    for declaration in [
        "Local.Box",
        "Local.Choice",
        "Local.count",
        "Local.field",
        "Local.chosen",
    ] {
        assert!(
            result
                .checked
                .engine
                .environment()
                .contains(&private("Main", declaration)),
            "{declaration}"
        );
    }
    let imported = checked(
        &initial,
        &[
            ("Main", "module\nprelude\npublic import Lib"),
            ("Lib", source),
        ],
    );
    assert_eq!(
        fln_elab::source::scope::simp::read(imported.checked.engine.environment()).unwrap(),
        fln_elab::source::scope::simp::read(initial.environment()).unwrap(),
    );
    assert!(
        !imported
            .checked
            .engine
            .environment()
            .contains(&private("Lib", "Local.Box"))
    );
}

#[test]
fn implicit_init_remains_exported_through_a_module_with_other_private_imports() {
    // HeaderSyntax.imports gives implicit Init the public Import defaults;
    // only the explicitly written Secret import is private in this module.
    let names = [n("Main"), n("Lib"), n("Init"), n("Secret")];
    let sources = [
        "module\nprelude\npublic import Lib\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
        "module\nimport Secret\ndef localUse.{u} {A : Sort u} (x : A) : A := hidden (identity x)",
        PUBLIC_ID,
        PUBLIC_HIDDEN,
    ];
    let inputs: Vec<_> = names
        .iter()
        .zip(sources)
        .map(|(name, source)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    let options = KVMap::new();
    let initial = Engine::builder().build_empty();
    let direct = initial
        .check_source_modules(&inputs, &names[0], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let receipt = fln::source_check::modules::imported::SourceOleanImport::empty(&options);
    let projected = receipt
        .check_source_modules(&inputs, &names[0], &options, limits(), None)
        .unwrap()
        .into_complete()
        .unwrap();
    for result in [&direct, &projected] {
        assert_eq!(
            result.module_order,
            [n("Init"), n("Secret"), n("Lib"), n("Main")]
        );
        let environment = result.checked.engine.environment();
        assert!(environment.contains(&n("identity")));
        assert!(environment.contains(&n("use")));
        assert!(!environment.contains(&n("hidden")));
        assert!(!environment.contains(&private("Lib", "localUse")));
    }
    let mut forbidden = inputs;
    forbidden[0].source = b"module\nprelude\npublic import Lib\npublic def leak.{u} {A : Sort u} (x : A) : A := hidden x";
    assert!(
        initial
            .check_source_modules(&forbidden, &names[0], &options, limits())
            .is_err()
    );
    assert!(
        receipt
            .check_source_modules(&forbidden, &names[0], &options, limits(), None)
            .is_err()
    );
}

#[test]
fn public_imports_reexport_transitively_without_exposing_private_dependencies_or_declarations() {
    let files = [
        (
            "Main",
            "module\nprelude\npublic import Facade\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
        ),
        ("Facade", "module\nprelude\npublic import Wrapper"),
        (
            "Wrapper",
            "module\nprelude\nimport Secret\npublic import Api\ndef localUse.{u} {A : Sort u} (x : A) : A := hidden (identity x)",
        ),
        ("Api", PUBLIC_ID),
        ("Secret", PUBLIC_HIDDEN),
    ];
    for result in check_in_both_import_contexts(&files) {
        let checked = result.unwrap().into_complete().unwrap();
        assert_eq!(
            checked.module_order,
            [n("Secret"), n("Api"), n("Wrapper"), n("Facade"), n("Main")]
        );
        let environment = checked.checked.engine.environment();
        assert!(environment.contains(&n("identity")));
        assert!(environment.contains(&n("use")));
        assert!(!environment.contains(&n("hidden")));
        assert!(!environment.contains(&private("Wrapper", "localUse")));
    }
    for source in [
        "module\nprelude\npublic import Facade\npublic def leak.{u} {A : Sort u} (x : A) : A := hidden x",
        "module\nprelude\npublic import Facade\npublic def leak.{u} {A : Sort u} (x : A) : A := localUse x",
    ] {
        let mut invalid = files;
        invalid[0].1 = source;
        for result in check_in_both_import_contexts(&invalid) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Main"))
            );
        }
    }
}

#[test]
fn public_import_row_order_controls_instances_independently_of_earlier_private_rows() {
    // Both local views retain the root's first-discovery order. A downstream
    // modern root skips the private edge before discovering public rows, so its
    // equal-priority winner differs (pinned private/public #synth controls).
    for (imports, inside, outside) in [
        (
            "import A\npublic import B\npublic import A",
            "right",
            "left",
        ),
        (
            "import B\npublic import A\npublic import B",
            "left",
            "right",
        ),
    ] {
        let wrapper = format!(
            "module\nprelude\n{imports}\ndef localChoice : Token := Pick.value\ndef localProof (P : Token -> Prop) (h : P Token.{inside}) : P localChoice := h\n@[expose] public def exportedChoice : Token := Pick.value\ndef publicChoiceProof (P : Token -> Prop) (h : P Token.{inside}) : P exportedChoice := h"
        );
        let main = format!(
            "module\nprelude\npublic import Wrapper\npublic section\ndef chosen : Token := Pick.value\ndef choiceProof (P : Token -> Prop) (h : P Token.{outside}) : P chosen := h"
        );
        let files = [
            ("Main", main.as_str()),
            ("Wrapper", wrapper.as_str()),
            (
                "A",
                "module\nprelude\npublic import Base\n@[expose] public section\ninstance first : Pick := Pick.mk Token.left",
            ),
            (
                "B",
                "module\nprelude\npublic import Base\n@[expose] public section\ninstance second : Pick := Pick.mk Token.right",
            ),
            (
                "Base",
                "module\nprelude\n@[expose] public section\ninductive Token where\n| left\n| right\nclass Pick where\n  value : Token",
            ),
        ];
        for result in check_in_both_import_contexts(&files) {
            let checked = result.unwrap().into_complete().unwrap();
            assert!(
                checked
                    .checked
                    .engine
                    .environment()
                    .contains(&n("choiceProof"))
            );
        }
        let wrong = format!(
            "module\nprelude\npublic import Wrapper\npublic section\ndef chosen : Token := Pick.value\ndef wrongChoice (P : Token -> Prop) (h : P Token.{inside}) : P chosen := h"
        );
        let mut invalid = files;
        invalid[0].1 = &wrong;
        for result in check_in_both_import_contexts(&invalid) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Main"))
            );
        }
        let legacy = format!(
            "prelude\nimport Wrapper\ndef chosen : Token := Pick.value\ndef choiceProof (P : Token -> Prop) (h : P Token.{inside}) : P chosen := h"
        );
        let mut legacy_files = files;
        legacy_files[0].1 = &legacy;
        for result in check_in_both_import_contexts(&legacy_files) {
            let checked = result.unwrap().into_complete().unwrap();
            assert!(
                checked
                    .checked
                    .engine
                    .environment()
                    .contains(&n("choiceProof"))
            );
        }
    }
}

#[test]
fn changing_public_import_visibility_invalidates_cached_consumers_and_recovers() {
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [n("Main"), n("Wrapper"), n("Api")];
    let inputs = [
        SourceModuleInput {
            name: &names[0],
            source: b"module\nprelude\npublic import Wrapper\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
        },
        SourceModuleInput {
            name: &names[1],
            source: b"module\nprelude\npublic import Api",
        },
        SourceModuleInput {
            name: &names[2],
            source: PUBLIC_ID.as_bytes(),
        },
    ];
    let cold = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((cold.elaborated_modules, warm.reused_modules), (3, 3));
    let mut hidden = inputs;
    hidden[1].source = b"module\nprelude\nimport Api";
    assert!(matches!(
        session.check(&hidden, &names[0]),
        Err(SourceModuleCheckError::Source { module, .. }) if module == names[0]
    ));
    let recovered = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(recovered.reused_modules, 3);
    assert_eq!(
        recovered.checked.checked.result_logical_root,
        cold.checked.checked.result_logical_root
    );
}

#[test]
fn public_data_and_exposed_definitions_export_checked_bodies_and_generated_members() {
    let api = "module\nprelude\npublic inductive Bit where\n| off\n| on\npublic structure Envelope where\n  payload : Bit\n@[expose] public def selected : Envelope := Envelope.mk Bit.on\nprivate def secret : Bit := Bit.off\ndef localCheck : Bit := secret";
    let main = "module\nprelude\npublic import Api\npublic section\ndef observed : Bit := Envelope.payload selected\ndef correct (P : Bit -> Prop) (h : P Bit.on) : P observed := h";
    let files = [("Main", main), ("Api", api)];
    for result in check_in_both_import_contexts(&files) {
        let result = result.unwrap().into_complete().unwrap();
        let env = result.checked.engine.environment();
        for name in [
            "Bit",
            "Bit.on",
            "Bit.rec",
            "Envelope",
            "Envelope.mk",
            "Envelope.payload",
            "selected",
            "correct",
        ] {
            assert!(env.contains(&n(name)), "missing public member {name}");
        }
        assert!(!env.contains(&private("Api", "secret")));
        assert!(!env.contains(&private("Api", "localCheck")));
    }
    for name in ["secret", "localCheck"] {
        let main = format!("prelude\nimport Api\ndef stolen : Bit := {name}");
        for result in check_in_both_import_contexts(&[("Main", &main), ("Api", api)]) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Main"))
            );
        }
    }
}

#[test]
fn public_signatures_bodies_and_section_variables_cannot_use_private_dependencies() {
    let base = "module\nprelude\npublic inductive Bit where\n| off\n| on";
    let private_module = "module\nprelude\npublic import Base\npublic inductive Secret where\n| make\n@[expose] public def hiddenBit : Bit := Bit.on";
    for declaration in [
        "@[expose] public def stolen : Bit := hiddenBit",
        "@[expose] public def stolen : Secret := Secret.make",
        "public structure Leaked where\n  value : Secret",
        "def localValue : Bit := hiddenBit\n@[expose] public def stolen : Bit := localValue",
        "variable (x : Secret)\n@[expose] public def stolen := x",
        "inductive Local where\n| make\n@[expose] public def stolen : Local := Local.make",
    ] {
        let api = format!("module\nprelude\nimport Secret\npublic import Base\n{declaration}");
        for result in check_in_both_import_contexts(&[
            ("Main", "prelude\nimport Api"),
            ("Api", &api),
            ("Base", base),
            ("Secret", private_module),
        ]) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Api")),
                "{declaration}"
            );
        }
    }
}

#[test]
fn public_classes_export_metadata_without_lending_private_instance_dictionaries() {
    let api = "module\nprelude\npublic inductive Bit where\n| off\n| on\npublic class Pick where\n  value : Bit\ninstance hiddenChoice : Pick := Pick.mk Bit.off\ndef localChoice : Bit := Pick.value\n@[expose] public def choose [p : Pick] : Bit := Pick.value";
    let main = "module\nprelude\npublic import Api\npublic section\ninstance myChoice : Pick := Pick.mk Bit.on\ndef observed : Bit := choose\ndef correct (P : Bit -> Prop) (h : P Bit.on) : P observed := h";
    for result in check_in_both_import_contexts(&[("Main", main), ("Api", api)]) {
        let result = result.unwrap().into_complete().unwrap();
        let env = result.checked.engine.environment();
        assert!(env.contains(&n("correct")));
        assert!(!env.contains(&private("Api", "hiddenChoice")));
    }
    for result in check_in_both_import_contexts(&[
        (
            "Main",
            "module\nprelude\npublic import Api\npublic def stolen : Bit := choose",
        ),
        ("Api", api),
    ]) {
        assert!(
            matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Main"))
        );
    }
    let invalid = format!("{api}\n@[expose] public def stolen : Bit := Pick.value");
    for result in
        check_in_both_import_contexts(&[("Main", "prelude\nimport Api"), ("Api", &invalid)])
    {
        assert!(
            matches!(result, Err(SourceModuleCheckError::Source { module, .. }) if module == n("Api"))
        );
    }
}

#[test]
fn exposed_public_sections_restore_visibility_and_private_names_cannot_collide() {
    let api = "module\nprelude\n@[expose] public section\ninductive Bit where\n| off\n| on\ndef first : Bit := Bit.on\nprivate def secret : Bit := Bit.off\nsection Inner\ndef second : Bit := first\nend Inner\nend\ndef hiddenAfter : Bit := secret";
    let main = "module\nprelude\npublic import Api\npublic section\ndef observed : Bit := second\ndef correct (P : Bit -> Prop) (h : P Bit.on) : P observed := h";
    for result in check_in_both_import_contexts(&[("Main", main), ("Api", api)]) {
        let result = result.unwrap().into_complete().unwrap();
        let env = result.checked.engine.environment();
        assert!(env.contains(&n("first")) && env.contains(&n("second")));
        assert!(!env.contains(&private("Api", "secret")));
        assert!(!env.contains(&private("Api", "hiddenAfter")));
    }
    for body in [
        "def duplicate.{u} {A : Sort u} (x : A) : A := x\n@[expose] public def duplicate.{u} {A : Sort u} (x : A) : A := x",
        "@[expose] public def duplicate.{u} {A : Sort u} (x : A) : A := x\nprivate def duplicate.{u} {A : Sort u} (x : A) : A := x",
    ] {
        let source = format!("module\nprelude\n{body}");
        for result in check_in_both_import_contexts(&[("Main", &source)]) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { .. })),
                "{body}"
            );
        }
    }
}

#[test]
fn hidden_public_definitions_enter_both_import_contexts_without_exporting_values() {
    for body in [
        "public def hiddenBody.{u} {A : Sort u} (x : A) : A := x",
        "@[expose] public section\n@[no_expose] def hiddenBody.{u} {A : Sort u} (x : A) : A := x\nend",
    ] {
        let api = format!("module\nprelude\n{body}");
        for result in check_in_both_import_contexts(&[("Api", &api)]) {
            let checked = result.unwrap().into_complete().unwrap();
            assert!(matches!(
                checked.checked.engine.environment().find(&n("hiddenBody")),
                Some(fln_env::constants::ConstantInfo::Defn(_))
            ));
        }
        for result in check_in_both_import_contexts(&[
            ("Main", "module\nprelude\npublic import Api"),
            ("Api", &api),
        ]) {
            let checked = result.unwrap().into_complete().unwrap();
            assert!(
                matches!(checked.checked.engine.environment().find(&n("hiddenBody")),
                Some(fln_env::constants::ConstantInfo::Axiom(signature)) if !signature.is_unsafe)
            );
        }
    }
}

#[test]
fn public_declaration_visibility_changes_invalidate_cached_consumers_atomically() {
    let mut session = SourceModuleSession::new(
        Engine::builder().build_empty(),
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [n("Main"), n("Api")];
    let api = "module\nprelude\n@[expose] public def identity.{u} {A : Sort u} (x : A) : A := x";
    let main = "prelude\nimport Api\ndef use.{u} {A : Sort u} (x : A) : A := identity x";
    let mut files = [
        SourceModuleInput {
            name: &names[0],
            source: main.as_bytes(),
        },
        SourceModuleInput {
            name: &names[1],
            source: api.as_bytes(),
        },
    ];
    let cold = session
        .check(&files, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .check(&files, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((cold.elaborated_modules, warm.reused_modules), (2, 2));
    files[1].source = PRIVATE_ID.as_bytes();
    assert!(
        matches!(session.check(&files, &names[0]), Err(SourceModuleCheckError::Source { module, .. }) if module == names[0])
    );
    files[1].source = api.as_bytes();
    let recovered = session
        .check(&files, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(recovered.reused_modules, 2);
    assert_eq!(
        recovered.checked.checked.result_logical_root,
        cold.checked.checked.result_logical_root
    );
}

#[test]
fn private_names_cannot_shadow_an_imported_public_declaration() {
    let initial = Engine::builder().build_empty();
    let source = format!("module\nprelude\nimport Lib\n{ID}");
    let error = check(&initial, &[("Main", &source), ("Lib", PUBLIC_ID)]).unwrap_err();
    assert!(
        error.to_string().contains("a non-private declaration"),
        "{error}"
    );
    assert!(initial.environment().is_empty());
}

#[test]
fn cached_module_scopes_and_private_dependency_changes_keep_visibility() {
    let initial = Engine::builder().build_empty();
    let mut session = SourceModuleSession::new(
        initial,
        KVMap::new(),
        limits(),
        SourceModuleCacheLimits::default(),
    );
    let names = [n("Main"), n("Lib")];
    let main = "module\nprelude\nimport Lib\ndef use.{u} {A : Sort u} (x : A) : A := identity x";
    let inputs = [
        SourceModuleInput {
            name: &names[0],
            source: main.as_bytes(),
        },
        SourceModuleInput {
            name: &names[1],
            source: PUBLIC_ID.as_bytes(),
        },
    ];
    let cold = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    let warm = session
        .check(&inputs, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!((cold.elaborated_modules, warm.reused_modules), (2, 2));
    assert_eq!(
        cold.checked.checked.result_logical_root,
        warm.checked.checked.result_logical_root
    );
    assert_eq!(
        warm.checked.checked.scope.private_module,
        Some(names[0].clone())
    );
    let hidden = [
        inputs[0],
        SourceModuleInput {
            name: &names[1],
            source: PRIVATE_ID.as_bytes(),
        },
    ];
    assert!(session.check(&hidden, &names[0]).is_err());
    assert_eq!(
        session
            .check(&inputs, &names[0])
            .unwrap()
            .into_complete()
            .unwrap()
            .reused_modules,
        2
    );
    let empty = [SourceModuleInput {
        name: &names[0],
        source: b"module\nprelude\n",
    }];
    let empty = session
        .check(&empty, &names[0])
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        empty.checked.checked.scope.private_module,
        Some(names[0].clone())
    );
}

#[test]
fn meta_imports_resolve_their_declared_module_before_source_checking() {
    let initial = Engine::builder().build_empty();
    for clause in [
        "meta import Missing",
        "public meta import Missing",
        "meta import all Missing",
    ] {
        let source = format!("\u{feff}module\r\nprelude\r\n{clause}");
        let error = check(&initial, &[("Main", &source)]).unwrap_err();
        assert!(
            matches!(error, SourceModuleCheckError::MissingModule { importer, module }
                if importer == n("Main") && module == n("Missing"))
        );
    }
    assert!(initial.environment().is_empty());
}

#[test]
fn meta_imports_preserve_private_and_public_data_visibility() {
    for modifier in ["", "meta "] {
        let wrapper = format!(
            "module\nprelude\n{modifier}import Secret\npublic {modifier}import Api\n\
             noncomputable def localUse.{{u}} {{A : Sort u}} (x : A) : A := hidden (identity x)"
        );
        // Compiled code may not call what is imported only as `meta`; its types and proofs may.
        let files = [
            (
                "Main",
                "module\nprelude\npublic meta import Wrapper\n\
                 public noncomputable def use.{u} {A : Sort u} (x : A) : A := identity x",
            ),
            ("Wrapper", wrapper.as_str()),
            ("Api", PUBLIC_ID),
            ("Secret", PUBLIC_HIDDEN),
        ];
        for result in check_in_both_import_contexts(&files) {
            let checked = result.unwrap().into_complete().unwrap();
            let environment = checked.checked.engine.environment();
            assert!(environment.contains(&n("identity")));
            assert!(environment.contains(&n("use")));
            assert!(!environment.contains(&n("hidden")));
            assert!(!environment.contains(&private("Wrapper", "localUse")));
        }
        let mut forbidden = files;
        forbidden[0].1 = "module\nprelude\npublic meta import Wrapper\n\
                         public noncomputable def leak.{u} {A : Sort u} (x : A) : A := hidden x";
        for result in check_in_both_import_contexts(&forbidden) {
            assert!(
                matches!(result, Err(SourceModuleCheckError::Source { module, .. })
                    if module == n("Main"))
            );
        }
    }
}

#[test]
fn import_all_resolves_its_declared_module_before_source_checking() {
    let initial = Engine::builder().build_empty();
    let error = check(&initial, &[("Main", "module\nprelude\nimport all Missing")]).unwrap_err();
    assert!(
        matches!(error, SourceModuleCheckError::MissingModule { importer, module }
        if importer == n("Main") && module == n("Missing"))
    );
    assert!(initial.environment().is_empty());
}

#[test]
fn module_system_artifacts_preserve_private_proofs_and_require_their_companions() {
    // The polymorphic identity needs the compiler's two carrier markers.
    // Import a real predecessor so Main still has no public names.
    let initial = Engine::builder().build_empty();
    let markers = n("Markers");
    let main = n("Main");
    let inputs = [
        SourceModuleInput {
            name: &markers,
            source: b"module\nprelude\npublic axiom lcAny : Type\npublic axiom lcErased : Type",
        },
        SourceModuleInput {
            name: &main,
            source:
                b"module\nprelude\nimport Markers\ndef identity.{u} {A : Sort u} (x : A) : A := x",
        },
    ];
    let built = initial
        .compile_source_modules(
            &inputs,
            &main,
            &KVMap::new(),
            limits(),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(built.artifacts.len(), 2);
    assert_eq!(built.artifacts[0].name, markers);
    let marker_parts = built.artifacts[0].companions.as_ref().unwrap();
    let predecessor = || OleanModuleInput {
        name: &markers,
        artifact: &built.artifacts[0].bytes,
        server_artifact: Some(&marker_parts.server),
        private_artifact: Some(&marker_parts.private),
    };
    let artifact = &built.artifacts[1];
    assert_eq!(artifact.name, main);
    let parts = artifact.companions.as_ref().unwrap();
    let public = fln_olean::region::OleanView::parse(&artifact.bytes)
        .unwrap()
        .module_data(fln::OleanWalkBudget::default())
        .unwrap();
    assert!(public.is_module);
    assert!(public.const_names.is_empty());
    let import_limits = || {
        SourceOleanImportLimits::new(OleanCheckLimits::new(
            4 * 1024 * 1024,
            limits().source.admission.kernel,
        ))
    };
    let missing = initial
        .import_olean_modules_for_source(
            &[
                predecessor(),
                OleanModuleInput {
                    name: &main,
                    artifact: &artifact.bytes,
                    server_artifact: None,
                    private_artifact: None,
                },
            ],
            std::slice::from_ref(&main),
            &KVMap::new(),
            import_limits(),
        )
        .unwrap_err();
    assert!(matches!(missing, SourceOleanImportError::Check(error)
    if matches!(*error, OleanCheckError::MissingCompanionParts {
        missing_server: true, missing_private: true, ..
    })));
    let imported = initial
        .import_olean_modules_for_source(
            &[
                predecessor(),
                OleanModuleInput {
                    name: &main,
                    artifact: &artifact.bytes,
                    server_artifact: Some(&parts.server),
                    private_artifact: Some(&parts.private),
                },
            ],
            std::slice::from_ref(&main),
            &KVMap::new(),
            import_limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(
        imported
            .engine
            .environment()
            .contains(&private("Main", "identity"))
    );
    assert!(
        imported
            .engine
            .check_source_files(
                &[b"def leaked.{u} {A : Sort u} (x : A) : A := identity x"],
                &KVMap::new(),
                limits().source,
            )
            .is_err()
    );
    assert!(initial.environment().is_empty());
}

#[test]
fn exported_equation_proofs_reuse_checked_bodies_without_unhiding_definitions() {
    use fln::ConstantInfo;
    use fln_env::constants::{AxiomVal, ConstantVal, TheoremVal};
    use fln_olean::format;
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, encode_module};

    let initial = Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let options = KVMap::new();
    let initial_root = initial.logical_root(&options);
    let checked = initial
        .check_source_files(
            &[b"def HiddenCarrier : Type := Nat\ntheorem carrierEquation : HiddenCarrier = Nat := rfl\n"],
            &options,
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let implementation = checked
        .engine
        .environment()
        .find(&n("HiddenCarrier"))
        .unwrap()
        .clone();
    let theorem = checked
        .engine
        .environment()
        .find(&n("carrierEquation"))
        .unwrap()
        .clone();
    assert!(matches!(implementation, ConstantInfo::Defn(_)));
    assert!(matches!(theorem, ConstantInfo::Thm(_)));
    let header = ConstantInfo::Axiom(AxiomVal {
        base: implementation.constant_val().clone(),
        is_unsafe: false,
    });
    let import = |public: &[ConstantInfo], complete: &[ConstantInfo]| {
        let parts: Vec<_> = [public, public, complete]
            .into_iter()
            .enumerate()
            .map(|(index, constants)| {
                encode_module(
                    ModuleWriteInput {
                        is_module: true,
                        imports: &[],
                        constants,
                        extra_const_names: &[],
                    },
                    OleanWriteHeader {
                        version: format::OLEAN_ACCEPTED_VERSIONS[0],
                        flags: 1,
                        lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
                        githash: format::PIN_COMMIT,
                        base_addr: (1_u64 << 40) + ((index as u64) << 30),
                    },
                    OleanWriteBudget::default(),
                )
                .unwrap()
                .bytes
            })
            .collect();
        let module = n("Headers");
        initial.import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &module,
                artifact: &parts[0],
                server_artifact: Some(&parts[1]),
                private_artifact: Some(&parts[2]),
            }],
            std::slice::from_ref(&module),
            &options,
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                8 << 20,
                limits().source.admission.kernel,
            )),
        )
    };
    let public = [header, theorem.clone()];
    let complete = [implementation.clone(), theorem.clone()];
    let receipt = import(&public, &complete).unwrap().into_complete().unwrap();
    let receipt_root = receipt.engine.logical_root(&options);
    let main = n("Main");
    let consume = |source: &[u8]| {
        receipt.check_source_modules(
            &[SourceModuleInput {
                name: &main,
                source,
            }],
            &main,
            &options,
            limits(),
            None,
        )
    };
    let result = consume(b"module\nprelude\npublic import Headers\npublic theorem useEquation : HiddenCarrier = Nat := carrierEquation\n")
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(matches!(
        result
            .checked
            .engine
            .environment()
            .find(&n("HiddenCarrier")),
        Some(ConstantInfo::Axiom(_))
    ));
    assert_eq!(
        result.checked.engine.environment().find(theorem.name()),
        Some(&theorem)
    );
    assert!(
        consume(b"module\nprelude\npublic import Headers\npublic theorem cannotUnfold : HiddenCarrier = Nat := rfl\n")
            .is_err()
    );

    // An exact private proof is required, not just matching declaration names
    // and types. The private implementation must itself pass the council too.
    let mut different_proof = theorem.clone();
    let ConstantInfo::Thm(proof) = &mut different_proof else {
        unreachable!()
    };
    proof.value = fln::Expr::const_(n("True.intro"), Vec::new());
    let mismatch = import(&[public[0].clone(), different_proof], &complete).unwrap_err();
    assert!(
        matches!(
            &mismatch,
            SourceOleanImportError::Check(error) if matches!(error.as_ref(),
                OleanCheckError::ModuleDecode {
                    module,
                    error: fln::OleanDecodeError::CompanionDeclaration {
                        part: fln::OleanCompanionPart::Private,
                        error: fln::OleanDeclarationError::CompanionDeclarationMismatch { name },
                    },
                } if *module == n("Headers") && *name == n("carrierEquation"))
        ),
        "{mismatch:?}"
    );
    let mut different_implementation = implementation;
    let ConstantInfo::Defn(definition) = &mut different_implementation else {
        unreachable!()
    };
    definition.value = fln::Expr::const_(n("Bool"), Vec::new());
    assert!(matches!(
        import(&public, &[different_implementation, theorem]),
        Err(SourceOleanImportError::Check(_))
    ));

    // Reusing a proof must not make its private assumptions disappear from
    // dependency inspection. Public theorem types and proof references remain
    // in the selected public world even when admission used hidden bodies.
    let assumption_name = private("Headers", "assumption");
    let assumption = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: assumption_name.clone(),
            level_params: Vec::new(),
            type_: fln::Expr::const_(n("True"), Vec::new()),
        },
        is_unsafe: false,
    });
    let dependent = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: n("dependentProof"),
            level_params: Vec::new(),
            type_: fln::Expr::const_(n("True"), Vec::new()),
        },
        value: fln::Expr::const_(assumption_name.clone(), Vec::new()),
        all: vec![n("dependentProof")],
    });
    let hidden = import(
        std::slice::from_ref(&dependent),
        &[assumption, dependent.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let error = hidden
        .check_source_modules(
            &[SourceModuleInput {
                name: &main,
                source: b"module\nprelude\npublic import Headers\n",
            }],
            &main,
            &options,
            limits(),
            None,
        )
        .unwrap_err();
    assert!(
        matches!(&error, SourceModuleCheckError::ImportDeclarations { error, .. }
        if matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if declaration == &n("dependentProof")
                && names.as_slice() == std::slice::from_ref(&assumption_name)))
    );
    assert_eq!(receipt.engine.logical_root(&options), receipt_root);
    assert_eq!(initial.logical_root(&options), initial_root);
}

#[test]
fn module_without_prelude_requires_its_real_implicit_init_dependency() {
    let initial = Engine::builder().build_empty();
    let main = "module\ndef use.{u} {A : Sort u} (x : A) : A := identity x";
    assert!(matches!(
        check(&initial, &[("Main", main)]),
        Err(SourceModuleCheckError::MissingModule { module, .. }) if module == n("Init")
    ));
    let result = checked(&initial, &[("Main", main), ("Init", PUBLIC_ID)]);
    assert_eq!(result.module_order, [n("Init"), n("Main")]);
    assert!(
        result
            .checked
            .engine
            .environment()
            .contains(&private("Main", "use"))
    );
}
