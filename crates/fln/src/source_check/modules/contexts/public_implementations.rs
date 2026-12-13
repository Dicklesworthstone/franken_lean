//! Primary artifacts may retain proofs and unsafe bodies checked with private data.
//! Real three-part codec inputs exercise admission and the source projection.
use super::*;
use crate::source_check::modules::imported::{
    SourceOleanImport, SourceOleanImportError, SourceOleanImportLimits,
};
use fln_core::expr::{Expr, Literal, NatLit};
use fln_core::level::Level;
use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal, ReducibilityHints, TheoremVal};
use fln_olean::format;
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn private(label: &str) -> Name {
    Name::str(Name::num(name("_private.Implementations"), 0), label)
}

fn natural(value: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(value)))
}

fn constant(name: Name) -> Expr {
    Expr::const_(name, Vec::new())
}

fn definition(name: Name, type_: Expr, value: Expr, safety: DefinitionSafety) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: Vec::new(),
            type_,
        },
        value,
        hints: ReducibilityHints::Abbrev,
        safety,
        all: vec![name],
    })
}

fn owner(safety: DefinitionSafety) -> ConstantInfo {
    definition(
        name("implementation"),
        constant(name("Nat")),
        constant(private("helper")),
        safety,
    )
}

fn helper() -> ConstantInfo {
    definition(
        private("helper"),
        constant(name("Nat")),
        natural(7),
        DefinitionSafety::Safe,
    )
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(2 << 20),
    )))
}

fn receipt(
    exported: &[ConstantInfo],
    complete: &[ConstantInfo],
) -> Result<Outcome<SourceOleanImport>, SourceOleanImportError> {
    let parts: Vec<_> = [exported, exported, complete]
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
                WriteBudget::default(),
            )
            .unwrap()
            .bytes
        })
        .collect();
    let module = name("Implementations");
    Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap()
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &module,
                artifact: &parts[0],
                server_artifact: Some(&parts[1]),
                private_artifact: Some(&parts[2]),
            }],
            std::slice::from_ref(&module),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                8 << 20,
                limits().source.admission.kernel,
            )),
        )
}

fn project(
    receipt: &SourceOleanImport,
) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
    let main = name("Main");
    receipt.check_source_modules(
        &[SourceModuleInput {
            name: &main,
            source:
                b"module\nprelude\npublic import Implementations\npublic def answer : Nat := 42\n",
        }],
        &main,
        &KVMap::new(),
        limits(),
        None,
    )
}

/// A primary decode and an independent reading that disagree about `declaration` leave the
/// projection without an answer. `frontier_error_verdict` (fln-admission) types
/// `IndependentReadingDiffers` as a dependency-unavailable inconclusive (FL-INV-07): one of the
/// two readers is wrong, so the module is neither accepted nor refused.
fn assert_reading_disagreement(receipt: &SourceOleanImport, declaration: &str) {
    let expected = format!(
        "the independent checker's reading of `{declaration}` is not the primary decode's: \
         declaration is absent from the independent reader's table"
    );
    let outcome = project(receipt);
    assert!(
        matches!(&outcome, Ok(Outcome::Inconclusive(inconclusive))
            if matches!(&inconclusive.cause,
                fln_core::outcome::InconclusiveCause::DependencyUnavailable { what }
                    if what.text() == expected)),
        "{outcome:?}"
    );
}

fn missing(error: SourceModuleCheckError, declaration: &Name, missing: &Name) {
    let SourceModuleCheckError::ImportDeclarations { module, error } = error else {
        panic!("expected exported dependency refusal: {error:?}")
    };
    assert_eq!(module, name("Implementations"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration: actual, names }
            if actual == declaration && names == std::slice::from_ref(missing)),
        "{error:?}"
    );
}

#[test]
fn exported_unsafe_bodies_reuse_complete_admission_without_exposing_private_helpers() {
    let exported = owner(DefinitionSafety::Unsafe);
    let receipt = receipt(
        std::slice::from_ref(&exported),
        &[helper(), exported.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let root = receipt.engine.logical_root(&KVMap::new());
    assert!(receipt.engine.environment().contains(&private("helper")));
    let checked = project(&receipt).unwrap().into_complete().unwrap();
    let environment = checked.checked.engine.environment();
    assert_eq!(environment.find(exported.name()), Some(&exported));
    assert!(!environment.contains(&private("helper")));
    assert!(environment.contains(&name("answer")));
    assert_eq!(receipt.engine.logical_root(&KVMap::new()), root);

    // The primary file remains incomplete on its own. The fix requires the
    // private receipt; it does not relax the ordinary declaration planner.
    let primary = receipt.contexts.modules[&name("Implementations")]
        .public
        .as_ref()
        .unwrap()
        .decoded
        .as_ref()
        .clone();
    assert!(matches!(
        receipt.contexts.origin.check_decoded_olean(
            primary,
            &KVMap::new(),
            OleanCheckLimits::new(8 << 20, limits().source.admission.kernel),
        ),
        Err(OleanCheckError::MissingConstants { declaration, names })
            if declaration == name("implementation") && names == [private("helper")]
    ));
}

#[test]
fn public_implementation_projection_still_checks_the_primary_independent_reading() {
    let exported = owner(DefinitionSafety::Unsafe);
    let mut receipt = receipt(
        std::slice::from_ref(&exported),
        &[helper(), exported.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let public = receipt
        .contexts
        .modules
        .get_mut(&name("Implementations"))
        .unwrap()
        .public
        .as_mut()
        .unwrap();
    Arc::make_mut(&mut public.decoded).independent = crate::IndependentReading::Read(Vec::new());
    assert_reading_disagreement(&receipt, "implementation");
}

#[test]
fn public_implementation_types_and_safe_bodies_still_require_public_dependencies() {
    let safe = owner(DefinitionSafety::Safe);
    let checked = receipt(std::slice::from_ref(&safe), &[helper(), safe.clone()])
        .unwrap()
        .into_complete()
        .unwrap();
    missing(
        project(&checked).unwrap_err(),
        &name("implementation"),
        &private("helper"),
    );

    let carrier = definition(
        private("Carrier"),
        Expr::sort(Level::succ(Level::zero()).unwrap()),
        constant(name("Nat")),
        DefinitionSafety::Safe,
    );
    let mut unsafe_owner = owner(DefinitionSafety::Unsafe);
    let ConstantInfo::Defn(value) = &mut unsafe_owner else {
        unreachable!()
    };
    value.base.type_ = constant(private("Carrier"));
    let checked = receipt(
        std::slice::from_ref(&unsafe_owner),
        &[helper(), carrier, unsafe_owner.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&checked).unwrap_err(),
        &name("implementation"),
        &private("Carrier"),
    );
}

#[test]
fn missing_or_changed_private_implementations_never_create_a_public_receipt() {
    let exported = owner(DefinitionSafety::Unsafe);
    let missing = receipt(
        std::slice::from_ref(&exported),
        std::slice::from_ref(&exported),
    )
    .unwrap_err();
    assert!(
        missing
            .to_string()
            .contains(&private("helper").to_display_string()),
        "{missing:?}"
    );
    let mut corrupt = exported.clone();
    let ConstantInfo::Defn(value) = &mut corrupt else {
        unreachable!()
    };
    value.value = natural(9);
    assert!(receipt(&[exported], &[helper(), corrupt]).is_err());

    let exported = owner(DefinitionSafety::Unsafe);
    let mut ill_typed = helper();
    let ConstantInfo::Defn(value) = &mut ill_typed else {
        unreachable!()
    };
    value.value = constant(name("Bool.true"));
    assert!(
        receipt(
            std::slice::from_ref(&exported),
            &[ill_typed, exported.clone()]
        )
        .is_err()
    );
}

#[test]
fn checked_exported_proofs_still_require_the_primary_independent_reading() {
    let theorem = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("witness"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("True.intro")),
        all: vec![name("witness")],
    });
    let mut receipt = receipt(
        std::slice::from_ref(&theorem),
        std::slice::from_ref(&theorem),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let public = receipt
        .contexts
        .modules
        .get_mut(&name("Implementations"))
        .unwrap()
        .public
        .as_mut()
        .unwrap();
    Arc::make_mut(&mut public.decoded).independent = crate::IndependentReading::Read(Vec::new());
    assert_reading_disagreement(&receipt, "witness");
}

#[test]
fn checked_exported_proofs_cannot_publish_a_private_statement() {
    let proposition = definition(
        private("Proposition"),
        Expr::sort(Level::zero()),
        constant(name("True")),
        DefinitionSafety::Safe,
    );
    let theorem = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("witness"),
            level_params: Vec::new(),
            type_: constant(private("Proposition")),
        },
        value: constant(name("True.intro")),
        all: vec![name("witness")],
    });
    let receipt = receipt(
        std::slice::from_ref(&theorem),
        &[proposition, theorem.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&receipt).unwrap_err(),
        &name("witness"),
        &private("Proposition"),
    );
}

#[test]
fn checked_exported_proofs_keep_private_proof_and_axiom_dependencies_visible() {
    let base = ConstantVal {
        name: private("assumption"),
        level_params: Vec::new(),
        type_: constant(name("True")),
    };
    for dependency in [
        ConstantInfo::Axiom(AxiomVal {
            base: base.clone(),
            is_unsafe: false,
        }),
        ConstantInfo::Thm(TheoremVal {
            base,
            value: constant(name("True.intro")),
            all: vec![private("assumption")],
        }),
    ] {
        let theorem = ConstantInfo::Thm(TheoremVal {
            base: ConstantVal {
                name: name("witness"),
                level_params: Vec::new(),
                type_: constant(name("True")),
            },
            value: constant(private("assumption")),
            all: vec![name("witness")],
        });
        let receipt = receipt(
            std::slice::from_ref(&theorem),
            &[dependency, theorem.clone()],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        missing(
            project(&receipt).unwrap_err(),
            &name("witness"),
            &private("assumption"),
        );
    }
}

#[test]
fn private_exported_equation_theorems_project_checked_private_definitions_but_not_axioms() {
    let helper = definition(
        private("loop"),
        constant(name("True")),
        constant(name("True.intro")),
        DefinitionSafety::Safe,
    );
    let eq_def = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: private("loop.eq_def"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(private("loop")),
        all: vec![private("loop.eq_def")],
    });
    let valid = receipt(std::slice::from_ref(&eq_def), &[helper, eq_def.clone()])
        .unwrap()
        .into_complete()
        .unwrap();
    let projected = project(&valid).unwrap().into_complete().unwrap();
    assert!(
        projected
            .checked
            .engine
            .environment()
            .contains(&private("loop.eq_def"))
    );
    assert!(
        !projected
            .checked
            .engine
            .environment()
            .contains(&private("loop"))
    );

    let private_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private("assumption"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        is_unsafe: false,
    });
    let bad_eq_def = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: private("bad.eq_def"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(private("assumption")),
        all: vec![private("bad.eq_def")],
    });
    let invalid = receipt(
        std::slice::from_ref(&bad_eq_def),
        &[private_axiom, bad_eq_def.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&invalid).unwrap_err(),
        &private("bad.eq_def"),
        &private("assumption"),
    );
}

/// v4.32.0's `Init.Omega.Constraint` exports the safe definition
/// `_private.Init.Omega.Constraint.0.Lean.Omega.Constraint.isImpossible.match_1.splitter` with its
/// body, which cites `….splitter._sparseCasesOn_2`, present only in the private part.
#[test]
fn private_exported_definitions_project_checked_private_auxiliaries_but_not_axioms() {
    let auxiliary = definition(
        private("splitter._sparseCasesOn_2"),
        constant(name("Nat")),
        natural(7),
        DefinitionSafety::Safe,
    );
    let splitter = definition(
        private("splitter"),
        constant(name("Nat")),
        constant(private("splitter._sparseCasesOn_2")),
        DefinitionSafety::Safe,
    );
    let valid = receipt(
        std::slice::from_ref(&splitter),
        &[auxiliary, splitter.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let projected = project(&valid).unwrap().into_complete().unwrap();
    let environment = projected.checked.engine.environment();
    assert_eq!(environment.find(splitter.name()), Some(&splitter));
    assert!(!environment.contains(&private("splitter._sparseCasesOn_2")));
    assert!(environment.contains(&name("answer")));

    let private_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private("assumption"),
            level_params: Vec::new(),
            type_: constant(name("Nat")),
        },
        is_unsafe: false,
    });
    let bad = definition(
        private("bad"),
        constant(name("Nat")),
        constant(private("assumption")),
        DefinitionSafety::Safe,
    );
    let invalid = receipt(std::slice::from_ref(&bad), &[private_axiom, bad.clone()])
        .unwrap()
        .into_complete()
        .unwrap();
    missing(
        project(&invalid).unwrap_err(),
        &private("bad"),
        &private("assumption"),
    );
}

fn private_of(module: &str, label: &str) -> Name {
    Name::str(Name::num(name(&format!("_private.{module}")), 0), label)
}

/// `Upper` publicly imports `Lower`; each is a real three-part module-system artifact.
fn upper_over_lower(
    lower: &[ConstantInfo],
    upper_exported: &[ConstantInfo],
    upper_complete: &[ConstantInfo],
) -> SourceOleanImport {
    let lower_import = [crate::OleanModuleImport {
        module: name("Lower"),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];
    // A module's name, its imports, and its exported, server and private constants.
    type ModuleSpec<'a> = (
        Name,
        &'a [crate::OleanModuleImport],
        [&'a [ConstantInfo]; 3],
    );
    let specs: [ModuleSpec<'_>; 2] = [
        (name("Lower"), &[], [&[], &[], lower]),
        (
            name("Upper"),
            &lower_import,
            [upper_exported, upper_exported, upper_complete],
        ),
    ];
    let bytes: Vec<Vec<Vec<u8>>> = specs
        .iter()
        .enumerate()
        .map(|(module, (_, imports, parts))| {
            parts
                .iter()
                .enumerate()
                .map(|(part, constants)| {
                    encode_module(
                        ModuleWriteInput {
                            is_module: true,
                            imports,
                            constants,
                            extra_const_names: &[],
                        },
                        OleanWriteHeader {
                            version: format::OLEAN_ACCEPTED_VERSIONS[0],
                            flags: 1,
                            lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
                            githash: format::PIN_COMMIT,
                            base_addr: (1_u64 << 40)
                                + ((module as u64) << 34)
                                + ((part as u64) << 30),
                        },
                        WriteBudget::default(),
                    )
                    .unwrap()
                    .bytes
                })
                .collect()
        })
        .collect();
    let inputs: Vec<_> = specs
        .iter()
        .zip(&bytes)
        .map(|((module, _, _), parts)| OleanModuleInput {
            name: module,
            artifact: &parts[0],
            server_artifact: Some(&parts[1]),
            private_artifact: Some(&parts[2]),
        })
        .collect();
    Engine::with_source_seed(limits().source.admission)
        .unwrap()
        .into_complete()
        .unwrap()
        .import_olean_modules_for_source(
            &inputs,
            &[name("Upper")],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                8 << 20,
                limits().source.admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap()
}

fn project_upper(
    receipt: &SourceOleanImport,
) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
    let main = name("Main");
    receipt.check_source_modules(
        &[SourceModuleInput {
            name: &main,
            source: b"module\nprelude\npublic import Upper\npublic def answer : Nat := 42\n",
        }],
        &main,
        &KVMap::new(),
        limits(),
        None,
    )
}

/// The pin's `Init.Data.Array.Basic` exports `_private.Init.Data.Array.Basic.0.List.toArrayAux.eq_def`,
/// whose proof cites `_private.Init.Data.List.ToArrayImpl.0.List.toArrayAux.match_1`: a definition
/// that exists only in the private part of the module it comes from. Measured on the pinned
/// v4.32.0 (`ConstantInfo.getUsedConstantsAsSet`, `Environment.getModuleIdxFor?`, 2026-12-10).
#[test]
fn private_exported_equation_theorems_project_checked_private_definitions_of_imported_modules() {
    let helper = definition(
        private_of("Lower", "loop"),
        constant(name("True")),
        constant(name("True.intro")),
        DefinitionSafety::Safe,
    );
    let eq_def = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: private_of("Upper", "loop.eq_def"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(private_of("Lower", "loop")),
        all: vec![private_of("Upper", "loop.eq_def")],
    });
    let receipt = upper_over_lower(
        &[helper],
        std::slice::from_ref(&eq_def),
        std::slice::from_ref(&eq_def),
    );
    let projected = project_upper(&receipt).unwrap().into_complete().unwrap();
    let environment = projected.checked.engine.environment();
    assert!(environment.contains(&private_of("Upper", "loop.eq_def")));
    assert!(!environment.contains(&private_of("Lower", "loop")));
    assert!(environment.contains(&name("answer")));

    // The imported module's private axioms stay out of reach, as this module's own do.
    let private_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private_of("Lower", "assumption"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        is_unsafe: false,
    });
    let bad_eq_def = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: private_of("Upper", "bad.eq_def"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(private_of("Lower", "assumption")),
        all: vec![private_of("Upper", "bad.eq_def")],
    });
    let receipt = upper_over_lower(
        &[private_axiom],
        std::slice::from_ref(&bad_eq_def),
        std::slice::from_ref(&bad_eq_def),
    );
    let error = project_upper(&receipt).unwrap_err();
    let SourceModuleCheckError::ImportDeclarations { module, error } = error else {
        panic!("expected exported dependency refusal: {error:?}")
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == private_of("Upper", "bad.eq_def")
                && names == &[private_of("Lower", "assumption")]),
        "{error:?}"
    );
}

/// The pin's `Init.Data.List.SplitOn.Lemmas` realizes and exports
/// `_private.Init.Data.List.SplitOn.Basic.0.List.splitOnPPrepend.match_1.congr_eq_2`,
/// carrying the imported module's `_private` prefix and citing `Lower`'s private
/// matcher in both its type and proof. Project it against `Lower`'s checked
/// private definition without exposing the matcher or admitting private axioms
/// or public types citing private helpers.
#[test]
fn exported_foreign_private_congruence_theorems_project_checked_imported_matchers() {
    let matcher = definition(
        private_of("Lower", "match_1"),
        constant(name("Nat")),
        natural(0),
        DefinitionSafety::Safe,
    );
    let eq_type = Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                constant(name("Nat")),
            ),
            constant(private_of("Lower", "match_1")),
        ),
        constant(private_of("Lower", "match_1")),
    );
    let eq_proof = Expr::app(
        Expr::app(
            Expr::const_(name("Eq.refl"), vec![Level::succ(Level::zero()).unwrap()]),
            constant(name("Nat")),
        ),
        constant(private_of("Lower", "match_1")),
    );
    let congr_name = private_of("Lower", "match_1.congr_eq_2");
    let congr = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: congr_name.clone(),
            level_params: Vec::new(),
            type_: eq_type.clone(),
        },
        value: eq_proof.clone(),
        all: vec![congr_name.clone()],
    });
    let receipt = upper_over_lower(
        std::slice::from_ref(&matcher),
        std::slice::from_ref(&congr),
        std::slice::from_ref(&congr),
    );
    let projected = project_upper(&receipt).unwrap().into_complete().unwrap();
    let environment = projected.checked.engine.environment();
    assert!(environment.contains(&congr_name));
    assert!(!environment.contains(&private_of("Lower", "match_1")));
    assert!(environment.contains(&name("answer")));

    // A public theorem whose type cites an imported private definition must
    // still be refused: only `_private.<imported>.0.*` declarations get the
    // foreign-private type walk.
    let public_leak = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("leaked_congr"),
            level_params: Vec::new(),
            type_: eq_type,
        },
        value: eq_proof,
        all: vec![name("leaked_congr")],
    });
    let receipt = upper_over_lower(
        &[matcher],
        std::slice::from_ref(&public_leak),
        std::slice::from_ref(&public_leak),
    );
    let error = project_upper(&receipt).unwrap_err();
    let SourceModuleCheckError::ImportDeclarations { module, error } = error else {
        panic!("expected exported dependency refusal: {error:?}")
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == name("leaked_congr")
                && names == &[private_of("Lower", "match_1")]),
        "{error:?}"
    );

    // An imported private axiom cited in a foreign-private theorem's type must
    // still be refused.
    let private_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private_of("Lower", "secret_val"),
            level_params: Vec::new(),
            type_: constant(name("Nat")),
        },
        is_unsafe: false,
    });
    let bad_type = Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                constant(name("Nat")),
            ),
            constant(private_of("Lower", "secret_val")),
        ),
        constant(private_of("Lower", "secret_val")),
    );
    let bad_proof = Expr::app(
        Expr::app(
            Expr::const_(name("Eq.refl"), vec![Level::succ(Level::zero()).unwrap()]),
            constant(name("Nat")),
        ),
        constant(private_of("Lower", "secret_val")),
    );
    let bad_congr_name = private_of("Lower", "secret_val.congr_eq_1");
    let bad_congr = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: bad_congr_name.clone(),
            level_params: Vec::new(),
            type_: bad_type,
        },
        value: bad_proof,
        all: vec![bad_congr_name.clone()],
    });
    let receipt = upper_over_lower(
        &[private_axiom],
        std::slice::from_ref(&bad_congr),
        std::slice::from_ref(&bad_congr),
    );
    let error = project_upper(&receipt).unwrap_err();
    let SourceModuleCheckError::ImportDeclarations { module, error } = error else {
        panic!("expected exported dependency refusal: {error:?}")
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == bad_congr_name
                && names == &[private_of("Lower", "secret_val")]),
        "{error:?}"
    );
}

#[test]
fn exported_fun_induction_theorems_project_checked_unary_helpers_but_not_axioms() {
    let unary_def = definition(
        name("Work.go._unary"),
        constant(name("Nat")),
        natural(0),
        DefinitionSafety::Safe,
    );
    let unary_helper = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Work.go._unary.induct_unfolding"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("True.intro")),
        all: vec![name("Work.go._unary.induct_unfolding")],
    });
    let exported = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Work.go.induct_unfolding"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Work.go._unary.induct_unfolding")),
        all: vec![name("Work.go.induct_unfolding")],
    });
    let valid = receipt(
        &[unary_def.clone(), exported.clone()],
        &[unary_def.clone(), unary_helper, exported.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let projected = project(&valid).unwrap().into_complete().unwrap();
    assert!(
        projected
            .checked
            .engine
            .environment()
            .contains(&name("Work.go.induct_unfolding"))
    );
    assert!(
        !projected
            .checked
            .engine
            .environment()
            .contains(&name("Work.go._unary.induct_unfolding"))
    );

    // A `_unary.induct_unfolding` helper backed by a private axiom stays refused.
    let secret_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private("secret"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        is_unsafe: false,
    });
    let bad_unary_helper = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Work.go._unary.induct_unfolding"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(private("secret")),
        all: vec![name("Work.go._unary.induct_unfolding")],
    });
    let invalid = receipt(
        &[unary_def.clone(), exported.clone()],
        &[unary_def, secret_axiom, bad_unary_helper, exported],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&invalid).unwrap_err(),
        &name("Work.go.induct_unfolding"),
        &private("secret"),
    );
}
