//! Primary artifacts may retain proofs and unsafe bodies checked with private data.
//! Real three-part codec inputs exercise admission and the source projection.
use super::*;
use crate::source_check::modules::imported::{
    SourceOleanImport, SourceOleanImportError, SourceOleanImportLimits,
};
use fln_core::expr::{BinderInfo, Expr, Literal, NatLit};
use fln_core::level::Level;
use fln_env::constants::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal, RecursorRule,
    RecursorVal, ReducibilityHints, TheoremVal,
};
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
fn editor_session_reuses_only_the_successful_entrys_external_declarations() {
    let exported = owner(DefinitionSafety::Unsafe);
    let mut imports = receipt(
        std::slice::from_ref(&exported),
        &[helper(), exported.clone()],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let main = name("Main");
    let program = [SourceModuleInput {
        name: &main,
        source: b"module\nprelude\npublic import Implementations\npublic def answer : Nat := 42\n",
    }];
    let options = KVMap::new();
    let limits = execution::SourceProgramLimits::new(crate::EngineExecutionLimits::new(
        limits().source.admission.kernel,
    ));
    let run = |imports: &SourceOleanImport| {
        imports
            .execute_source_modules(&program, &main, &options, limits, None)
            .unwrap()
            .into_complete()
            .unwrap();
    };
    run(&imports);
    assert!(imports.contexts.session_seed.is_none());
    imports.retain_projection_for_session();
    let invalid = [SourceModuleInput {
        name: &main,
        source:
            b"module\nprelude\npublic import Implementations\npublic def answer : Nat := false\n",
    }];
    assert!(
        imports
            .execute_source_modules(&invalid, &main, &options, limits, None)
            .is_err()
    );
    let cell = imports.contexts.session_seed.as_ref().unwrap();
    assert!(cell.get().is_none());
    run(&imports);
    let seed = cell.get().unwrap();
    let environment = seed.engine.environment();
    assert!(environment.contains(exported.name()));
    assert!(!environment.contains(&private("helper")));
    assert!(!environment.contains(&name("answer")));
    let retained = Arc::downgrade(seed);
    let mut session = SourceModuleSession::from_lean_imports(
        imports,
        options,
        limits.modules,
        SourceModuleCacheLimits::default(),
    );
    let checked = session
        .check(&program, &main)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(checked.elaborated_modules, 1);
    assert_eq!(checked.reused_modules, 0);
    let environment = checked.checked.checked.engine.environment();
    assert!(environment.contains(&name("answer")));
    assert!(!environment.contains(&private("helper")));
    // A miss replaces the Arc. Keeping it alive through a cold session
    // check proves that the normal replay path actually reused this seed.
    assert!(retained.upgrade().is_some());
    session.clear();
    assert!(retained.upgrade().is_none());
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

/// v4.36.0's `Std.Sync.Channel` exports `Flavors.ctorElim` with a body that has its type only
/// where `Flavors.casesOn` unfolds, and exports `Flavors.casesOn` as a header.
/// `Std.Data.DHashMap.Internal.Model` exports theorem headers whose statements need such a body.
#[test]
fn an_exported_body_may_need_a_definition_exported_without_its_body() {
    let header = ConstantVal {
        name: name("Carrier"),
        level_params: Vec::new(),
        type_: Expr::sort(Level::succ(Level::zero()).unwrap()),
    };
    let carrier = definition(
        header.name.clone(),
        header.type_.clone(),
        constant(name("Nat")),
        DefinitionSafety::Safe,
    );
    let withheld = ConstantInfo::Axiom(AxiomVal {
        base: header,
        is_unsafe: false,
    });
    let of_carrier = |value| {
        definition(
            name("implementation"),
            constant(name("Carrier")),
            value,
            DefinitionSafety::Safe,
        )
    };
    let exposed = of_carrier(natural(7));
    let predicate = definition(
        name("OfNumber"),
        Expr::forall_e(
            Name::anonymous(),
            constant(name("Nat")),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        ),
        Expr::lam(
            Name::anonymous(),
            constant(name("Nat")),
            constant(name("True")),
            BinderInfo::Default,
        ),
        DefinitionSafety::Safe,
    );
    // `OfNumber implementation` takes a `Carrier` for a `Nat`.
    let (statements, theorems): (Vec<_>, Vec<_>) = ["first", "second", "third"]
        .into_iter()
        .map(|label| {
            let base = ConstantVal {
                name: name(label),
                level_params: Vec::new(),
                type_: Expr::app(constant(name("OfNumber")), constant(name("implementation"))),
            };
            let theorem = ConstantInfo::Thm(TheoremVal {
                value: constant(name("True.intro")),
                all: vec![base.name.clone()],
                base: base.clone(),
            });
            let header = ConstantInfo::Axiom(AxiomVal {
                base,
                is_unsafe: false,
            });
            (header, theorem)
        })
        .unzip();
    let exported = [
        &[withheld.clone(), exposed.clone(), predicate.clone()][..],
        &statements,
    ]
    .concat();
    let complete = [
        &[carrier.clone(), exposed.clone(), predicate][..],
        &theorems,
    ]
    .concat();
    let checked = receipt(&exported, &complete)
        .unwrap()
        .into_complete()
        .unwrap();
    let projected = project(&checked).unwrap().into_complete().unwrap();
    let environment = projected.checked.engine.environment();
    assert_eq!(environment.find(&name("Carrier")), Some(&withheld));
    assert_eq!(environment.find(exposed.name()), Some(&exposed));
    for statement in &statements {
        assert_eq!(environment.find(statement.name()), Some(statement));
    }

    // The exported file alone does not carry its check.
    let primary = checked.contexts.modules[&name("Implementations")]
        .public
        .as_ref()
        .unwrap()
        .decoded
        .as_ref()
        .clone();
    let alone = checked.contexts.origin.check_decoded_olean(
        primary,
        &KVMap::new(),
        OleanCheckLimits::new(8 << 20, limits().source.admission.kernel),
    );
    assert!(
        matches!(&alone, Err(error) if error.to_string().contains("TypeMismatch")),
        "{:?}",
        alone.err()
    );

    // A body the complete module refuses, or one the two parts disagree about, gives no receipt.
    let wrong = of_carrier(constant(name("Bool.true")));
    assert!(
        receipt(
            &[withheld.clone(), wrong.clone()],
            &[carrier.clone(), wrong]
        )
        .is_err()
    );
    assert!(receipt(&[withheld, of_carrier(natural(8))], &[carrier, exposed]).is_err());
}

/// `Lean.Elab.Syntax` exports `toParserDescr.processAlias._unsafe_rec` with the syntax object of a
/// quotation in its metadata. The exported part read by itself has it at an offset, the complete
/// module at an address.
#[test]
fn an_exported_body_may_name_its_syntax_objects_from_the_start_of_its_file() {
    use fln_core::options::{DataValue, SyntaxHandle};
    let module = name("Implementations");
    let owner_at = |handle: Option<u64>, value: u64| {
        let ConstantInfo::Defn(mut owner) = owner(DefinitionSafety::Unsafe) else {
            unreachable!()
        };
        let call = Expr::let_e(
            Name::anonymous(),
            constant(name("Nat")),
            natural(value),
            owner.value.clone(),
            false,
        );
        owner.value = match handle {
            Some(handle) => Expr::mdata(
                KVMap::from_entries(vec![(
                    name("_patWithRef"),
                    DataValue::OfSyntax(SyntaxHandle(handle)),
                )]),
                call,
            ),
            None => call,
        };
        owner
    };
    let written = ConstantInfo::Defn(owner_at(None, 1));
    let mut receipt = receipt(std::slice::from_ref(&written), &[helper(), written.clone()])
        .unwrap()
        .into_complete()
        .unwrap();

    // The writer refuses syntax objects, so both parts get theirs here.
    let admission = limits().source.admission;
    let admitted = |base: &Engine, owner: DefinitionVal| {
        let checked =
            base.admit_declarations(&[Declaration::Defn(owner)], &KVMap::new(), admission);
        checked.unwrap().into_complete().unwrap().engine
    };
    let with_helper = {
        let ConstantInfo::Defn(helper) = helper() else {
            unreachable!()
        };
        admitted(&receipt.contexts.origin, helper)
    };
    let decode = admission.checker.decode;
    let owner_name = fln_admission::decode_checker_name(written.name(), decode).unwrap();
    let reading = |owner: DefinitionVal| {
        let read = admitted(&with_helper, owner).checker_environment.unwrap();
        let read = read.find(&owner_name).unwrap().clone();
        fln_checker::environment::ConstantEntry::new(owner_name.clone(), read).reading_digest()
    };
    let public = receipt.contexts.modules[&module].public.as_ref().unwrap();
    let (base, length) = (public.decoded.header.base_addr, public.artifact_len);
    let offset = 0x40;
    assert!(offset + 8 < length);
    let complete = admitted(&with_helper, owner_at(Some(base + offset), 1));
    let entries: Vec<_> = [private("helper"), written.name().clone()]
        .iter()
        .map(|name| complete.environment().entry(name).unwrap())
        .collect();
    receipt.contexts.declarations = complete;
    receipt.contexts.modules.get_mut(&module).unwrap().entries = entries;

    let mut run = |exported: DefinitionVal, checker_reads: DefinitionVal| {
        let part = receipt.contexts.modules.get_mut(&module).unwrap();
        let decoded = Arc::make_mut(&mut part.public.as_mut().unwrap().decoded);
        decoded.constants = vec![ConstantInfo::Defn(exported)];
        decoded.independent =
            crate::IndependentReading::Read(vec![(owner_name.clone(), reading(checker_reads))]);
        project(&receipt)
    };
    // The same body at the offset of the same object, or read at its address.
    for handle in [offset, base + offset] {
        let exported = owner_at(Some(handle), 1);
        let checked = run(exported.clone(), exported)
            .unwrap()
            .into_complete()
            .unwrap();
        let environment = checked.checked.engine.environment();
        assert_eq!(
            environment.find(written.name()),
            Some(&ConstantInfo::Defn(owner_at(Some(base + offset), 1)))
        );
        assert!(!environment.contains(&private("helper")));
        assert!(environment.contains(&name("answer")));
    }
    // Another object, no object, another body, or a body that the checker reads differently.
    let at_offset = || owner_at(Some(offset), 1);
    for (exported, checker_reads) in [
        (owner_at(Some(offset + 8), 1), owner_at(Some(offset + 8), 1)),
        (owner_at(None, 1), owner_at(None, 1)),
        (owner_at(Some(offset), 2), owner_at(Some(offset), 2)),
        (at_offset(), owner_at(Some(offset), 2)),
        (at_offset(), owner_at(Some(base + offset), 1)),
    ] {
        let refused = run(exported, checker_reads).unwrap_err().to_string();
        assert!(
            refused.contains("exported implementation has no exact checked entry"),
            "{refused}"
        );
    }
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

#[test]
fn exported_private_ctor_inductive_and_unexposed_header_project_without_leaking_private_opaque() {
    let secret_name = private("Secret");
    let secret_opaque = ConstantInfo::Opaque(OpaqueVal {
        base: ConstantVal {
            name: secret_name.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::succ(Level::zero()).unwrap()),
        },
        value: constant(name("Nat")),
        is_unsafe: false,
        all: vec![secret_name.clone()],
    });
    let box_name = name("Box");
    let mk_name = Name::str(private("Box"), "mk");
    let rec_name = name("Box.rec");
    let recon_name = name("Box.recOn");
    let u = name("u");
    let u_level = Level::param(u.clone());

    let box_ind = ConstantInfo::Induct(InductiveVal {
        base: ConstantVal {
            name: box_name.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::succ(Level::zero()).unwrap()),
        },
        num_params: 0,
        num_indices: 0,
        all: vec![box_name.clone()],
        ctors: vec![mk_name.clone()],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    });
    let box_mk = ConstantInfo::Ctor(ConstructorVal {
        base: ConstantVal {
            name: mk_name.clone(),
            level_params: Vec::new(),
            type_: Expr::forall_e(
                name("val"),
                constant(secret_name.clone()),
                constant(box_name.clone()),
                BinderInfo::Default,
            ),
        },
        induct: box_name.clone(),
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    });
    let motive_ty = Expr::forall_e(
        name("t"),
        constant(box_name.clone()),
        Expr::sort(u_level.clone()),
        BinderInfo::Default,
    );
    let minor_ty = Expr::forall_e(
        name("val"),
        constant(secret_name.clone()),
        Expr::app(
            Expr::bvar(1).unwrap(),
            Expr::app(constant(mk_name.clone()), Expr::bvar(0).unwrap()),
        ),
        BinderInfo::Default,
    );
    let rec_ty = Expr::forall_e(
        name("motive"),
        motive_ty.clone(),
        Expr::forall_e(
            mk_name.clone(),
            minor_ty.clone(),
            Expr::forall_e(
                name("t"),
                constant(box_name.clone()),
                Expr::app(Expr::bvar(2).unwrap(), Expr::bvar(0).unwrap()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    let rec_rhs = Expr::lam(
        name("motive"),
        motive_ty.clone(),
        Expr::lam(
            mk_name.clone(),
            minor_ty.clone(),
            Expr::lam(
                name("val"),
                constant(secret_name.clone()),
                Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let box_rec = ConstantInfo::Rec(RecursorVal {
        base: ConstantVal {
            name: rec_name.clone(),
            level_params: vec![u.clone()],
            type_: rec_ty,
        },
        all: vec![box_name.clone()],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: mk_name.clone(),
            nfields: 1,
            rhs: rec_rhs,
        }],
        k: false,
        is_unsafe: false,
    });
    // `Box.recOn` takes `t` before `mk`; its type also cites private `Secret`.
    let recon_minor_ty = Expr::forall_e(
        name("val"),
        constant(secret_name.clone()),
        Expr::app(
            Expr::bvar(2).unwrap(),
            Expr::app(constant(mk_name.clone()), Expr::bvar(0).unwrap()),
        ),
        BinderInfo::Default,
    );
    let recon_ty = Expr::forall_e(
        name("motive"),
        motive_ty.clone(),
        Expr::forall_e(
            name("t"),
            constant(box_name.clone()),
            Expr::forall_e(
                name("mk"),
                recon_minor_ty.clone(),
                Expr::app(Expr::bvar(2).unwrap(), Expr::bvar(1).unwrap()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    let recon_val = Expr::lam(
        name("motive"),
        motive_ty,
        Expr::lam(
            name("t"),
            constant(box_name.clone()),
            Expr::lam(
                name("mk"),
                recon_minor_ty,
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::const_(rec_name.clone(), vec![u_level]),
                            Expr::bvar(2).unwrap(),
                        ),
                        Expr::bvar(0).unwrap(),
                    ),
                    Expr::bvar(1).unwrap(),
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    let recon_header = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: recon_name.clone(),
            level_params: vec![u.clone()],
            type_: recon_ty.clone(),
        },
        is_unsafe: false,
    });
    let recon_defn = ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: recon_name.clone(),
            level_params: vec![u],
            type_: recon_ty,
        },
        value: recon_val,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![recon_name.clone()],
    });

    let valid = receipt(
        &[
            box_ind.clone(),
            box_mk.clone(),
            box_rec.clone(),
            recon_header.clone(),
        ],
        &[
            secret_opaque.clone(),
            box_ind.clone(),
            box_mk.clone(),
            box_rec.clone(),
            recon_defn.clone(),
        ],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let projected = project(&valid).unwrap().into_complete().unwrap();
    let env = projected.checked.engine.environment();
    assert!(env.contains(&box_name));
    assert!(env.contains(&mk_name));
    assert!(env.contains(&rec_name));
    assert!(matches!(
        env.find(&recon_name),
        Some(ConstantInfo::Axiom(_))
    ));
    assert!(!env.contains(&secret_name));

    // A private axiom cannot back the private constructor's field type.
    let secret_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: secret_name.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::succ(Level::zero()).unwrap()),
        },
        is_unsafe: false,
    });
    let with_axiom = receipt(
        &[box_ind.clone(), box_mk.clone(), box_rec.clone()],
        &[
            secret_axiom,
            box_ind.clone(),
            box_mk.clone(),
            box_rec.clone(),
        ],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(project(&with_axiom).unwrap_err(), &box_name, &secret_name);

    // A raw exported axiom (not backed by a safe checked `Defn`) stays refused.
    let raw_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: name("rawLeak"),
            level_params: Vec::new(),
            type_: constant(secret_name.clone()),
        },
        is_unsafe: false,
    });
    let with_raw_axiom = receipt(
        &[
            box_ind.clone(),
            box_mk.clone(),
            box_rec.clone(),
            raw_axiom.clone(),
        ],
        &[secret_opaque, box_ind, box_mk, box_rec, raw_axiom],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&with_raw_axiom).unwrap_err(),
        &name("rawLeak"),
        &secret_name,
    );
}

#[test]
fn exported_private_inductive_projects_checked_private_helpers_but_not_axioms() {
    let table_name = private("Table");
    let mk_name = Name::str(table_name.clone(), "mk");
    let rec_name = Name::str(table_name.clone(), "rec");
    let pred_name = private("pred");
    let witness_name = Name::str(table_name.clone(), "_proof_1");

    let pred_def = definition(
        pred_name.clone(),
        Expr::sort(Level::zero()),
        constant(name("True")),
        DefinitionSafety::Safe,
    );
    let eq_witness = Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                Expr::sort(Level::zero()),
            ),
            constant(pred_name.clone()),
        ),
        constant(pred_name.clone()),
    );
    let witness_thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: witness_name.clone(),
            level_params: Vec::new(),
            type_: eq_witness.clone(),
        },
        value: Expr::app(
            Expr::app(
                Expr::const_(name("Eq.refl"), vec![Level::succ(Level::zero()).unwrap()]),
                Expr::sort(Level::zero()),
            ),
            constant(pred_name.clone()),
        ),
        all: vec![witness_name.clone()],
    });
    let field_ty = Expr::app(
        Expr::app(
            Expr::app(Expr::const_(name("Eq"), vec![Level::zero()]), eq_witness),
            constant(witness_name.clone()),
        ),
        constant(witness_name.clone()),
    );

    let table_ind = ConstantInfo::Induct(InductiveVal {
        base: ConstantVal {
            name: table_name.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        num_params: 0,
        num_indices: 0,
        all: vec![table_name.clone()],
        ctors: vec![mk_name.clone()],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    });
    let table_mk = ConstantInfo::Ctor(ConstructorVal {
        base: ConstantVal {
            name: mk_name.clone(),
            level_params: Vec::new(),
            type_: Expr::forall_e(
                name("h"),
                field_ty.clone(),
                constant(table_name.clone()),
                BinderInfo::Default,
            ),
        },
        induct: table_name.clone(),
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    });
    let u = name("u");
    let motive_ty = Expr::forall_e(
        name("t"),
        constant(table_name.clone()),
        Expr::sort(Level::param(u.clone())),
        BinderInfo::Default,
    );
    let minor_ty = Expr::forall_e(
        name("h"),
        field_ty.clone(),
        Expr::app(
            Expr::bvar(1).unwrap(),
            Expr::app(constant(mk_name.clone()), Expr::bvar(0).unwrap()),
        ),
        BinderInfo::Default,
    );
    let table_rec = ConstantInfo::Rec(RecursorVal {
        base: ConstantVal {
            name: rec_name.clone(),
            level_params: vec![u],
            type_: Expr::forall_e(
                name("motive"),
                motive_ty.clone(),
                Expr::forall_e(
                    name("mk"),
                    minor_ty.clone(),
                    Expr::forall_e(
                        name("t"),
                        constant(table_name.clone()),
                        Expr::app(Expr::bvar(2).unwrap(), Expr::bvar(0).unwrap()),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Implicit,
            ),
        },
        all: vec![table_name.clone()],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: mk_name.clone(),
            nfields: 1,
            rhs: Expr::lam(
                name("motive"),
                motive_ty,
                Expr::lam(
                    name("mk"),
                    minor_ty,
                    Expr::lam(
                        name("h"),
                        field_ty,
                        Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
        }],
        k: false,
        is_unsafe: false,
    });

    let valid = receipt(
        &[table_ind.clone(), table_mk.clone(), table_rec.clone()],
        &[
            pred_def.clone(),
            witness_thm,
            table_ind.clone(),
            table_mk.clone(),
            table_rec.clone(),
        ],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    let projected = project(&valid).unwrap().into_complete().unwrap();
    let env = projected.checked.engine.environment();
    assert!(env.contains(&table_name));
    assert!(env.contains(&mk_name));
    assert!(env.contains(&rec_name));
    assert!(!env.contains(&pred_name));
    assert!(!env.contains(&witness_name));

    // A private axiom in the witness proof stays refused.
    let bad_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: private("secretAxiom"),
            level_params: Vec::new(),
            type_: Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                        Expr::sort(Level::zero()),
                    ),
                    constant(pred_name.clone()),
                ),
                constant(pred_name),
            ),
        },
        is_unsafe: false,
    });
    let bad_witness = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: witness_name.clone(),
            level_params: Vec::new(),
            type_: bad_axiom.constant_val().type_.clone(),
        },
        value: constant(private("secretAxiom")),
        all: vec![witness_name],
    });
    let invalid = receipt(
        &[table_ind.clone(), table_mk.clone(), table_rec.clone()],
        &[
            pred_def,
            bad_axiom,
            bad_witness,
            table_ind,
            table_mk,
            table_rec,
        ],
    )
    .unwrap()
    .into_complete()
    .unwrap();
    missing(
        project(&invalid).unwrap_err(),
        &table_name,
        &private("secretAxiom"),
    );
}

/// `Upper` privately imports `Lower` (`is_exported: false`), mirroring
/// `Init.Data.Nat.Lemmas` privately importing `Init.Omega`.
fn upper_over_private_lower(
    lower_exported: &[ConstantInfo],
    upper_exported: &[ConstantInfo],
    upper_complete: &[ConstantInfo],
) -> SourceOleanImport {
    let lower_import = [crate::OleanModuleImport {
        module: name("Lower"),
        import_all: false,
        is_exported: false,
        is_meta: false,
    }];
    type ModuleSpec<'a> = (
        Name,
        &'a [crate::OleanModuleImport],
        [&'a [ConstantInfo]; 3],
    );
    let specs: [ModuleSpec<'_>; 2] = [
        (
            name("Lower"),
            &[],
            [lower_exported, lower_exported, lower_exported],
        ),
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

/// A module-system `.olean` (such as `Init.Data.Nat.Lemmas`) may export a
/// `_private` equation theorem whose proof cites non-axiom declarations from
/// its own private imports (such as `Init.Omega`). Project it against the
/// module's checked transitive import closure without exposing the private
/// import, without allowing public theorems to cite private imports, and
/// without admitting axioms from private imports.
#[test]
fn exported_private_theorems_project_checked_non_axiom_entries_from_private_imports() {
    let lower_helper = definition(
        name("Lower.omegaHelper"),
        constant(name("True")),
        constant(name("True.intro")),
        DefinitionSafety::Safe,
    );
    let eq_name = private_of("Upper", "anyLTTR.eq_1");
    let eq_thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: eq_name.clone(),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Lower.omegaHelper")),
        all: vec![eq_name.clone()],
    });
    let receipt = upper_over_private_lower(
        std::slice::from_ref(&lower_helper),
        std::slice::from_ref(&eq_thm),
        std::slice::from_ref(&eq_thm),
    );
    let projected = project_upper(&receipt).unwrap().into_complete().unwrap();
    let env = projected.checked.engine.environment();
    assert!(env.contains(&eq_name));
    assert!(!env.contains(&name("Lower.omegaHelper")));
    assert!(env.contains(&name("answer")));

    // A public theorem citing a private import's declaration stays refused.
    let public_thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Upper.publicUsesPrivateImport"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Lower.omegaHelper")),
        all: vec![name("Upper.publicUsesPrivateImport")],
    });
    let receipt = upper_over_private_lower(
        &[lower_helper],
        std::slice::from_ref(&public_thm),
        std::slice::from_ref(&public_thm),
    );
    let SourceModuleCheckError::ImportDeclarations { module, error } =
        project_upper(&receipt).unwrap_err()
    else {
        panic!("expected exported dependency refusal for public theorem")
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == name("Upper.publicUsesPrivateImport")
                && names == &[name("Lower.omegaHelper")]),
        "{error:?}"
    );

    // An axiom from a private import stays refused even for a `_private` theorem.
    let lower_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: name("Lower.hiddenAxiom"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        is_unsafe: false,
    });
    let bad_eq_name = private_of("Upper", "bad.eq_1");
    let bad_eq = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: bad_eq_name.clone(),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Lower.hiddenAxiom")),
        all: vec![bad_eq_name.clone()],
    });
    let receipt = upper_over_private_lower(
        &[lower_axiom],
        std::slice::from_ref(&bad_eq),
        std::slice::from_ref(&bad_eq),
    );
    let SourceModuleCheckError::ImportDeclarations { module, error } =
        project_upper(&receipt).unwrap_err()
    else {
        panic!("expected exported dependency refusal for private-import axiom")
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == bad_eq_name && names == &[name("Lower.hiddenAxiom")]),
        "{error:?}"
    );
}

#[test]
fn exported_public_realized_eq_theorem_projects_checked_private_import_eq_def_but_not_axioms_or_types()
 {
    // Lean v4.36.0's `Init.Data.Array.Lemmas` exports public `Array.foldlM.loop.eq_1`
    // whose proof cites `Array.foldlM.loop.eq_def` from its private import
    // `Init.Data.Array.Bootstrap`.
    let eq_def = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Lower.loop.eq_def"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("True.intro")),
        all: vec![name("Lower.loop.eq_def")],
    });
    let eq_1 = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Lower.loop.eq_1"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Lower.loop.eq_def")),
        all: vec![name("Lower.loop.eq_1")],
    });
    let receipt = upper_over_private_lower(
        std::slice::from_ref(&eq_def),
        std::slice::from_ref(&eq_1),
        std::slice::from_ref(&eq_1),
    );
    let projected = project_upper(&receipt).unwrap().into_complete().unwrap();
    let env = projected.checked.engine.environment();
    assert!(env.contains(&name("Lower.loop.eq_1")));
    assert!(!env.contains(&name("Lower.loop.eq_def")));
    assert!(env.contains(&name("answer")));

    // A public equation theorem whose proof cites a private-import axiom stays refused.
    let lower_axiom = ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name: name("Lower.hiddenEqAxiom"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        is_unsafe: false,
    });
    let bad_eq = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Lower.bad.eq_1"),
            level_params: Vec::new(),
            type_: constant(name("True")),
        },
        value: constant(name("Lower.hiddenEqAxiom")),
        all: vec![name("Lower.bad.eq_1")],
    });
    let receipt = upper_over_private_lower(
        &[lower_axiom],
        std::slice::from_ref(&bad_eq),
        std::slice::from_ref(&bad_eq),
    );
    let SourceModuleCheckError::ImportDeclarations { module, error } =
        project_upper(&receipt).unwrap_err()
    else {
        panic!(
            "expected exported dependency refusal for public eq theorem citing private-import axiom"
        )
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == name("Lower.bad.eq_1") && names == &[name("Lower.hiddenEqAxiom")]),
        "{error:?}"
    );

    // A public equation theorem whose statement/type leaks a private-import helper stays refused.
    let lower_def = definition(
        name("Lower.hiddenVal"),
        constant(name("Nat")),
        natural(0),
        DefinitionSafety::Safe,
    );
    let leaked_type = Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(name("Eq"), vec![Level::succ(Level::zero()).unwrap()]),
                constant(name("Nat")),
            ),
            constant(name("Lower.hiddenVal")),
        ),
        constant(name("Lower.hiddenVal")),
    );
    let leaked_proof = Expr::app(
        Expr::app(
            Expr::const_(name("Eq.refl"), vec![Level::succ(Level::zero()).unwrap()]),
            constant(name("Nat")),
        ),
        constant(name("Lower.hiddenVal")),
    );
    let leaked_eq = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: name("Lower.leaked.eq_1"),
            level_params: Vec::new(),
            type_: leaked_type,
        },
        value: leaked_proof,
        all: vec![name("Lower.leaked.eq_1")],
    });
    let receipt = upper_over_private_lower(
        &[lower_def],
        std::slice::from_ref(&leaked_eq),
        std::slice::from_ref(&leaked_eq),
    );
    let SourceModuleCheckError::ImportDeclarations { module, error } =
        project_upper(&receipt).unwrap_err()
    else {
        panic!(
            "expected exported dependency refusal for public eq theorem leaking private-import type"
        )
    };
    assert_eq!(module, name("Upper"));
    assert!(
        matches!(error.as_ref(), OleanCheckError::MissingConstants { declaration, names }
            if *declaration == name("Lower.leaked.eq_1") && names == &[name("Lower.hiddenVal")]),
        "{error:?}"
    );
}
