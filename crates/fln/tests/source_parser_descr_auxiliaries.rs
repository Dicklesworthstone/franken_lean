//! Real Prelude parser descriptions and the source declarations generated from
//! them must preserve checked bodies, source naming, and bounded admission.
#![forbid(unsafe_code)]

use fln::source_check::modules::execution::SourceProgramLimits;
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleSession,
};
use fln::{
    Budget, DefinitionSafety, Engine, EngineAdmissionLimits, EngineExecutionError,
    EngineExecutionLimits, Expr, KVMap, Name, OleanCheckLimits, OleanModuleInput, Outcome,
    ReducibilityHints, SourceCheckLimits, SourceModuleInput,
};
use fln_elab::inductive::auxiliaries::{AuxiliaryError, no_confusion_declarations};
use fln_elab::records::RecordBudget;
use fln_env::constants::{ConstantInfo, ConstructorVal};
use std::sync::OnceLock;

const STACK: usize = 128 * 1024 * 1024;

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK))
}

fn on_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("both checking seats complete")
    .engine
}

fn parser_descr_source() -> &'static str {
    let prelude = include_str!("../../../vendor/lean4-src/src/Init/Prelude.lean");
    let start = prelude
        .find("inductive ParserDescr where")
        .expect("pinned Prelude declares ParserDescr");
    let declaration = &prelude[start..];
    let end = declaration
        .find("\ninstance : Inhabited ParserDescr")
        .expect("the next declaration delimits the unchanged ParserDescr source");
    &declaration[..end]
}

fn prelude_import() -> SourceOleanImport {
    // Retain the council-checked receipt for module-aware public/private import
    // projection. Its engine alone is insufficient provenance for that door.
    let module = name("Init.Prelude");
    let inputs = [OleanModuleInput {
        name: &module,
        artifact: include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean"),
        server_artifact: Some(include_bytes!(
            "../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        )),
        private_artifact: Some(include_bytes!(
            "../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        )),
    }];
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            std::slice::from_ref(&module),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(16 << 20, limits().kernel)),
        )
        .unwrap()
        .into_complete()
        .unwrap()
}

fn imported_prelude() -> Engine {
    static PRELUDE: OnceLock<Engine> = OnceLock::new();
    PRELUDE
        .get_or_init(|| {
            // The small source seed omits the pin's noConfusion prerequisites;
            // preserve the same checked Prelude used by these original tests.
            let base = prelude_import().engine;
            for dependency in ["Eq.ndrec", "HEq.refl", "PULift", "dite", "Nat.decEq"] {
                assert!(base.environment().contains(&name(dependency)));
            }
            base
        })
        .clone()
}

fn parser_descr() -> Engine {
    static PARSER_DESCR: OnceLock<Engine> = OnceLock::new();
    PARSER_DESCR
        .get_or_init(|| {
            let base = imported_prelude();
            let before = base.logical_root(&KVMap::new());
            let result = checked(
                &base,
                &format!(
                    "namespace DefaultBudgetProbe\nopen Lean\n{}\nend DefaultBudgetProbe\n",
                    parser_descr_source()
                ),
            );
            assert_eq!(base.logical_root(&KVMap::new()), before);
            assert!(
                !base
                    .environment()
                    .contains(&name("DefaultBudgetProbe.ParserDescr"))
            );
            result
        })
        .clone()
}

#[test]
fn the_real_parser_description_family_fits_the_default_auxiliary_budget() {
    on_stack(|| {
        let engine = parser_descr();
        let env = engine.environment();
        let Some(ConstantInfo::Induct(family)) = env.find(&name("DefaultBudgetProbe.ParserDescr"))
        else {
            panic!("the actual Prelude family must be admitted");
        };
        assert_eq!(family.ctors.len(), 13);
        assert!(family.is_rec);
        let constructors: Vec<ConstructorVal> = family
            .ctors
            .iter()
            .enumerate()
            .map(|(index, constructor)| {
                let Some(ConstantInfo::Ctor(info)) = env.find(constructor) else {
                    panic!("missing source constructor {constructor:?}");
                };
                assert_eq!(info.cidx as usize, index);
                assert_eq!(info.induct, family.base.name);
                info.clone()
            })
            .collect();
        assert_eq!(
            constructors.iter().map(|ctor| ctor.num_fields).sum::<u32>(),
            33
        );
        assert!(matches!(
            env.find(&name("DefaultBudgetProbe.ParserDescr.rec")),
            Some(ConstantInfo::Rec(_))
        ));
        for suffix in [
            "recOn",
            "casesOn",
            "ctorElim",
            "noConfusionType",
            "noConfusion",
        ] {
            assert!(
                matches!(
                    env.find(&name(&format!("DefaultBudgetProbe.ParserDescr.{suffix}"))),
                    Some(ConstantInfo::Defn(_))
                ),
                "default source admission must include {suffix}"
            );
        }
    });
}

#[test]
fn large_family_no_confusion_preserves_injectivity_and_discrimination() {
    on_stack(|| {
        let base = parser_descr();
        let result = checked(
            &base,
            r#"
namespace DefaultBudgetProbe
theorem symbol_injective (left right : String)
    (h : ParserDescr.symbol left = ParserDescr.symbol right) : left = right :=
  ParserDescr.noConfusion h (fun equality => equality)

theorem sepBy_flag_injective (p q psep qsep : ParserDescr) (left right : String)
    (a b : Bool)
    (h : ParserDescr.sepBy p left psep a = ParserDescr.sepBy q right qsep b) : a = b :=
  ParserDescr.noConfusion h (fun hp hs hpsep flagEquality => flagEquality)

theorem separated_parsers_are_disjoint (P : Prop) (p psep : ParserDescr) (separator : String)
    (flag : Bool)
    (h : ParserDescr.sepBy p separator psep flag = ParserDescr.sepBy1 p separator psep flag) : P :=
  ParserDescr.noConfusion h
end DefaultBudgetProbe
"#,
        );
        for theorem in [
            "DefaultBudgetProbe.symbol_injective",
            "DefaultBudgetProbe.sepBy_flag_injective",
            "DefaultBudgetProbe.separated_parsers_are_disjoint",
        ] {
            assert!(matches!(
                result.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }

        let before = base.logical_root(&KVMap::new());
        for invalid in [
            r#"namespace DefaultBudgetProbe
theorem bad (P : Prop) (text : String) : P :=
  ParserDescr.noConfusion (Eq.refl (ParserDescr.symbol text))
end DefaultBudgetProbe"#,
            r#"namespace DefaultBudgetProbe
theorem bad (p q psep qsep : ParserDescr) (left right : String) (a b : Bool)
    (h : ParserDescr.sepBy p left psep a = ParserDescr.sepBy q right qsep b) : a = b :=
  ParserDescr.noConfusion h (fun hp hs hpsep flagEquality => hp)
end DefaultBudgetProbe"#,
        ] {
            assert!(
                base.check_source_files(
                    &[invalid.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
                "{invalid}"
            );
            assert_eq!(base.logical_root(&KVMap::new()), before);
            assert!(!base.environment().contains(&name("DefaultBudgetProbe.bad")));
        }
    });
}

#[test]
fn a_smaller_binder_budget_still_refuses_the_same_real_family() {
    on_stack(|| {
        let engine = parser_descr();
        let before = engine.logical_root(&KVMap::new());
        let env = engine.environment();
        let Some(ConstantInfo::Induct(family)) = env.find(&name("DefaultBudgetProbe.ParserDescr"))
        else {
            panic!("missing source family");
        };
        let constructors: Vec<ConstructorVal> = family
            .ctors
            .iter()
            .map(|constructor| match env.find(constructor) {
                Some(ConstantInfo::Ctor(info)) => info.clone(),
                _ => panic!("missing constructor {constructor:?}"),
            })
            .collect();
        let Some(ConstantInfo::Defn(cases_on)) =
            env.find(&name("DefaultBudgetProbe.ParserDescr.casesOn"))
        else {
            panic!("missing casesOn");
        };
        let smaller = RecordBudget {
            max_binders: 200,
            ..RecordBudget::default()
        };
        assert_eq!(
            no_confusion_declarations(family, &constructors, cases_on, false, smaller, |name| {
                env.find(name)
            }),
            Err(AuxiliaryError::ResourceLimit)
        );
        assert_eq!(engine.logical_root(&KVMap::new()), before);

        // Exhaustion cannot contaminate a later attempt. Independent retained-pin
        // definition parity is covered by derived_no_confusion; this check binds
        // the direct default-budget path to the declarations actually admitted
        // through the complete source command above.
        let generated = no_confusion_declarations(
            family,
            &constructors,
            cases_on,
            false,
            RecordBudget::default(),
            |name| env.find(name),
        )
        .expect("the normal budget still succeeds after the bounded refusal")
        .expect("ParserDescr has noConfusion");
        assert!(!generated.is_enum_construction);
        for definition in [generated.no_confusion_type, generated.no_confusion] {
            assert_eq!(
                env.find(&definition.base.name),
                Some(&ConstantInfo::Defn(definition.clone()))
            );
        }
        assert_eq!(engine.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn source_syntax_admits_checked_descriptions_that_later_definitions_can_use() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        let result = checked(
            &base,
            r#"
namespace SourceParsers
syntax:37 (name := atomParser) "sourceAtom%" : term
syntax:61 (name := binaryParser) term:62 " <source> " term:63 : term
scoped syntax:40 (name := scopedParser) "scopedAtom%" : term
syntax wordSyntax := "sourceWord%"
syntax:50 (name := wrappedParser) "wrapped% " wordSyntax : term
def saved : Lean.ParserDescr := atomParser
def written : Lean.ParserDescr :=
  Lean.ParserDescr.node (Lean.Name.mkStr2 "SourceParsers" "atomParser")
    37 (Lean.ParserDescr.symbol "sourceAtom%")

theorem atom_shape : atomParser =
    Lean.ParserDescr.node
      (Lean.Name.str (Lean.Name.str Lean.Name.anonymous "SourceParsers") "atomParser")
      37 (Lean.ParserDescr.symbol "sourceAtom%") := by rfl

theorem abbreviation_shape : wordSyntax =
    Lean.ParserDescr.nodeWithAntiquot "wordSyntax"
      (Lean.Name.str (Lean.Name.str Lean.Name.anonymous "SourceParsers") "wordSyntax")
      (Lean.ParserDescr.symbol "sourceWord%") := by rfl
end SourceParsers
"#,
        );
        for (constant, type_name) in [
            ("atomParser", "Lean.ParserDescr"),
            ("binaryParser", "Lean.TrailingParserDescr"),
            ("scopedParser", "Lean.ParserDescr"),
            ("wordSyntax", "Lean.ParserDescr"),
            ("wrappedParser", "Lean.ParserDescr"),
            ("saved", "Lean.ParserDescr"),
        ] {
            let constant = name(&format!("SourceParsers.{constant}"));
            let Some(ConstantInfo::Defn(definition)) = result.environment().find(&constant) else {
                panic!("missing checked parser definition {constant:?}");
            };
            assert_eq!(
                definition.base.type_,
                Expr::const_(name(type_name), Vec::new())
            );
            assert_eq!(definition.safety, DefinitionSafety::Safe);
            // The pin emits a meta def even for `syntax x := ...`.
            assert!(matches!(definition.hints, ReducibilityHints::Regular(height) if height > 0));
            assert!(!base.environment().contains(&constant));
        }
        // The rfl proofs also hold for expanded constructors and raw
        // numerals. Compare the actual terms before any reduction.
        let body = |symbol: &str| {
            let Some(ConstantInfo::Defn(def)) = result.environment().find(&name(symbol)) else {
                panic!("missing parser body {symbol}");
            };
            def.value.clone()
        };
        assert_eq!(
            body("SourceParsers.atomParser"),
            body("SourceParsers.written")
        );
        for theorem in ["atom_shape", "abbreviation_shape"] {
            assert!(matches!(
                result
                    .environment()
                    .find(&name(&format!("SourceParsers.{theorem}"))),
                Some(ConstantInfo::Thm(_))
            ));
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert_ne!(result.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn anonymous_syntax_and_notation_publish_fresh_checked_parser_definitions() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        let result = checked(
            &base,
            r#"
namespace GeneratedParsers
def termGeneratedMarker : Nat := 7
def termGeneratedMarker_2 : Nat := 9
syntax:37 "generatedMarker" : term
syntax:38 "generatedMarker" : term
syntax:61 term:62 " <generated> " term:63 : term
scoped syntax:40 "scopedGeneratedMarker" : term
notation "notationGeneratedMarker" => (1 : Nat)
infixl:66 " <generatedAdd> " => Nat.add
macro "macroGeneratedMarker" : term => `(2)
notation (name := explicitNotationParser) "namedGeneratedMarker" => (4 : Nat)
infixl:65 (name := explicitOperatorParser) " <namedGenerated> " => Nat.add
macro (name := explicitMacroParser) "namedMacroGenerated" : term => `(5)
def saved : Lean.ParserDescr := termGeneratedMarker_1
theorem parser_shape : termGeneratedMarker_1 =
    Lean.ParserDescr.node
      (Lean.Name.str (Lean.Name.str Lean.Name.anonymous "GeneratedParsers") "termGeneratedMarker_1")
      37 (Lean.ParserDescr.symbol "generatedMarker") := by rfl
theorem notation_value : notationGeneratedMarker = 1 := by rfl
theorem macro_value : macroGeneratedMarker = 2 := by rfl
theorem operator_value : 3 <generatedAdd> 4 = 7 := by rfl
theorem named_forms : namedGeneratedMarker <namedGenerated> namedMacroGenerated = 9 := by rfl
end GeneratedParsers
"#,
        );
        for (leaf, type_name) in [
            ("termGeneratedMarker_1", "Lean.ParserDescr"),
            ("termGeneratedMarker_3", "Lean.ParserDescr"),
            ("term_<generated>_", "Lean.TrailingParserDescr"),
            ("termScopedGeneratedMarker", "Lean.ParserDescr"),
            ("termNotationGeneratedMarker", "Lean.ParserDescr"),
            ("term_<generatedAdd>_", "Lean.TrailingParserDescr"),
            ("termMacroGeneratedMarker", "Lean.ParserDescr"),
            ("explicitNotationParser", "Lean.ParserDescr"),
            ("explicitOperatorParser", "Lean.TrailingParserDescr"),
            ("explicitMacroParser", "Lean.ParserDescr"),
        ] {
            let constant = Name::str(name("GeneratedParsers"), leaf);
            let Some(ConstantInfo::Defn(definition)) = result.environment().find(&constant) else {
                panic!("missing checked generated parser {constant:?}");
            };
            assert_eq!(
                definition.base.type_,
                Expr::const_(name(type_name), Vec::new())
            );
            assert_eq!(definition.safety, DefinitionSafety::Safe);
            assert!(!base.environment().contains(&constant));
        }
        for theorem in [
            "parser_shape",
            "notation_value",
            "macro_value",
            "operator_value",
            "named_forms",
        ] {
            assert!(matches!(
                result
                    .environment()
                    .find(&name(&format!("GeneratedParsers.{theorem}"))),
                Some(ConstantInfo::Thm(_))
            ));
        }
        // A used generated name has the same ordinary collision semantics as
        // an explicitly named syntax declaration; failure leaks no successor.
        assert!(
            result
                .check_source_files(
                    &[b"def GeneratedParsers.termGeneratedMarker_1 : Nat := 0"],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err()
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn anonymous_parser_names_avoid_private_constants_of_the_current_source_module() {
    on_stack(|| {
        let base = imported_prelude();
        let options = KVMap::new();
        let before = base.logical_root(&options);
        let module = name("GeneratedParserModule");
        let source = br#"prelude
namespace PrivateParsers
private def termPrivateMarker : Nat := 0
syntax:37 "privateMarker" : term
def parserCopy : Lean.ParserDescr := termPrivateMarker_1
end PrivateParsers
"#;
        let inputs = [SourceModuleInput {
            name: &module,
            source,
        }];
        let result = base
            .check_source_modules(
                &inputs,
                &module,
                &options,
                SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
            )
            .expect("a private constant reserves its current-module generated spelling")
            .into_complete()
            .expect("both checking seats complete");
        let environment = result.checked.engine.environment();
        let private = Name::num(name("_private.GeneratedParserModule"), 0)
            .append_core(&name("PrivateParsers.termPrivateMarker"));
        assert!(environment.contains(&private));
        assert!(!environment.contains(&name("PrivateParsers.termPrivateMarker")));
        for constant in ["termPrivateMarker_1", "parserCopy"] {
            let Some(ConstantInfo::Defn(definition)) =
                environment.find(&name(&format!("PrivateParsers.{constant}")))
            else {
                panic!("missing {constant}");
            };
            assert_eq!(
                definition.base.type_,
                Expr::const_(name("Lean.ParserDescr"), Vec::new())
            );
        }
        assert_eq!(base.logical_root(&options), before);
    });
}

#[test]
fn mixed_source_checks_observe_parser_declarations_without_fabricated_executions() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        let result = base
            .execute_source_commands_with_checks(
                br#"
namespace ExecutedParsers
syntax:37 (name := atomParser) "executedAtom%" : term
#check atomParser
syntax wordSyntax := "executedWord%"
#check wordSyntax
syntax:61 (name := binaryParser) term:62 " <executed> " term:63 : term
#check binaryParser
end ExecutedParsers
#check ExecutedParsers.atomParser
"#,
                &KVMap::new(),
                EngineExecutionLimits::new(limits().kernel),
            )
            .expect("parser declarations and subsequent queries are supported")
            .into_complete()
            .expect("both checking seats complete");
        assert_eq!(result.checks.len(), 4);
        assert_eq!(result.outputs.len(), 4);
        for (check, type_name) in result.checks.iter().zip([
            "Lean.ParserDescr",
            "Lean.ParserDescr",
            "Lean.TrailingParserDescr",
            "Lean.ParserDescr",
        ]) {
            assert_eq!(
                check.checked_type,
                Expr::const_(name(type_name), Vec::new())
            );
        }
        assert!(result.batch.executions.is_empty());
        assert!(result.execution_command_indices.is_empty());
        assert_eq!(result.batch.source_admissions.len(), 3);
        assert_eq!(result.newly_admitted_constants().len(), 3);
        for constant in ["atomParser", "wordSyntax", "binaryParser"] {
            let constant = name(&format!("ExecutedParsers.{constant}"));
            assert!(matches!(
                result.batch.engine.environment().find(&constant),
                Some(ConstantInfo::Defn(_))
            ));
            assert!(!base.environment().contains(&constant));
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn mixed_source_execution_retains_unnamed_parser_definitions_and_exact_names() {
    on_stack(|| {
        let base = imported_prelude();
        let result = base
            .execute_source_commands_with_checks(
                br#"
namespace ExecutedAnonymousParsers
def termExecutionMarker : Nat := 0
syntax "executionMarker" : term
#check termExecutionMarker_1
notation "executionNotation" => (3 : Nat)
#check termExecutionNotation
end ExecutedAnonymousParsers
"#,
                &KVMap::new(),
                EngineExecutionLimits::new(limits().kernel),
            )
            .expect("the executable source door admits generated parser declarations")
            .into_complete()
            .expect("both checking seats complete");
        assert_eq!(result.checks.len(), 2);
        for check in &result.checks {
            assert_eq!(
                check.checked_type,
                Expr::const_(name("Lean.ParserDescr"), Vec::new())
            );
        }
        for leaf in ["termExecutionMarker_1", "termExecutionNotation"] {
            let constant = name(&format!("ExecutedAnonymousParsers.{leaf}"));
            assert!(
                result
                    .newly_admitted_constants()
                    .iter()
                    .any(|declaration| declaration.name() == &constant),
                "the ordinary admission journal must retain {constant:?}"
            );
        }
    });
}

#[test]
fn parser_names_obey_existing_declaration_and_equation_name_reservations() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        for body in [
            r#"def occupied : Nat := 0
syntax (name := occupied) "collision%" : term"#,
            r#"syntax (name := occupied) "collision%" : term
def occupied : Nat := 0"#,
            r#"def occupied : Nat := 0
syntax occupied := "collision%""#,
            r#"syntax (name := occupied) "collision%" : term
syntax (name := occupied) "anotherCollision%" : term"#,
            r#"syntax occupied := "collision%"
syntax occupied := "anotherCollision%""#,
            r#"def base : Nat := 0
syntax (name := base.eq_1) "collision%" : term"#,
            r#"def future.eq_1 : Nat := 0
syntax (name := future) "collision%" : term"#,
        ] {
            let source = format!("namespace SyntaxCollision\n{body}\nend SyntaxCollision\n");
            assert!(
                base.check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
                "checking must refuse the colliding source name: {source}"
            );
            assert!(
                base.execute_source_commands_with_checks(
                    source.as_bytes(),
                    &KVMap::new(),
                    EngineExecutionLimits::new(limits().kernel),
                )
                .is_err(),
                "execution must refuse the colliding source name: {source}"
            );
            assert_eq!(base.logical_root(&KVMap::new()), before);
            for constant in ["occupied", "base", "base.eq_1", "future", "future.eq_1"] {
                assert!(
                    !base
                        .environment()
                        .contains(&name(&format!("SyntaxCollision.{constant}")))
                );
            }
        }
        let recovered = checked(
            &base,
            r#"syntax (name := SyntaxCollision.occupied) "collision%" : term"#,
        );
        assert!(matches!(
            recovered
                .environment()
                .find(&name("SyntaxCollision.occupied")),
            Some(ConstantInfo::Defn(_))
        ));
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn unsupported_parser_visibility_and_attributes_publish_no_partial_successor() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        for unsupported in [
            r#"private syntax hiddenParser := "hidden%""#,
            r#"@[simp] syntax (name := taggedParser) "tagged%" : term"#,
        ] {
            let source =
                format!("syntax (name := pendingParser) \"pending%\" : term\n{unsupported}\n");
            let error = base
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .expect_err("unimplemented visibility or attributes must be explicit");
            assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
            let error = base
                .execute_source_commands_with_checks(
                    source.as_bytes(),
                    &KVMap::new(),
                    EngineExecutionLimits::new(limits().kernel),
                )
                .expect_err("execution retains the same capability boundary");
            let mut cause = &error;
            while let EngineExecutionError::BatchCommand { error, .. } = cause {
                cause = error;
            }
            assert!(
                matches!(cause, EngineExecutionError::NotImplemented { .. }),
                "{error:?}"
            );
            assert_eq!(base.logical_root(&KVMap::new()), before);
            for constant in ["pendingParser", "hiddenParser", "taggedParser"] {
                assert!(!base.environment().contains(&name(constant)));
            }
        }
    });
}

#[test]
fn parser_admission_honors_the_callers_kernel_budget_and_recovers_after_exhaustion() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        let source: &[u8] = br#"syntax:37 (name := budgetedParser) "budgeted%" : term"#;
        let kernel = limits().kernel;
        let exhausted = kernel.narrowed(0, kernel.depth);
        let checked_stop = base
            .check_source_files(
                &[source],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(exhausted)),
            )
            .expect("kernel exhaustion is a nonanswer, not a source rejection");
        assert!(matches!(checked_stop, Outcome::Inconclusive(_)));
        let executed_stop = base
            .execute_source_commands_with_checks(
                source,
                &KVMap::new(),
                EngineExecutionLimits::new(exhausted),
            )
            .expect("execution preserves the kernel nonanswer");
        assert!(matches!(executed_stop, Outcome::Inconclusive(_)));
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert!(!base.environment().contains(&name("budgetedParser")));

        let recovered = base
            .execute_source_commands_with_checks(
                source,
                &KVMap::new(),
                EngineExecutionLimits::new(kernel),
            )
            .unwrap()
            .into_complete()
            .expect("the same parser succeeds with the original budget");
        assert!(matches!(
            recovered
                .batch
                .engine
                .environment()
                .find(&name("budgetedParser")),
            Some(ConstantInfo::Defn(_))
        ));
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

fn parser_module_session(imported: SourceOleanImport) -> SourceModuleSession {
    SourceModuleSession::from_lean_imports(
        imported,
        KVMap::new(),
        SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
        SourceModuleCacheLimits::default(),
    )
}

fn with_parser_modules<T>(
    files: &[(&str, &str)],
    run: impl FnOnce(&[SourceModuleInput<'_>], &Name) -> T,
) -> T {
    let names: Vec<_> = files.iter().map(|(module, _)| name(module)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    run(&inputs, &names[0])
}

fn checked_modules(
    session: &mut SourceModuleSession,
    files: &[(&str, &str)],
) -> Result<
    Outcome<fln::source_check::modules::SourceModuleCheck>,
    fln::source_check::modules::SourceModuleCheckError,
> {
    with_parser_modules(files, |inputs, entry| {
        session
            .check(inputs, entry)
            .map(|outcome| outcome.map_complete(|result| result.checked))
    })
}

const MODULE_PARSERS: &str = r#"module
prelude
public import Init.Prelude
namespace Library
syntax:37 (name := atomParser) "moduleAtom%" : term
syntax:61 (name := binaryParser) term:62 " <module> " term:63 : term
scoped syntax:40 (name := scopedParser) "moduleScoped%" : term
public syntax wordSyntax := "moduleWord%"
syntax:50 (name := wrappedParser) "moduleWrapped% " wordSyntax : term
syntax:40 "moduleGenerated" : term
public section
syntax secondWordSyntax := "moduleSecondWord%"
end
end Library
"#;

const MODULE_PARSER_FORWARDER: &str = "module\nprelude\npublic import Library";

#[test]
fn module_parsers_keep_private_bodies_and_export_opaque_checked_signatures() {
    on_stack(|| {
        let imported = prelude_import();
        let base = imported.engine.clone();
        let before = base.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let provider = checked_modules(&mut session, &[("Library", MODULE_PARSERS)])
            .unwrap()
            .into_complete()
            .expect("module parsers require only the actual checked data algebra");
        let consumer = checked_modules(
            &mut session,
            &[
                (
                    "Main",
                    r#"module
prelude
public import Forward
namespace Consumer
public syntax importedWord := Library.wordSyntax
syntax:51 (name := importedWrapper) "importedWrapper% " importedWord : term
syntax:52 (name := secondWrapper) "secondWrapper% " Library.secondWordSyntax : term
end Consumer
"#,
                ),
                ("Forward", MODULE_PARSER_FORWARDER),
                ("Library", MODULE_PARSERS),
            ],
        )
        .unwrap()
        .into_complete()
        .expect("public forwarding retains parser descriptions and meta provenance");
        // Syntax elaboration references the abbreviation constant at the pin.
        // The active grammar's expanded data must not replace that logical edge.
        for (engine, owner, target) in [
            (
                &provider.checked.engine,
                "Library.wrappedParser",
                "Library.wordSyntax",
            ),
            (
                &consumer.checked.engine,
                "Consumer.importedWord",
                "Library.wordSyntax",
            ),
            (
                &consumer.checked.engine,
                "Consumer.importedWrapper",
                "Consumer.importedWord",
            ),
        ] {
            let Some(ConstantInfo::Defn(definition)) = engine.environment().find(&name(owner))
            else {
                panic!("missing checked parser implementation {owner}");
            };
            let target = name(target);
            let mut found = false;
            let mut pending = vec![&definition.value];
            while let Some(expression) = pending.pop() {
                match expression.node() {
                    fln_core::expr::ExprNode::Const { name, .. } if *name == target => {
                        found = true;
                    }
                    fln_core::expr::ExprNode::App { f, a } => pending.extend([f, a]),
                    _ => {}
                }
            }
            assert!(
                found,
                "{owner} lost its checked alias dependency {target:?}"
            );
        }
        for (leaf, type_name) in [
            ("atomParser", "Lean.ParserDescr"),
            ("binaryParser", "Lean.TrailingParserDescr"),
            ("scopedParser", "Lean.ParserDescr"),
            ("wordSyntax", "Lean.ParserDescr"),
            ("wrappedParser", "Lean.ParserDescr"),
            ("termModuleGenerated", "Lean.ParserDescr"),
            ("secondWordSyntax", "Lean.ParserDescr"),
        ] {
            let parser = name(&format!("Library.{leaf}"));
            let Some(ConstantInfo::Defn(implementation)) =
                provider.checked.engine.environment().find(&parser)
            else {
                panic!("missing checked private parser {parser:?}");
            };
            let Some(ConstantInfo::Axiom(signature)) =
                consumer.checked.engine.environment().find(&parser)
            else {
                panic!("importing the parser must preserve its opaque signature: {parser:?}");
            };
            assert_eq!(signature.base, implementation.base);
            assert_eq!(
                signature.base.type_,
                Expr::const_(name(type_name), Vec::new())
            );
            assert!(!signature.is_unsafe);
            assert_eq!(implementation.safety, DefinitionSafety::Safe);
            assert!(!base.environment().contains(&parser));
        }
        for leaf in ["importedWord", "importedWrapper", "secondWrapper"] {
            assert!(matches!(
                consumer
                    .checked
                    .engine
                    .environment()
                    .find(&name(&format!("Consumer.{leaf}"))),
                Some(ConstantInfo::Defn(_))
            ));
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn imported_module_syntax_supports_local_expansions_and_scoped_activation() {
    on_stack(|| {
        let imported = prelude_import();
        let base = imported.engine.clone();
        let before = base.logical_root(&KVMap::new());
        let source = r#"module
public import Forward
namespace Consumer
public syntax importedWord := Library.wordSyntax
syntax:51 (name := importedWrapper) "importedWrapper% " importedWord : term
end Consumer
local macro_rules | `(moduleAtom%) => `(17)
local macro_rules | `(moduleWrapped% moduleWord%) => `(23)
local macro_rules | `(importedWrapper% moduleWord%) => `(29)
local macro_rules | `($left <module> $right) => `($left + $right)
public theorem atom_works : (moduleAtom%) = 17 := by rfl
public theorem abbreviation_works : (moduleWrapped% moduleWord%) = 23 := by rfl
public theorem imported_abbreviation_works : (importedWrapper% moduleWord%) = 29 := by rfl
public theorem trailing_works : (2 <module> 3) = 5 := by rfl
section
open scoped Library
local macro_rules | `(moduleScoped%) => `(31)
public theorem scoped_works : (moduleScoped%) = 31 := by rfl
end
"#;
        let files = [
            ("Main", source),
            ("Forward", MODULE_PARSER_FORWARDER),
            ("Library", MODULE_PARSERS),
            ("Init", "module\nprelude\npublic import Init.Prelude"),
        ];

        // The mixed source door must admit the same interfaces and retain the
        // same native journal before later queries or execution use its syntax.
        let executable = format!(
            "{source}\n#check atom_works\n#eval (importedWrapper% moduleWord%)\n#eval (2 <module> 3)\n"
        );
        let execution = with_parser_modules(
            &[
                ("Main", &executable),
                ("Forward", MODULE_PARSER_FORWARDER),
                ("Library", MODULE_PARSERS),
                ("Init", "module\nprelude\npublic import Init.Prelude"),
            ],
            |inputs, entry| {
                imported.execute_lean_source_modules(
                    inputs,
                    entry,
                    &KVMap::new(),
                    SourceProgramLimits::new(EngineExecutionLimits::new(limits().kernel)),
                    None,
                )
            },
        )
        .unwrap()
        .into_complete()
        .expect("mixed module execution publishes parser interfaces before use");
        let main = execution.modules.last().unwrap();
        assert_eq!(main.module, name("Main"));
        let batch = &main.commands.batch;
        let values: Vec<_> = batch
            .source_evaluation_indices
            .iter()
            .map(|&index| fln::closed_vm_value(&batch.executions[index].exit).unwrap())
            .collect();
        assert_eq!(
            values,
            vec![
                Some(fln::ClosedVmValue::Scalar(29)),
                Some(fln::ClosedVmValue::Scalar(5))
            ]
        );

        let mut session = parser_module_session(imported);
        let checked = checked_modules(&mut session, &files)
            .unwrap()
            .into_complete()
            .expect("local expansion consumes checked imported module syntax");
        for theorem in [
            "atom_works",
            "abbreviation_works",
            "imported_abbreviation_works",
            "trailing_works",
            "scoped_works",
        ] {
            assert!(matches!(
                checked.checked.engine.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }
        let escaped =
            format!("{source}\npublic theorem escaped : (moduleScoped%) = 31 := by rfl\n");
        let Err(error) = checked_modules(
            &mut session,
            &[
                ("Main", &escaped),
                ("Forward", MODULE_PARSER_FORWARDER),
                ("Library", MODULE_PARSERS),
                ("Init", "module\nprelude\npublic import Init.Prelude"),
            ],
        ) else {
            panic!("the scoped parser and local expansion must expire at section end");
        };
        assert_eq!(error.disposition().2, 1, "{error:?}");
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn module_parser_exports_refuse_private_dependencies_and_unsupported_visibility() {
    on_stack(|| {
        let imported = prelude_import();
        let base = imported.engine.clone();
        let before = base.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let Err(error) = checked_modules(
            &mut session,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import Init.Prelude\nimport Library\nsyntax (name := leakedParser) \"leaked% \" Library.wordSyntax : term",
                ),
                ("Library", MODULE_PARSERS),
            ],
        ) else {
            panic!("a public parser cannot depend on a privately imported parser alias");
        };
        assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");

        for unsupported in [
            r#"syntax hiddenWord := "hidden%""#,
            r#"private syntax hiddenWord := "hidden%""#,
            r#"@[simp] syntax (name := attributedParser) "attributed%" : term"#,
            r#"declare_syntax_cat generatedCategory"#,
            r#"macro "exportedMacro%" : term => `(1)"#,
        ] {
            let source = format!(
                "module\nprelude\npublic import Init.Prelude\nsyntax (name := pendingParser) \"pending%\" : term\n{unsupported}\n"
            );
            let Err(error) = checked_modules(&mut session, &[("Main", &source)]) else {
                panic!("unsupported companion declarations must remain explicit");
            };
            assert_eq!(
                error.disposition(),
                ("capability", false, 5),
                "{source}\n{error:?}"
            );
            assert!(!base.environment().contains(&name("pendingParser")));
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);

        let empty = SourceOleanImport::empty(&KVMap::new());
        let empty_engine = empty.engine.clone();
        let mut empty_session = parser_module_session(empty);
        for source in [
            "module\nprelude\nsyntax (name := fakeParser) \"fake%\" : term",
            "module\nprelude\npublic axiom Lean.ParserDescr : Type\nsyntax (name := fakeParser) \"fake%\" : term",
        ] {
            let Err(error) = checked_modules(&mut empty_session, &[("Main", source)]) else {
                panic!("a spelling cannot replace the actual checked parser algebra");
            };
            assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
        }
        assert!(empty_engine.environment().is_empty());
    });
}

#[path = "source_parser_descr_auxiliaries/artifacts.rs"]
mod artifacts;

#[path = "source_parser_descr_auxiliaries/categories.rs"]
mod categories;

#[path = "source_parser_descr_auxiliaries/macro_fallback.rs"]
mod macro_fallback;
