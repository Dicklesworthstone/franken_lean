//! User trigger groups select real theorem instances without changing their
//! proofs or hiding premises. Compare source behavior with the locked Reference.
#![forbid(unsafe_code)]

use super::*;

// The pinned grind elaborates against its support closure: with only the tactic and
// `Classical` imported it stops at `Unknown constant Lean.Grind.ToInt`, and without
// `Init.Grind.Lemmas` at `Lean.Grind.imp_eq_of_eq_true_left`. The program imports the closure the
// other grind suites use (`ROOTS`), plus `Classical`.
const LOGICAL_ROOTS: &[&str] = &[
    "Init.Grind.Tactics",
    "Init.Grind.Lemmas",
    "Init.Grind.ToInt",
    "Init.Grind.Norm",
    "Init.Grind.Cases",
    "Init.Data.Int.OfNat",
    "Init.Data.Ord.Basic",
    "Init.Classical",
];
const PATTERN_HEADER: &str = "prelude\nimport Init.Grind.Tactics\nimport Init.Grind.Lemmas\nimport Init.Grind.ToInt\nimport Init.Grind.Norm\nimport Init.Grind.Cases\nimport Init.Data.Int.OfNat\nimport Init.Data.Ord.Basic\nimport Init.Classical\n";

const ACCEPT: &[(&str, &str)] = &[
    (
        "global_trigger_introduces_missing_function",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\ngrind_pattern inverse => f x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind",
    ),
    (
        "only_usr_reactivates_registered_trigger",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\ngrind_pattern inverse => f x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind only [usr inverse]",
    ),
    (
        "simultaneous_patterns_keep_both_proof_premises",
        "opaque R : Nat → Nat → Prop := fun _ _ => True\naxiom transitive (x y z : Nat) : R x y → R y z → R x z\ngrind_pattern transitive => R x y, R y z\nexample (a b c d : Nat) (hab : R a b) (hbc : R b c) (hcd : R c d) : R a d := by grind",
    ),
    (
        "simultaneous_patterns_join_modulo_equalities",
        "opaque R : Nat → Nat → Prop := fun _ _ => True\naxiom transitive (x y z : Nat) : R x y → R y z → R x z\ngrind_pattern transitive => R x y, R y z\nexample (a b c d : Nat) (hbc : b = c) (hab : R a b) (hcd : R c d) : R a d := by grind only [usr transitive]",
    ),
    (
        "every_trigger_in_a_group_must_be_present",
        "opaque stamp : Nat → Nat := fun x => x\nopaque mark : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x, mark x\nexample (a b : Nat) (h : mark a = b) : stamp a = a := by grind",
    ),
    (
        "separate_registrations_are_alternatives",
        "opaque stamp : Nat → Nat := fun x => x\nopaque mark : Nat → Nat := fun x => x\nopaque other : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x, mark x\ngrind_pattern stamp_eq => stamp x, other x\nexample (a b : Nat) (h : mark a = b) : stamp a = a := by grind only [usr stamp_eq]\nexample (a b : Nat) (h : other a = b) : stamp a = a := by grind only [usr stamp_eq]",
    ),
    (
        "polymorphic_pattern_universes_are_instantiated",
        "universe u\nopaque stamp {α : Type u} (x : α) : α := x\naxiom stamp_eq {α : Type u} (x : α) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nexample (a : Nat) : stamp (stamp a) = a := by grind\nexample {α : Type u} (a : α) : stamp a = a := by grind only [usr stamp_eq]",
    ),
    (
        "ground_constant_trigger",
        "opaque P : Prop := True\naxiom witness : P\ngrind_pattern witness => P\nexample : P := by grind\nexample : P := by grind only [usr witness]",
    ),
    (
        "opaque_proof_uses_registered_trigger",
        "opaque P : Nat → Prop := fun _ => True\naxiom witness (x : Nat) : P x\nopaque sealed (x : Nat) : P x := witness x\ngrind_pattern sealed => P x\nexample (a : Nat) : P a := by grind only [usr sealed]",
    ),
    (
        "proof_definition_uses_original_checked_body",
        "opaque P : Nat → Prop := fun _ => True\nopaque Q : Nat → Prop := fun _ => True\naxiom both (x : Nat) : P x ∧ Q x\ndef selected (x : Nat) : P x := (both x).left\ngrind_pattern selected => Q x\nexample (a : Nat) (ha : Q a) : P a := by grind only [usr selected]",
    ),
    (
        "checked_projection_trigger_binds_its_receiver",
        "structure Box where\n  value : Nat\nopaque mark : Box → Box := fun x => x\naxiom mark_eq (x : Box) : mark x = x\ngrind_pattern mark_eq => x.value\nexample (x : Box) (v : Nat) (hv : x.value = v) : mark x = x := by grind only [usr mark_eq]",
    ),
    (
        "registered_theorem_keeps_a_required_premise",
        "opaque P : Nat → Prop := fun _ => True\nopaque stamp : Nat → Nat := fun x => x\naxiom conditional (x : Nat) : P x → stamp x = x\ngrind_pattern conditional => stamp x\nexample (a : Nat) (ha : P a) : stamp a = a := by grind",
    ),
    (
        "namespace_registration_and_selection",
        "namespace Helpers\nopaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nend Helpers\nopen Helpers\nexample (a : Nat) : stamp a = a := by grind only [usr stamp_eq]",
    ),
    (
        "repeated_pattern_variable_respects_equality",
        "opaque R : Nat → Nat → Prop := fun _ _ => True\nopaque P : Nat → Prop := fun _ => True\naxiom diagonal (x : Nat) : R x x → P x\ngrind_pattern diagonal => R x x\nexample (a b : Nat) (hab : a = b) (hr : R a b) : P b := by grind",
    ),
    // An unmodified name takes the pin's `.infer` route, which infers its own trigger,
    // the minimal indexable `f x` (`trace.grind.ematch`: "activated `inverse`, [f #0]"),
    // rather than the larger default `g (f x)` that a term parameter keeps. The registered
    // pattern is also `f x`, but `only` leaves registered patterns out
    // (`only_excludes_registered_patterns`), so the trigger here is the inferred one.
    (
        "ordinary_selection_infers_minimal_patterns",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\ngrind_pattern inverse => f x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind only [inverse]",
    ),
    (
        "dependent_proof_parameter_pattern_triggers_grind",
        "universe u\nnoncomputable opaque pick {α : Sort u} {p : α → Prop} (h : ∃ a, p a) : α := Classical.choose h\naxiom pick_spec {α : Sort u} {p : α → Prop} (h : ∃ a, p a) : p (pick h)\ngrind_pattern pick_spec => pick h\nexample {α : Type} {p : α → Prop} (h : ∃ a, p a) : p (pick h) := by grind\nexample {α : Type} {p : α → Prop} (h : ∃ a, p a) : p (pick h) := by grind only [usr pick_spec]",
    ),
    (
        "imported_exists_choose_spec_triggers_grind",
        "example {α : Type} {p : α → Prop} (h : ∃ a, p a) : p h.choose := by grind\nexample {α : Type} {p : α → Prop} (h : ∃ a, p a) : p h.choose := by grind only [usr Exists.choose_spec]",
    ),
];

const REFUSE: &[(&str, &str)] = &[
    (
        "unregistered_theorem_is_not_activated",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind",
    ),
    (
        "only_excludes_registered_patterns",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\ngrind_pattern inverse => f x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind only",
    ),
    (
        "usr_requires_only",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nexample (a : Nat) : stamp a = a := by grind [usr stamp_eq]",
    ),
    (
        "usr_requires_registered_patterns",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\nexample (a : Nat) : stamp a = a := by grind only [usr stamp_eq]",
    ),
    (
        "usr_requires_a_global_identifier",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nexample (a : Nat) : stamp a = a := by grind only [usr (stamp_eq)]",
    ),
    (
        "half_of_a_simultaneous_group_is_insufficient",
        "opaque stamp : Nat → Nat := fun x => x\nopaque mark : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x, mark x\nexample (a : Nat) : stamp a = a := by grind",
    ),
    (
        "matching_does_not_fabricate_proof_premises",
        "opaque P : Nat → Prop := fun _ => True\nopaque stamp : Nat → Nat := fun x => x\naxiom conditional (x : Nat) : P x → stamp x = x\ngrind_pattern conditional => stamp x\nexample (a : Nat) : stamp a = a := by grind",
    ),
    (
        "repeated_pattern_variable_cannot_match_distinct_arguments",
        "opaque R : Nat → Nat → Prop := fun _ _ => True\nopaque P : Nat → Prop := fun _ => True\naxiom diagonal (x : Nat) : R x x → P x\ngrind_pattern diagonal => R x x\nexample (a b : Nat) (hr : R a b) : P a := by grind",
    ),
    // The same theorem as a term parameter keeps the default trigger `g (f x)`
    // ("activated `(inverse)`, [g (f #0)]"), which no hypothesis instantiates.
    (
        "term_selection_infers_default_patterns",
        "opaque f : Nat → Nat := fun x => x\nopaque g : Nat → Nat := fun x => x\naxiom inverse (x : Nat) : g (f x) = x\ngrind_pattern inverse => f x\nexample (a b c : Nat) (hb : f b = a) (hc : f c = a) : b = c := by grind only [(inverse)]",
    ),
];

const GOALS: &[(&str, &str, &str, &str)] = &[
    (
        "registered_pattern_closes_before_next_tactic",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nexample (a : Nat) : stamp a = a := by\n  try grind\n  rfl",
        "No goals to be solved",
        "NoGoals",
    ),
    (
        "registered_pattern_sequence_preserves_goal_accounting",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\ngrind_pattern stamp_eq => stamp x\nexample (a : Nat) : stamp a = a := by try grind; rfl",
        "unsolved goals",
        "UnsolvedGoals",
    ),
];

fn artifacts_preserve_explicit_pattern_consumption(engine: &Engine) {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{OleanWriteBudget, SourceModuleInput};
    let module = name("GrindPatternsLibrary");
    let declarations = "prelude\nnamespace ArtifactGrind\naxiom A : Type\naxiom P : A -> Prop\naxiom Q : A -> Prop\naxiom step (x : A) : P x -> Q x\n";
    let compile = |registered: bool| {
        let source = format!(
            "{declarations}{}end ArtifactGrind\n",
            if registered {
                "grind_pattern step => P x\n"
            } else {
                ""
            }
        );
        Engine::builder()
            .build_empty()
            .compile_source_modules(
                &[SourceModuleInput {
                    name: &module,
                    source: source.as_bytes(),
                }],
                &module,
                &KVMap::new(),
                SourceModuleCheckLimits::new(limits()),
                OleanWriteBudget::default(),
            )
            .unwrap()
            .into_complete()
            .unwrap()
    };
    let import = |built: &fln::source_check::modules::SourceModuleBuild| {
        let artifact = &built.artifacts[0];
        engine
            .import_olean_modules_for_source(
                &[OleanModuleInput {
                    name: &module,
                    artifact: &artifact.bytes,
                    server_artifact: None,
                    private_artifact: None,
                }],
                std::slice::from_ref(&module),
                &KVMap::new(),
                SourceOleanImportLimits::new(OleanCheckLimits::new(
                    4 << 20,
                    limits().admission.kernel,
                )),
            )
            .unwrap()
            .into_complete()
            .unwrap()
    };
    let before = engine.logical_root(&KVMap::new());
    let registered = import(&compile(true));
    assert_eq!(registered.modules[0].grind_patterns, 1);
    // The real admitted Init.Grind.Tactics module supplies the tactic marker;
    // the independently built library needs only the primitive type theory.
    let consumer = b"theorem artifactUse (x : ArtifactGrind.A) (h : ArtifactGrind.P x) : ArtifactGrind.Q x := by grind only [usr ArtifactGrind.step]";
    let checked = registered
        .engine
        .check_source_files(&[consumer], &KVMap::new(), limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(matches!(
        checked.engine.environment().find(&name("artifactUse")),
        Some(fln::ConstantInfo::Thm(_))
    ));
    let unregistered = import(&compile(false));
    assert_eq!(unregistered.modules[0].grind_patterns, 0);
    assert!(!matches!(
        unregistered
            .engine
            .check_source_files(&[consumer], &KVMap::new(), limits()),
        Ok(Outcome::Complete(_)),
    ));
    let missing_premise = b"theorem missingPremise (x : ArtifactGrind.A) : ArtifactGrind.Q x := by grind only [usr ArtifactGrind.step]";
    assert!(!matches!(
        registered
            .engine
            .check_source_files(&[missing_premise], &KVMap::new(), limits()),
        Ok(Outcome::Complete(_)),
    ));
    assert!(
        !registered
            .engine
            .environment()
            .contains(&name("artifactUse"))
    );
    assert_eq!(engine.logical_root(&KVMap::new()), before);
}

#[test]
fn registered_patterns_match_the_live_pin() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from)
            else {
                assert!(
                    std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                    "Reference required"
                );
                eprintln!("SKIP: locked Reference absent");
                return;
            };
            let compiler = library.parent().unwrap().parent().unwrap().join("bin/lean");
            let version = Command::new(&compiler).arg("--version").output().unwrap();
            assert!(version.status.success());
            assert!(String::from_utf8_lossy(&version.stdout).contains(fln::OLEAN_PIN_COMMIT));
            let directory =
                std::env::temp_dir().join(format!("fln-grind-patterns-{}", std::process::id()));
            std::fs::create_dir_all(&directory).unwrap();
            for (success, cases) in [(true, ACCEPT), (false, REFUSE)] {
                for (label, source) in cases {
                    let path = directory.join(format!("{label}.lean"));
                    std::fs::write(&path, format!("{PATTERN_HEADER}{source}\n")).unwrap();
                    let output = Command::new(&compiler)
                        .arg("-j1")
                        .arg(&path)
                        .output()
                        .unwrap();
                    assert_eq!(
                        output.status.success(),
                        success,
                        "pin {label}: {}{}",
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                }
            }
            for (label, source, expected, _) in GOALS {
                let path = directory.join(format!("{label}.lean"));
                std::fs::write(&path, format!("{PATTERN_HEADER}{source}\n")).unwrap();
                let output = Command::new(&compiler)
                    .arg("-j1")
                    .arg(&path)
                    .output()
                    .unwrap();
                let diagnostic = format!(
                    "{}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
                assert!(
                    !output.status.success() && diagnostic.contains(*expected),
                    "pin {label}: expected {expected:?}, got {diagnostic}"
                );
            }
            let engine = base_with_roots(&library, LOGICAL_ROOTS, 1);
            artifacts_preserve_explicit_pattern_consumption(&engine);
            let options = KVMap::new();
            let before = engine.logical_root(&options);
            let mut failures = Vec::new();
            for (success, cases) in [(true, ACCEPT), (false, REFUSE)] {
                for (label, source) in cases {
                    eprintln!("grind pattern: native {label} (accept={success})");
                    match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                        Ok(Outcome::Complete(_)) if success => {}
                        Err(error)
                            if !success
                                && error.disposition().0 == "elaboration"
                                && error.disposition().2 == 1 => {}
                        result => record_failure(&mut failures, label, format!("{result:?}")),
                    }
                    assert_eq!(engine.logical_root(&options), before, "{label}");
                }
            }
            for (label, source, _, expected) in GOALS {
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Err(error) if format!("{error:?}").contains(*expected) => {}
                    result => record_failure(&mut failures, label, format!("{result:?}")),
                }
                assert_eq!(engine.logical_root(&options), before, "{label}");
            }
            let recovery = ACCEPT[0].1;
            let first = engine.check_source_files(&[recovery.as_bytes()], &options, limits());
            let second = engine.check_source_files(&[recovery.as_bytes()], &options, limits());
            match (first, second) {
                (Ok(Outcome::Complete(first)), Ok(Outcome::Complete(second))) => {
                    assert_eq!(first.result_logical_root, second.result_logical_root);
                }
                results => record_failure(
                    &mut failures,
                    "registered_pattern_recovery",
                    format!("{results:?}"),
                ),
            }
            assert_eq!(engine.logical_root(&options), before);
            assert!(failures.is_empty(), "grind pattern failures: {failures:?}");
        })
        .unwrap()
        .join()
        .unwrap();
}
