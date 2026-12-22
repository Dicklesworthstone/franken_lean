//! Registered simp rules use immutable source snapshots and both checking engines.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, Outcome, SourceCheckLimits};
use fln_elab::source::TacticError;
use fln_elab::source::scope::simp;

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn checked(base: &Engine, sources: &[&str]) -> fln::SourceFileCheck {
    base.check_source_files(
        &sources.iter().map(|s| s.as_bytes()).collect::<Vec<_>>(),
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|e| panic!("{sources:?}\n{e:?}"))
    .into_complete()
    .unwrap()
}
fn refused(base: &Engine, source: &str) {
    let root = base.logical_root(&KVMap::new());
    let result = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    );
    assert!(!matches!(result, Ok(Outcome::Complete(_))), "{source}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
}
fn refused_with_tactic(base: &Engine, source: &str, expected: TacticError) {
    let root = base.logical_root(&KVMap::new());
    let error = match base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) {
        Err(error) => error,
        Ok(_) => panic!("expected {expected:?}: {source}"),
    };
    assert!(
        matches!(&error, fln::SourceCheckError::Command { error, .. }
            if matches!(error.as_ref(),
                fln::EngineExecutionError::Frontend(fln::DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::Tactic(actual)
                    )
                )) if actual == &expected)),
        "{source}\n{error}",
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
}
const WRAP: &str = "def wrap.{u} {A : Sort u} (x : A) : A := x\n\
    theorem unwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl\n";

#[test]
fn phase_registration_suppresses_the_converse_across_both_trees() {
    let base = checked(
        &engine(),
        &["axiom f : Nat → Nat\naxiom law (n : Nat) : n = f n"],
    )
    .engine;
    let inverse = checked(
        &base,
        &[
            "attribute [simp] law\nattribute [simp ↓ ←] law\ntheorem use (n : Nat) : f n = n := by simp",
        ],
    );
    let rows = simp::read(inverse.engine.environment()).unwrap();
    assert_eq!(rows.len(), 1);
    assert!(rows[0].reverse && !rows[0].post);
    refused(
        &inverse.engine,
        "attribute [simp] law\ntheorem masked (n : Nat) : f n = n := by simp",
    );
    checked(
        &inverse.engine,
        &[
            "attribute [simp] law\ntheorem explicitRestores (n : Nat) : f n = n := by simp only [← law]",
        ],
    );
    checked(
        &base,
        &[
            "attribute [simp] law\nattribute [local simp ↓ ←] law\ntheorem localInverse (n : Nat) : f n = n := by simp",
        ],
    );
}

#[test]
fn explicit_arguments_can_keep_the_same_theorem_in_both_phases() {
    checked(
        &engine(),
        &[
            "axiom keep : Nat → Nat → Nat\naxiom slow : Nat → Nat\naxiom erase (a b : Nat) : keep a b = b\naxiom expansion (n : Nat) : slow n = slow (slow n)\ntheorem use (n : Nat) : keep (slow n) n = n := by simp only [expansion, ↓ erase, ↑ erase]",
        ],
    );
}

#[test]
fn simp_abbreviations_publish_real_unfold_entries_without_equation_theorems() {
    let base = engine();
    let admitted = base
        .admit_source_declaration(
            b"@[simp 700] abbrev wrap.{u} {A : Sort u} (x : A) : A := x",
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(admitted.admissions.len(), 1);
    assert!(
        !admitted
            .engine
            .environment()
            .contains(&Name::from_components(["wrap", "eq_1"])),
        "reducible abbreviations register unfolding without generating equations",
    );
    let rows = simp::read(admitted.engine.environment()).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].declaration, Name::from_components(["wrap"]));
    assert_eq!(rows[0].priority, 700);
    assert!(!rows[0].reverse);
    let exported =
        simp::export::registrations(base.environment(), admitted.engine.environment(), 1 << 20)
            .unwrap();
    assert!(matches!(
        exported.entries.as_slice(),
        [simp::export::Kind::Unfold(name)] if name == &Name::from_components(["wrap"])
    ));
    checked(
        &admitted.engine,
        &["theorem use (n : Nat) : wrap (wrap n) = n := by simp"],
    );
    assert!(simp::read(base.environment()).unwrap().is_empty());
}

#[test]
fn simp_abbreviations_drive_checked_proofs_and_match_the_pin() {
    use std::path::PathBuf;
    use std::process::Command;

    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let lib = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from)?;
            Some(lib.parent()?.parent()?.join("bin/lean"))
        })
        .filter(|path| path.is_file());
    assert!(
        reference.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference is required for simp abbreviation controls",
    );
    if let Some(binary) = &reference {
        let output = Command::new(binary).arg("--githash").output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap().trim(),
            fln::OLEAN_PIN_COMMIT,
        );
    } else {
        eprintln!("SKIP: pinned Reference absent; native abbreviation controls still run");
    }
    let root = fln_core::scratch::ScratchRoot::suite("simp-abbrev").unwrap();
    let law = "axiom mystery : Nat → Nat\naxiom law (n : Nat) : mystery n = n\n";
    let fact = "abbrev fact (n : Nat) : mystery n = n := law n\n";
    let proof = "theorem works (n : Nat) : mystery n = n := by simp\n";
    for (label, source, accepted) in [
        ("tagged", format!("{law}@[simp] {fact}{proof}"), true),
        (
            "definition",
            format!("{law}@[simp] def fact (n : Nat) : mystery n = n := law n\n{proof}"),
            true,
        ),
        (
            "aliased_proof",
            format!("{law}abbrev Relation (n : Nat) : Prop := mystery n = n\n@[simp] def fact (n : Nat) : Relation n := law n\n{proof}"),
            true,
        ),
        (
            "aliased_theorem",
            format!("{law}abbrev Relation (n : Nat) : Prop := mystery n = n\n@[simp] theorem fact (n : Nat) : Relation n := law n\n{proof}"),
            true,
        ),
        ("missing", format!("{law}{fact}{proof}"), false),
        (
            "erased",
            format!("{law}@[simp] {fact}attribute [-simp] fact\n{proof}"),
            false,
        ),
        (
            "data",
            "@[simp 700] abbrev wrap.{u} {A : Sort u} (x : A) : A := x\ntheorem use (n : Nat) : wrap (wrap n) = n := by simp\n".to_owned(),
            true,
        ),
        (
            "reverse_data",
            "@[simp ←] abbrev shifted (n : Nat) : Nat := n + 1\n".to_owned(),
            false,
        ),
    ] {
        let base = engine();
        let before = base.logical_root(&KVMap::new());
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        if accepted {
            let complete = result
                .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
                .into_complete()
                .expect("both native checkers finish the proof");
            assert_eq!(
                complete.theorems,
                if label == "aliased_theorem" { 2 } else { 1 },
                "{source}",
            );
        } else {
            let error = result.expect_err("a missing rule or invalid orientation must refuse");
            assert_eq!(error.disposition().2, 1, "{source}\n{error:?}");
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        if let Some(binary) = &reference {
            let path = root.join(format!("{label}.lean"));
            std::fs::write(&path, &source).unwrap();
            let output = Command::new(binary)
                .arg("-j1")
                .arg(&path)
                .env_remove("LEAN_PATH")
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(if accepted { 0 } else { 1 }),
                "{source}\n{output:?}",
            );
        }
    }
}

#[test]
fn simp_abbreviations_keep_proof_origins_replaceable_and_reject_forged_data_snapshots() {
    use fln::{Expr, Level};
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    use fln_env::environment::Environment;

    let selected = checked(
        &engine(),
        &[
            "axiom mystery : Nat → Nat\naxiom law (n : Nat) : mystery n = n\n@[simp] abbrev fact (n : Nat) : mystery n = n := law n\ntheorem alternate (n : Nat) : mystery n = n := law n",
        ],
    );
    let origin = Name::from_components(["fact"]);
    let auxiliary = Name::from_components(["alternate"]);
    let rows = simp::read(selected.engine.environment()).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].proof.as_ref(), Some(&origin));
    let replaced =
        simp::register_imported_proof(selected.engine.environment(), &origin, &auxiliary, 800)
            .unwrap();
    let rows = simp::read(&replaced).unwrap();
    assert_eq!(
        rows.len(),
        1,
        "the auxiliary replaces the source-origin slot"
    );
    assert_eq!(rows[0].proof.as_ref(), Some(&auxiliary));
    let erased = simp::update(&replaced, &origin, None).unwrap();
    assert!(simp::read(&erased).unwrap().is_empty());
    let restored = simp::update(&erased, &origin, Some((700, false))).unwrap();
    let rows = simp::read(&restored).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].proof.as_ref(), Some(&origin));
    assert_eq!(rows[0].priority, 700);

    let journal = selected
        .engine
        .environment()
        .extension(&simp::export::journal_name())
        .unwrap();
    let payload = journal.entries().next().unwrap().payload.clone();
    let forged = Environment::new()
        .add_decl(ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: origin.clone(),
                level_params: vec![],
                type_: Expr::sort(Level::one()),
            },
            value: Expr::sort(Level::zero()),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![origin],
        }))
        .unwrap()
        .register_extension(journal.descriptor.clone())
        .unwrap()
        .push_extension_entry(&journal.descriptor.name, payload)
        .unwrap();
    assert_eq!(simp::read(&forged), Err(simp::SimpSetError::Malformed));
}

#[test]
fn simp_preserves_terminal_predicates_while_opening_rule_binders() {
    let base = engine();
    // The pin accepts the selected fact at its declared predicate and refuses
    // to unfold that predicate just to select the fact at a different goal.
    for opacity in ["", "attribute [irreducible] Named\n"] {
        let declarations = format!(
            "def Named (p : Prop) : Prop := p\n\
             theorem namedFact (p : Prop) (h : p) : Named p := h\n{opacity}"
        );
        let scoped = checked(&base, &[&declarations]).engine;
        let root = scoped.logical_root(&KVMap::new());
        checked(
            &scoped,
            &["theorem selected (p : Prop) (h : p) : Named p := by simp only [namedFact p h]"],
        );
        let refusal = scoped
            .check_source_files(
                &[b"theorem unrelatedHead (p : Prop) (h : p) : p := by simp only [namedFact p h]"],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err("simp only must preserve the selected fact's predicate");
        assert!(
            !matches!(
                refusal.disposition().0,
                "resource" | "inconclusive" | "internal-fault"
            ),
            "predicate selection is a semantic refusal: {refusal:?}"
        );
        assert_eq!(scoped.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn inline_simp_attributes_are_registered_only_after_checked_admission() {
    let base = engine();
    let result = checked(
        &base,
        &["def wrap.{u} {A : Sort u} (x : A) : A := x\n\
         @[simp 800] theorem unwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl\n\
         theorem nested (n : Nat) : wrap (wrap n) = n := by simp\n\
         theorem typeValue (A : Type) : wrap A = A := by simp"],
    );
    assert_eq!(result.commands, 4);
    assert_eq!(result.theorems, 3);
    let rules = simp::read(result.engine.environment()).unwrap();
    assert_eq!(rules.len(), 1);
    assert_eq!(rules[0].declaration, Name::from_components(["unwrap"]));
    assert_eq!(rules[0].priority, 800);
    assert!(!rules[0].reverse);
    assert!(simp::read(base.environment()).unwrap().is_empty());
    let defined = checked(&base, &["def wrap (n : Nat) : Nat := n"]).engine;
    for bad in [
        "@[simp] theorem circular (n : Nat) : wrap n = n := by simp",
        "@[simp] theorem bad : (0 : Nat) = 1 := by rfl",
        "@[simp ←] theorem unsupported (p : Prop) (h : p) : p := by exact h",
        "@[simp ←] def backwards (n : Nat) := n",
    ] {
        refused(&defined, bad);
    }
    assert!(simp::read(defined.environment()).unwrap().is_empty());
}

#[test]
fn inline_attributes_bind_qualified_names_and_survive_command_and_file_scopes() {
    let base = engine();
    let result = checked(
        &base,
        &[
            "namespace N\n@[simp] def wrap.{u} {A : Sort u} (x : A) : A := x\n\
         @[simp ← 900] theorem «re.verse».{u} {A : Sort u} (x : A) : x = wrap x := by rfl\nend N",
            "open N\ntheorem use (n : Nat) : wrap (wrap n) = n := by simp\n\
         attribute [-simp] wrap «re.verse»",
        ],
    );
    assert_eq!(result.theorems, 3);
    assert!(simp::read(result.engine.environment()).unwrap().is_empty());
    assert!(
        result
            .engine
            .environment()
            .contains(&Name::from_components(["N", "re.verse"]))
    );
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["N", "wrap"]))
    );
}

#[test]
fn single_declaration_admission_publishes_the_simp_extension_and_logical_root() {
    let base = engine();
    let admitted = base
        .admit_source_declaration(
            b"@[simp] def wrapped (n : Nat) := n",
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(admitted.base_logical_root, base.logical_root(&KVMap::new()));
    assert_eq!(
        admitted.result_logical_root,
        admitted.engine.logical_root(&KVMap::new())
    );
    assert_ne!(admitted.base_logical_root, admitted.result_logical_root);
    assert_eq!(simp::read(admitted.engine.environment()).unwrap().len(), 2);
    checked(
        &admitted.engine,
        &["theorem use (n : Nat) : wrapped (wrapped n) = n := by simp"],
    );
    refused(
        &base,
        "@[simp] def early (n : Nat) := n\n@[unknown] def later := 0",
    );
    let absolute = base
        .admit_source_declaration(
            b"@[simp] def _root_.absolute (n : Nat) := n",
            &KVMap::new(),
            limits(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        simp::read(absolute.engine.environment())
            .unwrap()
            .iter()
            .map(|row| row.declaration.clone())
            .collect::<Vec<_>>(),
        [
            Name::from_components(["absolute", "eq_1"]),
            Name::from_components(["absolute"]),
        ],
    );
    checked(
        &absolute.engine,
        &["theorem use (n : Nat) : absolute n = n := by simp"],
    );
    checked(
        &base,
        &[
            "namespace N\n@[simp] def _root_.absolute (n : Nat) := n\nend N\ntheorem use (n : Nat) : absolute n = n := by simp",
        ],
    );
}

#[test]
fn executable_definition_door_cannot_silently_drop_inline_metadata() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let result = base.execute_source_definition(
        b"@[simp] def wrapped : Nat := 7",
        &KVMap::new(),
        fln::EngineExecutionLimits::new(limits().kernel),
    );
    assert!(result.is_err());
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(simp::read(base.environment()).unwrap().is_empty());
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["wrapped"]))
    );
}

#[test]
fn registered_polymorphic_lemmas_simplify_without_an_explicit_rule_list() {
    let base = checked(&engine(), &[WRAP]).engine;
    refused(&base, "theorem missing (n : Nat) : wrap n = n := by simp");
    let result = checked(
        &base,
        &["attribute [simp] unwrap\n\
        theorem nested (n : Nat) : wrap (wrap n) = n := by simp\n\
        theorem generic {A : Type} (x : A) : wrap (wrap x) = x := by simp []\n\
        theorem higher (A : Type) : wrap A = A := by simp"],
    );
    assert_eq!(result.commands, 4);
    assert_eq!(result.theorems, 3);
    assert!(simp::read(base.environment()).unwrap().is_empty());
    assert_eq!(simp::read(result.engine.environment()).unwrap().len(), 1);
}

#[test]
fn only_excludes_defaults_and_erasure_is_snapshot_local() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    refused(
        &base,
        "theorem missing (n : Nat) : wrap n = n := by simp only []",
    );
    let erased = checked(&base, &["attribute [-simp] unwrap"]).engine;
    refused(&erased, "theorem missing (n : Nat) : wrap n = n := by simp");
    checked(
        &base,
        &["theorem retained (n : Nat) : wrap n = n := by simp"],
    );
    checked(
        &erased,
        &["theorem explicit (n : Nat) : wrap n = n := by simp only [unwrap]"],
    );
    assert_ne!(
        base.logical_root(&KVMap::new()),
        erased.logical_root(&KVMap::new())
    );
    assert_eq!(simp::read(base.environment()).unwrap().len(), 1);
    assert!(simp::read(erased.environment()).unwrap().is_empty());
}

#[test]
fn per_call_erasures_and_readditions_follow_argument_order_without_changing_defaults() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    let before = simp::read(base.environment()).unwrap();
    for rules in [
        "simp [-unwrap]",
        "simp [unwrap, -unwrap]",
        "simp only [unwrap, -unwrap]",
        "simp [-unwrap, unwrap, -unwrap]",
    ] {
        refused(
            &base,
            &format!("theorem excluded (n : Nat) : wrap (wrap n) = n := by {rules}"),
        );
    }
    for rules in [
        "simp [-unwrap, unwrap]",
        "simp only [-unwrap, unwrap]",
        "simp only [(unwrap)]",
        "simp only [unwrap, -unwrap, unwrap]",
        "simp only [(unwrap n), -unwrap]",
        "simp [-wrap]",
        "simp",
    ] {
        let result = checked(
            &base,
            &[&format!(
                "theorem restored (n : Nat) : wrap n = n := by {rules}"
            )],
        );
        assert_eq!(simp::read(result.engine.environment()).unwrap(), before);
    }
    assert_eq!(simp::read(base.environment()).unwrap(), before);
}

/// Only a bare identifier names a declaration in a simp argument; a parenthesized one is a
/// term rule, as at the pin (`resolveSimpIdTheorem?` matches `$id:ident`; bead
/// `franken_lean-jxw`). Each verdict below is the pinned Reference's, measured on 2026-10-07:
/// `-unwrap` does not erase the term rule `(unwrap)`, and `(wrap)`, a term whose type is not a
/// proposition, is refused ("Invalid simp theorem: Expected a proposition") where the bare
/// `wrap` is unfolded.
#[test]
fn a_parenthesized_simp_argument_is_a_term_rule_not_a_declaration() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    checked(
        &base,
        &["theorem kept (n : Nat) : wrap (wrap n) = n := by simp only [(unwrap), -unwrap]"],
    );
    let error = base
        .check_source_files(
            &["theorem paren (n : Nat) : wrap n = n := by simp only [(wrap)]".as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("a parenthesized definition is not a proposition")
        .to_string();
    assert!(
        error.contains("Invalid simp theorem: Expected a proposition"),
        "{error}"
    );
    checked(
        &base,
        &["theorem bare (n : Nat) : wrap n = n := by simp only [wrap]"],
    );
}

#[test]
fn global_erasure_cannot_capture_a_same_named_local_proof() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    checked(
        &base,
        &[
            "theorem localRule (f : Nat -> Nat) (n : Nat) (unwrap : f n = n) : f n = n := by simp [unwrap, -unwrap]\n\
        theorem localAfter (f : Nat -> Nat) (n : Nat) (unwrap : f n = n) : f n = n := by simp [-unwrap, unwrap]",
        ],
    );
    refused(
        &base,
        "theorem removed (n unwrap : Nat) : wrap n = n := by simp [-unwrap]",
    );
    refused(
        &base,
        "theorem missing (n : Nat) (onlyLocal : n = n) : n = n := by simp [-onlyLocal]",
    );
}

#[test]
fn scoped_erasure_and_explicit_unfolding_use_normal_source_resolution() {
    checked(
        &engine(),
        &["namespace A\n\
        def «wrap.x».{u} {T : Sort u} (x : T) : T := x\n\
        @[simp] theorem «unwrap.x».{u} {T : Sort u} (x : T) : «wrap.x» x = x := by rfl\n\
        theorem inNamespace (n : Nat) : «wrap.x» n = n := by simp only [«wrap.x»]\n\
        end A\nopen A\n\
        theorem opened (n : Nat) : «wrap.x» n = n := by simp [-«unwrap.x», «wrap.x»]\n\
        theorem atRoot (n : Nat) : «wrap.x» n = n := by simp [-_root_.A.«unwrap.x», A.«unwrap.x»]\n\
        theorem higher (T : Type) : «wrap.x» T = T := by simp only [«wrap.x»]"],
    );
    // Grouping makes a term, not a declaration: the pin refuses `((«wrap.x»))` as a simp
    // theorem (measured 2026-10-07; bead `franken_lean-jxw`).
    refused(
        &checked(
            &engine(),
            &["namespace A\ndef «wrap.x».{u} {T : Sort u} (x : T) : T := x\nend A\nopen A"],
        )
        .engine,
        "theorem grouped (n : Nat) : «wrap.x» n = n := by simp only [((«wrap.x»))]",
    );
    let base = checked(
        &engine(),
        &["namespace A\ndef wrap (n : Nat) := n\nend A\nnamespace B\ndef wrap (n : Nat) := n\nend B"],
    ).engine;
    refused(
        &base,
        "open A B\ntheorem ambiguous (n : Nat) : n = n := by simp [-wrap]",
    );
    refused(
        &base,
        "open A B\ntheorem ambiguous (n : Nat) : A.wrap n = n := by simp only [wrap]",
    );
    refused(
        &base,
        "open A\ntheorem shadow (n : Nat) (wrap : Nat) : A.wrap n = n := by simp only [wrap]",
    );
}

#[test]
fn selected_reverse_direction_replaces_the_registered_direction() {
    checked(
        &engine(),
        &["def left (n : Nat) : Nat := n\n\
        def right (n : Nat) : Nat := n\n\
        @[simp] theorem bridge (n : Nat) : left n = right n := by rfl\n\
        theorem reverse (P : Nat -> Prop) (n : Nat) (h : P (left n)) : P (right n) := by simp [← bridge]; exact h\n\
        theorem forward (P : Nat -> Prop) (n : Nat) (h : P (right n)) : P (left n) := by simp [← bridge, bridge]; exact h"],
    );
}

#[test]
fn local_registrations_preserve_global_converse_masks_in_both_phases() {
    let base = checked(
        &engine(),
        &["axiom f : Nat → Nat\n\
        axiom backwards (n : Nat) : n = f n\n\
        axiom forwards (n : Nat) : f n = n"],
    )
    .engine;
    for (erasure, converse, local, explicit, reversed, post) in [
        (
            "attribute [simp ↓ ←] backwards",
            "attribute [simp] backwards",
            "attribute [local simp ↓ ←] backwards",
            "↓ ← backwards",
            false,
            true,
        ),
        (
            "attribute [simp] forwards",
            "attribute [simp ↓ ←] forwards",
            "attribute [local simp] forwards",
            "forwards",
            true,
            false,
        ),
    ] {
        let active = checked(&base, &[erasure]).engine;
        checked(&active, &["theorem active (n : Nat) : f n = n := by simp"]);
        let registered = checked(&active, &[converse]).engine;
        let rows = simp::read(registered.environment()).unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].reverse, reversed);
        assert_eq!(rows[0].post, post);
        // The converse masks the original erasure. Re-adding that erasure
        // locally removes the converse but cannot clear its existing mask.
        refused_with_tactic(
            &registered,
            &format!("{local}\ntheorem masked (n : Nat) : f n = n := by simp"),
            TacticError::SimplificationNoProgress,
        );
        // An explicit argument deliberately un-erases its origin. A local
        // attribute must not acquire that independent behavior.
        checked(
            &registered,
            &[&format!(
                "{local}\ntheorem explicit (n : Nat) : f n = n := by simp only [{explicit}]"
            )],
        );
        assert_eq!(simp::read(registered.environment()).unwrap(), rows);
    }
}

#[test]
fn local_reregistration_preserves_the_registered_tie_position() {
    let base = checked(
        &engine(),
        &["axiom choose : Nat → Nat → Nat\n\
        axiom first (a b : Nat) : choose a b = a\n\
        axiom second (a b : Nat) : choose a b = b"],
    )
    .engine;
    let proof = "theorem selected (a b : Nat) (P : Nat → Prop) (p : P a) : P (choose a b) := by simpa using p";
    for phase in ["", " ↓"] {
        checked(
            &base,
            &[&format!(
                "attribute [simp{phase}] first second\nattribute [local simp{phase}] first\n{proof}"
            )],
        );
        // Re-registering first cannot jump ahead of a distinct earlier rule.
        refused_with_tactic(
            &base,
            &format!(
                "attribute [simp{phase}] second first\nattribute [local simp{phase}] first\n{proof}"
            ),
            TacticError::NoMatchingAssumption,
        );
    }
}

#[test]
fn erasures_preserve_hypothesis_transport_backtracking_and_failure_atomicity() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    let before = simp::read(base.environment()).unwrap();
    let result = checked(
        &base,
        &[
            "theorem locations (P : Nat -> Prop) (n : Nat) (h : P (wrap n)) : P n := by simp [-unwrap, unwrap] at h; exact h\n\
        theorem fallback (n : Nat) : wrap n = n := by first | simp [-unwrap] | simp\n\
        theorem tryMissing (n : Nat) : wrap n = n := by\n  try simp [-unwrap]\n  simp",
        ],
    );
    assert_eq!(simp::read(result.engine.environment()).unwrap(), before);
    for source in [
        "theorem bad (n : Nat) : n = n := by simp [-missing]",
        "theorem bad (n : Nat) : n = n := by simp only [-missing]",
        "theorem bad (n : Nat) : (0 : Nat) = 1 := by simp [-unwrap]",
    ] {
        refused(&base, source);
    }
    assert_eq!(simp::read(base.environment()).unwrap(), before);
}

#[test]
fn exact_registered_names_cannot_be_captured_by_locals_or_namespaces() {
    let source = "namespace Lib\n\
        def wrap {A : Type} (x : A) : A := x\n\
        theorem unwrap {A : Type} (x : A) : wrap x = x := by rfl\n\
        attribute [simp] unwrap\nend Lib\n\
        namespace Client\n\
        theorem t (unwrap : Nat) (x : Nat) : Lib.wrap x = x := by simp\n\
        theorem qualified (Lib.unwrap : Nat) (x : Nat) : Lib.wrap x = x := by simp\n\
        end Client";
    checked(&engine(), &[source]);
    let base = checked(
        &engine(),
        &["def wrap (n : Nat) : Nat := n\nattribute [simp] wrap"],
    )
    .engine;
    checked(
        &base,
        &["theorem t (n : Nat) : wrap n = n := by let wrap : Nat := 0; simp"],
    );
}

#[test]
fn registered_rules_transport_hypotheses_and_combine_with_selected_proofs() {
    let base = checked(&engine(), &[WRAP, "attribute [simp] unwrap"]).engine;
    checked(
        &base,
        &[
            "theorem transport (P : Nat -> Prop) (x : Nat) (h : P (wrap x)) : P x := by simp at h; exact h\n\
        theorem selected (f : Nat -> Nat) (n : Nat) (h : f n = n) : wrap (f n) = n := by simp [h]",
        ],
    );
    let conditional = "theorem contract (f : Nat -> Nat) (x : Nat) (h : f x = x) : f (f x) = f x := by simp only [h]\n\
        attribute [simp] contract\n\
        theorem t (f : Nat -> Nat) (x : Nat) (h : f x = x) : f (f x) = x := by simp [h]";
    checked(&engine(), &[conditional]);
    refused(
        &base,
        "theorem fake (P : Nat -> Prop) (x : Nat) : P (wrap x) := by simp",
    );
}

#[test]
fn reverse_registration_and_priorities_are_retained_deterministically() {
    let base = checked(
        &engine(),
        &[
            WRAP,
            "theorem backwards {A : Type} (x : A) : x = wrap x := by rfl\n\
         attribute [simp <- 900] backwards\nattribute [simp 100] unwrap",
        ],
    );
    let rows = simp::read(base.engine.environment()).unwrap();
    assert_eq!(
        rows.iter()
            .map(|r| (r.priority, r.reverse))
            .collect::<Vec<_>>(),
        [(900, true), (100, false)]
    );
    checked(
        &base.engine,
        &["theorem t (n : Nat) : wrap (wrap n) = n := by simp"],
    );
    let newer = checked(&base.engine, &["attribute [simp 900] unwrap"]);
    let rows = simp::read(newer.engine.environment()).unwrap();
    assert_eq!(
        rows.iter()
            .map(|row| (row.declaration.clone(), row.priority, row.reverse))
            .collect::<Vec<_>>(),
        [
            (Name::from_components(["backwards"]), 900, true),
            (Name::from_components(["unwrap"]), 900, false),
        ],
    );
    let again = checked(&newer.engine, &["attribute [simp 900] unwrap"]);
    // The pin's Lean.Meta.addSimpTheorem calls ext.add on every registration;
    // ScopedEnvExtension.addEntryFn retains each global event for export.
    assert_ne!(newer.result_logical_root, again.result_logical_root);
    let journal = simp::export::journal_name();
    assert_eq!(
        again
            .engine
            .environment()
            .extension(&journal)
            .unwrap()
            .len(),
        newer
            .engine
            .environment()
            .extension(&journal)
            .unwrap()
            .len()
            + 1
    );
    let again_rows = simp::read(again.engine.environment()).unwrap();
    let selected = |rows: &[simp::SimpEntry]| {
        rows.iter()
            .map(|row| {
                (
                    row.declaration.clone(),
                    row.proof.clone(),
                    row.priority,
                    row.reverse,
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(selected(&again_rows), selected(&rows));
    // Re-registering an already active rule updates its priority/orientation in
    // place while preserving its initial discrimination slot (`869584b04`), and
    // still advances the underlying journal index by +1 for subsequent rules.
    assert_eq!(
        again_rows.iter().map(|row| row.order).collect::<Vec<_>>(),
        rows.iter().map(|row| row.order).collect::<Vec<_>>(),
    );
    let fresh_decl =
        "@[simp 900] theorem freshUnwrap.{u} {A : Sort u} (x : A) : wrap x = x := by rfl";
    let after_newer = checked(&newer.engine, &[fresh_decl]);
    let after_again = checked(&again.engine, &[fresh_decl]);
    let after_newer_rows = simp::read(after_newer.engine.environment()).unwrap();
    let after_again_rows = simp::read(after_again.engine.environment()).unwrap();
    for rows in [&after_newer_rows, &after_again_rows] {
        assert_eq!(
            rows.iter()
                .map(|row| (row.declaration.clone(), row.priority, row.reverse))
                .collect::<Vec<_>>(),
            [
                (Name::from_components(["backwards"]), 900, true),
                (Name::from_components(["unwrap"]), 900, false),
                (Name::from_components(["freshUnwrap"]), 900, false),
            ],
        );
    }
    assert_eq!(after_again_rows[2].order, after_newer_rows[2].order + 1);
    let same_predecessor = checked(&newer.engine, &["attribute [simp 900] unwrap"]);
    assert_eq!(
        again.result_logical_root,
        same_predecessor.result_logical_root
    );
    checked(
        &again.engine,
        &["theorem afterRepeat (n : Nat) : wrap (wrap n) = n := by simp"],
    );
}

#[test]
fn multi_name_registration_and_later_files_are_failure_atomic() {
    let base = checked(&engine(), &[WRAP]).engine;
    for source in [
        "attribute [simp] unwrap missing",
        "attribute [simp <-] wrap",
        "attribute [other] unwrap",
    ] {
        refused(&base, source);
        assert!(simp::read(base.environment()).unwrap().is_empty());
    }
    let root = base.logical_root(&KVMap::new());
    let result = base.check_source_files(
        &[
            b"attribute [simp] unwrap",
            b"theorem fake : 1 = 2 := by simp",
        ],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    );
    assert!(!matches!(result, Ok(Outcome::Complete(_))));
    assert_eq!(base.logical_root(&KVMap::new()), root);
    checked(
        &base,
        &[
            "attribute [simp] unwrap",
            "theorem recovered (n : Nat) : wrap n = n := by simp",
        ],
    );
}

#[test]
fn open_namespace_resolution_and_escaped_names_preserve_identity() {
    checked(
        &engine(),
        &["namespace A\ndef «wrap.x» (n : Nat) : Nat := n\n\
        theorem «unwrap.x» (n : Nat) : «wrap.x» n = n := by rfl\nend A\n\
        open A\nattribute [simp] «unwrap.x»\n\
        theorem t (n : Nat) : A.«wrap.x» n = n := by simp"],
    );
    refused(
        &engine(),
        "namespace A\ndef x := 1\nend A\nnamespace B\ndef x := 2\nend B\nopen A B\nattribute [simp] x",
    );
}

#[test]
fn malformed_default_registry_never_becomes_success_or_a_tactic_fallback() {
    use fln_env::extensions::{
        CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
    };
    let base = engine();
    let name = Name::from_components(["FrankenLean", "sourceSimp", "v1"]);
    let env = base
        .environment()
        .register_extension(ExtensionDescriptor {
            name: name.clone(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::FullJournal,
            provenance: PayloadProvenance::Understood,
        })
        .unwrap()
        .push_extension_entry(&name, b"invalid versioned journal".to_vec())
        .unwrap();
    let damaged = Engine::from_environment(env);
    for proof in ["simp", "simp []", "first | simp | rfl", "try simp; rfl"] {
        let source = format!("theorem bad (n : Nat) : n = n := by {proof}");
        let error = damaged
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert!(
            format!("{error:?}").contains("SimpSet(Malformed)"),
            "{error:?}"
        );
        assert_eq!(error.disposition(), ("internal-fault", false, 4));
    }
    checked(
        &damaged,
        &["theorem isolated (n : Nat) : n = n := by simp only []"],
    );
    assert!(simp::read(base.environment()).unwrap().is_empty());
}

#[test]
fn default_conditional_rules_do_not_invent_their_premises() {
    let base = checked(&engine(), &[WRAP,
        "theorem guarded (x : Nat) (h : x = 0) : wrap x = 0 := by simp only [wrap, h]\nattribute [simp] guarded",
    ]).engine;
    checked(
        &base,
        &["theorem t (x : Nat) (h : x = 0) : wrap x = 0 := by simp [h]"],
    );
    // A field of a local is a term, as the pin resolves it, never an unknown constant (the
    // pinned v4.32.0 accepts both, 2026-10-21).
    checked(
        &base,
        &[
            "theorem t1 (x : Nat) (h : x = 0 ∧ True) : wrap x = 0 := by simp [h.1]",
            "theorem t2 (x : Nat) (h : x = 0 ∧ True) : wrap x = 0 := by simp [h.left]",
        ],
    );
    refused(&base, "theorem bad (x : Nat) : wrap x = 0 := by simp");
    refused(
        &base,
        "theorem bad (x : Nat) (h : x = 0) : wrap x = 0 := by simp",
    );
}

#[test]
fn registry_resource_stops_are_nonanswers_not_successful_fallbacks() {
    use fln_env::extensions::{
        CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
    };
    let base = engine();
    let name = Name::from_components(["FrankenLean", "sourceSimp", "v1"]);
    let env = base
        .environment()
        .register_extension(ExtensionDescriptor {
            name: name.clone(),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::FullJournal,
            provenance: PayloadProvenance::Understood,
        })
        .unwrap()
        .push_extension_entry(&name, vec![0; 16385])
        .unwrap();
    let exhausted = Engine::from_environment(env);
    let source = "theorem bad (n : Nat) : n = n := by first | simp | rfl";
    let error = exhausted
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_err();
    assert_eq!(error.disposition(), ("resource", false, 3));
    checked(
        &exhausted,
        &["theorem explicit (n : Nat) : n = n := by simp only []"],
    );
}

/// The name remains available after the section closes. Automatic rewriting stops.
#[test]
fn inline_local_simp_stays_in_the_declaring_section() {
    let base = engine();
    checked(
        &base,
        &["@[local simp] theorem t : (0 : Nat) = 0 := by rfl"],
    );
    let result = checked(
        &base,
        &["axiom f : Nat → Nat
axiom f_id (n : Nat) : f n = n
section
@[local simp] theorem local_id (n : Nat) : f n = n := f_id n
example (n : Nat) : f (f n) = n := by simp
end"],
    );
    assert!(simp::read(result.engine.environment()).unwrap().is_empty());
    refused(&result.engine, "example (n : Nat) : f (f n) = n := by simp");
    checked(
        &result.engine,
        &["example (n : Nat) : f (f n) = n := by simp only [local_id]"],
    );
}

/// Attributes retained by the parser must have their checked meaning or be refused.
#[test]
fn attributes_the_elaborator_does_not_implement_are_refused_after_parsing() {
    let base = engine();
    for source in [
        "@[simp, inline] theorem t : (0 : Nat) = 0 := by rfl",
        "@[scoped simp] theorem t : (0 : Nat) = 0 := by rfl",
        "@[grind =] axiom t : (0 : Nat) = 0",
        "@[simp 4294967296] theorem t : (0 : Nat) = 0 := by rfl",
        "@[simp 0xff] theorem t : (0 : Nat) = 0 := by rfl",
        "@[simp] example : (0 : Nat) = 0 := by rfl",
    ] {
        assert!(
            fln_parse::parse_definition(source.as_bytes()).is_ok(),
            "the pin parses {source}"
        );
        refused(&base, source);
    }
    // `@[grind =]` is implemented on equational theorems (`39a275d69`, matching pinned
    // `lean` v4.36.0 exit 0); invalid targets like axioms stay refused above.
    checked(&base, &["@[grind =] theorem t : (0 : Nat) = 0 := by rfl"]);
    checked(&base, &["instance : OfNat Bool 7 := ⟨false⟩"]);
    // A default instance is now admitted through checked registration, including
    // when the same declaration also installs an ordinary instance.
    checked(
        &base,
        &[
            "@[default_instance] instance : OfNat Bool 7 := ⟨false⟩",
            "theorem defaultNumeral : (7 : Bool) = false := by rfl",
        ],
    );
    // The code generator hints are admitted, on a definition and on an instance. The pinned
    // `lean` v4.32.0 accepts `@[macro_inline] def x : Nat := 0` (exit 0, 2026-10-23), which this
    // test refused while `macro_inline` was unimplemented; it is recorded now.
    for source in [
        "@[macro_inline] def x : Nat := 0",
        "@[inline] def x : Nat := 0",
        "@[specialize] def x (f : Nat → Nat) : Nat := f 0",
        "@[inline] instance : OfNat Bool 7 := ⟨false⟩",
    ] {
        checked(&base, &[source]);
    }
    // The pinned `lean` v4.32.0 accepts `@[extern "lean_x"] def x : Nat := 0` as a headerless
    // file (exit 0, no diagnostics, 2026-10-25), which this test refused while source `extern`
    // was unregistered. It is admitted now, and its explicit entry is recorded.
    let result = checked(&base, &["@[extern \"lean_x\"] def x : Nat := 0"]);
    assert_eq!(
        fln_elab::externs::ExternTable::read(result.engine.environment())
            .unwrap()
            .get(&Name::from_components(["x"])),
        Some(
            [fln_elab::externs::ExternEntry::Standard {
                backend: Name::from_components(["all"]),
                symbol: "lean_x".into(),
            }]
            .as_slice()
        )
    );
    // `@[deprecated]` records its entry (`Lean/Linter/Deprecated.lean`): the pinned `lean`
    // accepts this declaration, warning that the attribute names neither a replacement nor a
    // message.
    let deprecated = checked(
        &base,
        &["@[deprecated (since := \"2026-01-01\")] def x : Nat := 0"],
    );
    let entries = fln_elab::deprecations::Deprecations::read(deprecated.engine.environment())
        .expect("a readable deprecation journal");
    let entry = entries
        .get(&Name::from_components(["x"]))
        .expect("the declaration is deprecated");
    assert_eq!(entry.since.as_deref(), Some("2026-01-01"));
    assert!(entry.new_name.is_none() && entry.text.is_none());
    // `@[deprecated ... +typeChanged]` / `(typeChanged := true)` and `@[deprecated_arg ...]`
    // (`Lean/Linter/Deprecated.lean`, `Lean/Elab/DeprecatedArg.lean`).
    checked(
        &base,
        &["def replacement (n : Nat) : Nat := n\n\
             @[deprecated replacement +typeChanged (since := \"2026-03-13\")] def old1 : Nat := 0\n\
             @[deprecated replacement (typeChanged := true) (since := \"2026-03-13\")] def old2 : Nat := 0\n\
             @[deprecated_arg s (since := \"2026-07-16\")] def kept1 (x : Nat) : Nat := x\n\
             @[deprecated_arg old new \"use new\" (since := \"2026-07-16\")] def kept2 (new : Nat) : Nat := new\n\
             @[deprecated_arg a1 b1 (since := \"2026-03-18\"), deprecated_arg a2 b2 (since := \"2026-03-18\")] def kept3 (b1 b2 : Nat) : Nat := b1"],
    );
    for invalid in [
        "@[deprecated_arg old new (since := \"2026-03-18\")] def bad (x : Nat) : Nat := x",
        "@[deprecated_arg old new (since := \"2026-03-18\")] def bad (old new : Nat) : Nat := old",
        "@[deprecated_arg old (since := \"2026-03-18\")] def bad (old : Nat) : Nat := old",
    ] {
        refused(&base, invalid);
    }
}

/// `default`, `low`, `mid` and `high` are the pin's priorities 1000, 100, 500 and 10000
/// (vendored `src/Init/Notation.lean`), alone or in parentheses.
#[test]
fn named_simp_priorities_register_their_values() {
    let base = engine();
    for (priority, value) in [
        ("default", 1000),
        ("low", 100),
        ("mid", 500),
        ("high", 10000),
        ("(high)", 10000),
        ("((7))", 7),
    ] {
        let result = checked(
            &base,
            &[&format!(
                "{WRAP}@[simp {priority}] theorem again.{{u}} {{A : Sort u}} (x : A) : wrap x = x := by rfl"
            )],
        );
        let rules = simp::read(result.engine.environment()).unwrap();
        let rule = rules
            .iter()
            .find(|rule| rule.declaration == Name::from_components(["again"]))
            .unwrap_or_else(|| panic!("{priority}: {rules:?}"));
        assert_eq!(rule.priority, value, "{priority}");
    }
}

#[test]
fn unrelated_registered_theorems_do_not_exhaust_simple_default_simp() {
    let mut source = String::from(
        "def wrap (n : Nat) : Nat := n\n\
         @[simp] theorem unwrap (n : Nat) : wrap n = n := by rfl\n",
    );
    for index in 0..34 {
        source.push_str(&format!(
            "@[simp] def unrelated_def_{index} (n : Nat) : Nat := n
"
        ));
    }
    for index in 0..4000 {
        source.push_str(&format!(
            "@[simp] theorem unrelated_{index} : True := True.intro
"
        ));
    }
    source.push_str(
        "theorem use_default (n : Nat) : wrap n = n := by simp
",
    );
    let result = checked(&engine(), &[&source]);
    assert_eq!(result.theorems, 4036);
    assert_eq!(simp::read(result.engine.environment()).unwrap().len(), 4069);
    for source in [
        "attribute [-simp] unwrap
theorem missing_rule (n : Nat) : wrap n = n := by simp",
        "theorem false_goal : (0 : Nat) = 1 := by simp",
    ] {
        let error = result
            .engine
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        let diagnostic = format!("{error}");
        assert!(
            diagnostic.contains("simp only made no progress")
                || diagnostic.contains("unsolved goals"),
            "{diagnostic}"
        );
    }
}

#[test]
fn default_rule_discrimination_preserves_occurrences_aliases_and_premises() {
    let base = checked(
        &engine(),
        &[concat!(
            "@[simp] theorem paired_truth : True ∧ True := And.intro True.intro True.intro\n",
            "abbrev TruthPair : Prop := True ∧ True\n",
            "def guarded_wrap (n : Nat) : Nat := n\n",
            "@[simp] theorem guarded_unwrap (n : Nat) (h : True ∧ True) : guarded_wrap n = n := by rfl\n",
        )],
    )
    .engine;
    // On the pin, simp? selects and_self for all four goals. A conjunction
    // theorem registers its components, so paired_truth alone cannot replace
    // this rule from Init.SimpLemmas in the source seed.
    let with_and_self = checked(
        &base,
        &["@[simp] theorem and_self (p : Prop) : (p ∧ p) = p :=\n  \
           propext (Iff.intro (fun h => And.left h) (fun h => And.intro h h))"],
    )
    .engine;
    checked(
        &with_and_self,
        &[concat!(
            "theorem fact_goal : True ∧ True := by simp\n",
            "theorem fact_occurrence : (True ∧ True) = True := by simp\n",
            "theorem fact_alias : TruthPair := by simp\n",
            "theorem fact_premise (n : Nat) : guarded_wrap n = n := by simp\n",
        )],
    );
    refused(
        &base,
        concat!(
            "attribute [-simp] paired_truth\n",
            "theorem missing_fact (n : Nat) : guarded_wrap n = n := by simp\n",
        ),
    );
}

#[test]
fn an_atomic_simp_fact_is_required_for_each_indexed_use() {
    let base = checked(
        &engine(),
        &[concat!(
            "inductive Ready : Prop where | make\n",
            "@[simp] theorem ready : Ready := Ready.make\n",
            "abbrev ReadyAlias : Prop := Ready\n",
            "def guarded (n : Nat) : Nat := n\n",
            "@[simp] theorem unlock (n : Nat) (h : Ready) : guarded n = n := by rfl\n",
        )],
    )
    .engine;
    let erased = checked(&base, &["attribute [-simp] ready"]).engine;
    for goal in [
        "theorem direct : Ready := by simp",
        "theorem occurrence : Ready = True := by simp",
        "theorem alias_goal : ReadyAlias := by simp",
        "theorem premise (n : Nat) : guarded n = n := by simp",
    ] {
        checked(&base, &[goal]);
        refused_with_tactic(&erased, goal, TacticError::SimplificationNoProgress);
    }
}

// The axiomatic head cannot disappear by definitional reduction. Every positive
// control below needs the selected theorem and ordinary kernel-checked transport.
const NAMED_SIMP_RULE: &str = "axiom mystery : Nat → Nat\n\
    axiom law (n : Nat) : mystery n = n\n\
    @[method_specs_simp] theorem unwrap (n : Nat) : mystery n = n := law n\n";

#[test]
fn named_simp_sets_drive_checked_proofs_with_pinned_selection_semantics() {
    use std::path::PathBuf;
    use std::process::Command;

    // resolveSimpIdTheorem?/elabSimpArgs in Lean/Elab/Tactic/Simp.lean:
    // term lookup precedes extensions; extensions append separate theorem sets.
    // rewritePost in Lean/Meta/Tactic/Simp/Rewrite.lean tries those sets in order.
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let lib = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from)?;
            Some(lib.parent()?.parent()?.join("bin/lean"))
        })
        .filter(|path| path.is_file());
    assert!(
        reference.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference is required for named simp selection controls",
    );
    if let Some(binary) = &reference {
        let output = Command::new(binary).arg("--githash").output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap().trim(),
            fln::OLEAN_PIN_COMMIT,
        );
    } else {
        eprintln!("SKIP: pinned Reference absent; native named simp controls still run");
    }
    let root = fln_core::scratch::ScratchRoot::suite("named-simp").unwrap();
    let both_rules = "axiom mystery : Nat → Nat\n\
        axiom law (n : Nat) : mystery n = n\n\
        @[simp, method_specs_simp] theorem unwrap (n : Nat) : mystery n = n := law n\n";
    let group_rules = "axiom mystery : Nat → Nat\n\
        axiom other : Nat → Nat\n\
        axiom to_other (n : Nat) : mystery n = other n\n\
        axiom to_self (n : Nat) : mystery n = n\n\
        @[simp 1] theorem base_rule (n : Nat) : mystery n = other n := to_other n\n\
        @[method_specs_simp 100] theorem named_low (n : Nat) : mystery n = other n := to_other n\n\
        @[method_specs_simp 2000] theorem named_high (n : Nat) : mystery n = n := to_self n\n";
    let pre_rule = "axiom mystery : Nat → Nat\n\
        axiom law (n : Nat) : mystery n = n\n\
        @[method_specs_simp ↓] theorem unwrap (n : Nat) : mystery n = n := law n\n";
    let origin_rules = "axiom mystery : Nat → Nat\n\
        axiom other : Nat → Nat\n\
        axiom law (n : Nat) : mystery n = other n\n\
        theorem rule (n : Nat) : mystery n = other n := law n\n";
    let local_rule = "axiom mystery : Nat → Nat\n\
        axiom law (n : Nat) : mystery n = n\n\
        theorem unwrap (n : Nat) : mystery n = n := law n\n";
    let local_declaration = "axiom mystery : Nat → Nat\n\
        axiom law (n : Nat) : mystery n = n\n\
        section\n\
        @[local method_specs_simp] theorem unwrap (n : Nat) : mystery n = n := law n\n";
    let base = engine();
    let original = base.logical_root(&KVMap::new());
    // Named pre and post theorem trees preserve their registered phase.
    for (label, source, native_code, pin_accepts) in [
        (
            "selected",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "ordinary_simp",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp [method_specs_simp]\n"),
            0, true,
        ),
        (
            "dual_attribute_default",
            format!("{both_rules}theorem use (n : Nat) : mystery (mystery n) = n := by simp\n"),
            0, true,
        ),
        (
            "dual_attribute_named",
            format!("{both_rules}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "simpa",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simpa only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "hypothesis",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) (h : mystery (mystery n) = 0) : n = 0 := by\n  simp only [method_specs_simp] at h\n  exact h\n"),
            0, true,
        ),
        (
            "unselected",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp\n"),
            1, false,
        ),
        (
            "empty_only",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp only []\n"),
            1, false,
        ),
        (
            "local_shadow",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) (method_specs_simp : 0 = 0) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            1, false,
        ),
        (
            "global_shadow",
            format!("{NAMED_SIMP_RULE}namespace Shadow\naxiom method_specs_simp : 0 = 0\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\nend Shadow\n"),
            1, false,
        ),
        (
            "parenthesized_set",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [(method_specs_simp)]\n"),
            1, false,
        ),
        (
            "selection_modifiers",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [↓ ← method_specs_simp]\n"),
            1, false,
        ),
        (
            "selection_phase",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [↓ method_specs_simp]\n"),
            0, true,
        ),
        (
            "reverse_extension_backtracks",
            format!("{NAMED_SIMP_RULE}theorem use (n : Nat) : mystery n = n := by first | simp only [← method_specs_simp] | exact law n\n"),
            0, true,
        ),
        (
            "reverse_simproc",
            "theorem use : 1 + 2 = 3 := by simp only [← Nat.reduceAdd]\n".to_owned(),
            1, false,
        ),
        (
            "reverse_conditional_simproc",
            "theorem use : (if True then 1 else 0) = 1 := by simp only [← reduceIte]\n".to_owned(),
            1, false,
        ),
        (
            "registered_reverse",
            "axiom mystery : Nat → Nat\naxiom law (n : Nat) : n = mystery n\n@[method_specs_simp ← 701] theorem unwrap (n : Nat) : n = mystery n := law n\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n".to_owned(),
            0, true,
        ),
        (
            "namespace_rule",
            "axiom mystery : Nat → Nat\naxiom law (n : Nat) : mystery n = n\nnamespace Rules\n@[method_specs_simp] theorem unwrap (n : Nat) : mystery n = n := law n\nend Rules\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n".to_owned(),
            0, true,
        ),
        (
            "local_rules_inside_sections",
            format!("{local_declaration}theorem inline_use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\nend\nsection\nattribute [local method_specs_simp] unwrap\ntheorem standalone_use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\nend\n"),
            0, true,
        ),
        (
            "local_declaration_ends",
            format!("{local_declaration}end\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            1, false,
        ),
        (
            "local_attribute_ends",
            format!("{local_rule}section\nattribute [local method_specs_simp] unwrap\nend\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            1, false,
        ),
        (
            "local_erasure_hides_global_rule",
            format!("{NAMED_SIMP_RULE}section\nattribute [-method_specs_simp] unwrap\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\nend\n"),
            1, false,
        ),
        (
            "local_erasure_restores_global_rule",
            format!("{NAMED_SIMP_RULE}section\nattribute [-method_specs_simp] unwrap\nend\ntheorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "default_group_before_priority",
            format!("{group_rules}theorem use (n : Nat) : mystery (mystery n) = other (other n) := by simp [method_specs_simp]\n"),
            0, true,
        ),
        (
            "simple_quantified_initial_group_precedence",
            format!("{group_rules}theorem use (n : Nat) : mystery n = n := by simp [method_specs_simp]\n"),
            1, false,
        ),
        (
            "simple_nullary_initial_group_precedence",
            "axiom mystery : Nat\naxiom other : Nat\naxiom to_other : mystery = other\naxiom to_zero : mystery = 0\n@[simp 1] theorem base_rule : mystery = other := to_other\n@[method_specs_simp 2000] theorem named_high : mystery = 0 := to_zero\ntheorem selected : mystery = 0 := by simp only [method_specs_simp]\ntheorem use : mystery = 0 := by simp [method_specs_simp]\n".to_owned(),
            1, false,
        ),
        (
            "explicit_group_before_priority",
            format!("{group_rules}theorem use (n : Nat) : mystery (mystery n) = other (other n) := by simp only [method_specs_simp, base_rule]\n"),
            0, true,
        ),
        (
            "priority_inside_named_group",
            format!("{group_rules}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "erase_initial_entry",
            format!("{group_rules}theorem use (n : Nat) : mystery (mystery n) = n := by simp [method_specs_simp, -base_rule]\n"),
            0, true,
        ),
        (
            "erasure_keeps_extension",
            format!("{group_rules}theorem use (n : Nat) : mystery (mystery n) = n := by simp only [method_specs_simp, named_high, -named_high]\n"),
            0, true,
        ),
        (
            "pre_rule_is_selected",
            format!("{pre_rule}theorem use (n : Nat) : mystery n = n := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "inverse_suppresses_stale_pre",
            format!("{origin_rules}attribute [method_specs_simp ↓] rule\nattribute [method_specs_simp ↑ ←] rule\ntheorem use (n : Nat) : other (other n) = mystery (mystery n) := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "reregistration_keeps_origin_masks",
            format!("{origin_rules}attribute [method_specs_simp] rule\nattribute [method_specs_simp ←] rule\nattribute [method_specs_simp] rule\ntheorem use (n : Nat) : mystery (mystery n) = other (other n) := by simp only [method_specs_simp]\n"),
            1, false,
        ),
        (
            "erase_before_first_registration",
            format!("{origin_rules}attribute [-method_specs_simp] rule\nattribute [method_specs_simp] rule\ntheorem use (n : Nat) : mystery (mystery n) = other (other n) := by simp only [method_specs_simp]\n"),
            0, true,
        ),
        (
            "pre_rule_in_first_alternative",
            format!("{pre_rule}theorem use (n : Nat) : mystery n = n := by first | simp only [method_specs_simp] | exact law n\n"),
            0, true,
        ),
    ] {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        if native_code == 0 {
            result
                .unwrap_or_else(|error| panic!("{label}\n{source}\n{error:?}"))
                .into_complete()
                .expect("both native checkers finish the named-set proof");
        } else {
            let error = result.expect_err("unselected or erased rules must refuse");
            assert_eq!(error.disposition().2, native_code, "{label}\n{source}\n{error:?}");
        }
        assert_eq!(base.logical_root(&KVMap::new()), original, "{label}");
        if let Some(binary) = &reference {
            let path = root.join(format!("{label}.lean"));
            std::fs::write(&path, &source).unwrap();
            let output = Command::new(binary)
                .arg("-j1")
                .arg(&path)
                .env_remove("LEAN_PATH")
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(if pin_accepts { 0 } else { 1 }),
                "{label}\n{source}\n{output:?}",
            );
        }
    }
}
