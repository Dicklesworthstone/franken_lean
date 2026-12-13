//! Real pinned grind programs, admitted natively through both checker seats.
#![forbid(unsafe_code)]
use fln::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use fln::{
    Budget, Engine, EngineAdmissionLimits, KVMap, Name, OleanCheckLimits, OleanDecodeLimits,
    OleanModuleInput, Outcome, SourceCheckLimits, olean_module_imports,
};
use fln_core::outcome::InconclusiveCause;
use fln_elab::NatDefinitionElabError;
use fln_elab::arithmetic::{
    ArithmeticProvider, LinearConstraint, OmegaCertificate, OmegaInconclusive, OmegaLimits,
    OmegaOutcome, OmegaResource,
};
use fln_elab::source::{SourceInferenceError, scope::SourceScope};
use std::{collections::BTreeSet, path::Path, process::Command};

#[path = "source_grind/definitions.rs"]
mod definitions;
#[path = "source_grind/existentials.rs"]
mod existentials;
#[path = "source_grind/modifiers.rs"]
mod modifiers;
#[path = "source_grind/patterns.rs"]
mod patterns;

const STACK: usize = 128 * 1024 * 1024;
const ROOTS: &[&str] = &[
    "Init.Grind.Tactics",
    "Init.Grind.Lemmas",
    "Init.Grind.ToInt",
    "Init.Grind.Norm",
    "Init.Grind.Cases",
    "Init.Grind.Order",
    "Init.Data.Int.OfNat",
    "Init.Data.Ord.Basic",
];
const HEADER: &str = "prelude\nimport Init.Grind.Tactics\nimport Init.Grind.Lemmas\nimport Init.Grind.ToInt\nimport Init.Grind.Norm\nimport Init.Grind.Cases\nimport Init.Grind.Order\nimport Init.Data.Int.OfNat\nimport Init.Data.Ord.Basic\n";
fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)))
}
fn record_failure(failures: &mut Vec<String>, label: &str, detail: String) {
    eprintln!(
        "grind: failure {label}: {}",
        detail.chars().take(1800).collect::<String>()
    );
    failures.push(label.to_owned());
}
fn base_with_roots(library: &Path, modules: &[&str], threads: usize) -> Engine {
    import_roots(library, modules, threads).engine
}

fn import_roots(library: &Path, modules: &[&str], threads: usize) -> SourceOleanImport {
    let roots: Vec<_> = modules.iter().map(|text| name(text)).collect();
    let mut pending = roots.clone();
    let mut seen = BTreeSet::new();
    let mut names = Vec::new();
    let mut parts = Vec::new();
    while let Some(module) = pending.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        let path = module
            .to_display_string()
            .split('.')
            .fold(library.to_path_buf(), |path, part| path.join(part))
            .with_extension("olean");
        let exported = std::fs::read(&path).unwrap();
        pending.extend(
            olean_module_imports(&exported, OleanDecodeLimits::new(exported.len())).unwrap(),
        );
        parts.push([
            exported,
            std::fs::read(path.with_extension("olean.server")).unwrap(),
            std::fs::read(path.with_extension("olean.private")).unwrap(),
        ]);
        names.push(module);
    }
    // Artifact volume is independent of the kernel's stack allowance. Charge
    // the complete real import closure, including server/private companions.
    let artifact_bytes = parts.iter().flatten().map(Vec::len).sum();
    let inputs: Vec<_> = names
        .iter()
        .zip(&parts)
        .map(|(name, [artifact, server, private])| OleanModuleInput {
            name,
            artifact,
            server_artifact: Some(server),
            private_artifact: Some(private),
        })
        .collect();
    let mut import_limits = SourceOleanImportLimits::new(OleanCheckLimits::new(
        artifact_bytes,
        limits().admission.kernel,
    ));
    // Captured extension graphs have their own encoding and can exceed the
    // underlying object-file bytes; keep this allowance independent as well.
    import_limits.max_capture_bytes = 1024 * 1024 * 1024;
    import_limits.jobs.threads = std::num::NonZeroUsize::new(threads).unwrap();
    import_limits.jobs.worker_stack_bytes = STACK;
    import_limits.read_jobs = import_limits.jobs;
    eprintln!(
        "grind: importing {} modules, {artifact_bytes} artifact bytes, {} capture-byte allowance",
        inputs.len(),
        import_limits.max_capture_bytes,
    );
    let imported = Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(&inputs, &roots, &KVMap::new(), import_limits)
        .unwrap_or_else(|error| panic!("grind import: {error:?}"));
    let imported = match imported {
        Outcome::Complete(imported) => imported,
        Outcome::Inconclusive(reason) => panic!("grind import inconclusive: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("grind import internal fault: {fault:?}"),
    };
    assert_eq!(imported.checked.modules.len(), inputs.len());
    eprintln!(
        "grind: import complete ({} modules, {} registered patterns)",
        imported.checked.modules.len(),
        fln_elab::grind_patterns::read(imported.engine.environment())
            .unwrap()
            .len()
    );
    imported
}

fn assert_grind_references(imported: SourceOleanImport, compiler: &Path, directory: &Path) {
    use fln::source_check::inspect::SourceIleanLimits;
    use fln::source_check::modules::{
        SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleSession,
    };
    use fln::{IleanBudget, IleanRefIdent, SourceModuleInput};

    let source = format!(
        "{HEADER}{}",
        r#"theorem chosen : True := True.intro
theorem tried (P : Prop) : P ∨ True := by
  first | (apply Or.inl; grind only [(chosen)]) | (apply Or.inr; exact True.intro)
theorem direct (P : Prop) : P ∨ True := by
  first | (apply Or.inl; grind only [chosen]) | (apply Or.inr; exact True.intro)
theorem used : True := by grind only [chosen]
theorem usedTerm : True := by grind only [(chosen)]
theorem nested : True := by grind only [((chosen))]
theorem bare : True := by exact (chosen)
theorem useFunction : True := by grind only [funCC Nat.succ]
"#
    );
    std::fs::write(directory.join("GrindRefs.lean"), &source).unwrap();
    let result = Command::new(compiler)
        .current_dir(directory)
        .args(["-j1", "-i", "GrindRefs.ilean", "GrindRefs.lean"])
        .output()
        .unwrap();
    assert!(result.status.success(), "grind .ilean oracle: {result:?}");
    let oracle = fln::decode_ilean(
        &std::fs::read(directory.join("GrindRefs.ilean")).unwrap(),
        IleanBudget::default(),
    )
    .unwrap();
    let mut session = SourceModuleSession::from_lean_imports(
        imported,
        KVMap::new(),
        SourceModuleCheckLimits::new(limits()),
        SourceModuleCacheLimits::default(),
    );
    let module = name("GrindRefs");
    let inputs = [SourceModuleInput {
        name: &module,
        source: source.as_bytes(),
    }];
    let actual = session
        .ilean(&inputs, &module, SourceIleanLimits::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let key = IleanRefIdent::Const {
        module: "GrindRefs".into(),
        name: "chosen".into(),
    };
    let usages = &actual.references[&key].usages;
    assert_eq!(
        usages
            .iter()
            .map(|u| u.parent_decl.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "tried", "tried", "direct", "used", "usedTerm", "usedTerm", "nested", "nested",
            "nested", "bare", "bare"
        ]
    );
    assert_eq!(
        actual, oracle,
        "visited grind parameters must keep their original ranges"
    );
}

const ACCEPT: &[(&str, &str)] = &[
    (
        "constructor_injection",
        "example (a b : Nat) (h : Nat.succ a = Nat.succ b) : a = b := by grind",
    ),
    (
        "product_injection",
        "example (a b c d : Nat) (h : (a, b) = (c, d)) : a = c ∧ b = d := by grind",
    ),
    (
        "constructor_clash",
        "example (h : true = false) : False := by grind",
    ),
    (
        "nested",
        "example (f g : Nat → Nat) (a b c : Nat) (h : a = b) (h' : b = c) : f (g a) = f (g c) := by grind",
    ),
    (
        "function_and_argument",
        "example (f g : Nat → Nat) (a b : Nat) (hf : f = g) (ha : a = b) : f a = g b := by grind",
    ),
    (
        "curried",
        "example (f : Nat → Nat → Nat) (a b c d : Nat) (h : a = b) (h' : c = d) : f a c = f b d := by grind",
    ),
    (
        "local_partial",
        "example (f g : Nat → Nat → Nat) (a b c : Nat) (h : f a = g b) : f a c = g b c := by grind",
    ),
    (
        "predicate",
        "example (P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P a) : P b := by grind",
    ),
    (
        "disequality",
        "example (f : Nat → Nat) (a b : Nat) (h : a = b) (hn : f a ≠ f b) : False := by grind",
    ),
    (
        "implications",
        "example (P Q R : Prop) (h : P) (h' : P → Q) (h'' : Q → R) : R := by grind",
    ),
    (
        "equation_premise",
        "example (a b c : Nat) (P : Prop) (h : a = b) (h' : b = c) (hp : a = c → P) : P := by grind",
    ),
    (
        "derived_equation",
        "example (P : Prop) (a b : Nat) (f : Nat → Nat) (h : P) (h' : P → a = b) : f a = f b := by grind",
    ),
    (
        "conjunction",
        "example (P Q R : Prop) (h : P ∧ Q) (h' : Q → R) : R ∧ P := by grind",
    ),
    (
        "disjunction_refutation",
        "example (P Q : Prop) (h : P ∨ Q) (hn : ¬ P) : Q := by grind",
    ),
    (
        "disjunction_construction",
        "example (P Q : Prop) (h : Q) : P ∨ Q := by grind only []",
    ),
    (
        "iff",
        "example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by grind",
    ),
    (
        "proposition_equality",
        "example (P Q : Prop) (h : P = Q) (hp : P) : Q := by grind",
    ),
    (
        "forall_goal",
        "example : ∀ (a b : Nat), a = b → b = a := by grind",
    ),
    (
        "existential_elimination",
        "example (P : Nat → Prop) (Q : Prop) (h : ∃ x, P x) (step : ∀ x, P x → Q) : Q := by grind only []",
    ),
    (
        "nested_existential_elimination",
        "example (R : Nat → Nat → Prop) (Q : Prop) (h : ∃ x y, R x y) (step : ∀ x y, R x y → Q) : Q := by grind",
    ),
    (
        "existential_conjunction_and_equality",
        "example (f : Nat → Nat) (n m : Nat) (h : ∃ x, x = n ∧ f x = m) : f n = m := by grind",
    ),
    (
        "existential_arithmetic",
        "example (n : Nat) (h : ∃ x, n < x ∧ x ≤ n) : False := by grind",
    ),
    (
        "existential_from_implication",
        "example (P : Nat → Prop) (Q R : Prop) (hq : Q) (step : Q → ∃ x, P x) (finish : ∀ x, P x → R) : R := by grind",
    ),
    (
        "existential_after_disjunction_split",
        "example (P : Nat → Prop) (Q R : Prop) (h : (∃ x, P x) ∨ Q) (hp : ∀ x, P x → R) (hq : Q → R) : R := by grind",
    ),
    (
        "existential_polymorphic_domain",
        "universe u\nexample {α : Sort u} (P : α → Prop) (Q : Prop) (h : ∃ x, P x) (step : ∀ x, P x → Q) : Q := by grind",
    ),
    (
        "existential_dependent_witness",
        "example (A : Nat → Type) (P : ∀ n, A n → Prop) (Q : Prop) (h : ∃ n, ∃ x : A n, P n x) (step : ∀ n (x : A n), P n x → Q) : Q := by grind",
    ),
    (
        "negated_existential",
        "example (P : Nat → Prop) (a : Nat) (h : ¬ ∃ x, P x) (ha : P a) : False := by grind",
    ),
    (
        "existential_goal",
        "example (P : Nat → Prop) (a : Nat) (h : P a) : ∃ x, P x := by grind",
    ),
    (
        "existential_witness_transport",
        "example (P Q : Nat → Prop) (h : ∃ x, P x) (step : ∀ x, P x → Q x) : ∃ x, Q x := by grind",
    ),
    (
        "existential_nested_goal",
        "example (R : Nat → Nat → Prop) (a b : Nat) (h : R a b) : ∃ x y, R x y := by grind",
    ),
    (
        "existential_dependent_goal",
        "example (A : Nat → Type) (P : ∀ n, A n → Prop) (n : Nat) (x : A n) (h : P n x) : ∃ n, ∃ y : A n, P n y := by grind",
    ),
    (
        "negative_goal",
        "example (P Q : Prop) (h : P → Q) (hn : ¬ Q) : ¬ P := by grind",
    ),
    (
        "sort_polymorphic",
        "universe u\nexample {α : Sort u} (a b c : α) (h : a = b) (h' : b = c) : c = a := by grind",
    ),
    (
        "dependent_function",
        "example {α : Type} {β : α → Type} (f g : (a : α) → β a) (a : α) (h : f = g) : f a = g a := by grind",
    ),
    (
        "reducible_alias",
        "abbrev ident (n : Nat) := n\nexample (a b : Nat) (h : a = b) : ident a = b := by grind",
    ),
    (
        "truth",
        "example (P : Prop) (h : P) : P = True := by grind\nexample (P : Prop) (h : False) : P := by grind\nexample (P : Prop) : P → P := by grind",
    ),
    (
        "constant_spine",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nexample (a b c : Nat) (h : a = b) : fixed a c = fixed b c := by grind",
    ),
    (
        "disjunction_cases",
        "example (P Q R : Prop) (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by grind",
    ),
    (
        "classical",
        "example (P : Prop) : P ∨ ¬ P := by grind\nexample (P : Prop) (h : ¬¬P) : P := by grind",
    ),
    (
        "universal_equality",
        "example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = x) : f (f a) = a := by grind",
    ),
    (
        "universal_implication",
        "example (P Q : Nat → Prop) (a : Nat) (h : ∀ x, P x → Q x) (ha : P a) : Q a := by grind",
    ),
    (
        "ematch_nested_equality",
        "example (f g : Nat → Nat) (a b : Nat) (h : ∀ x, f (g x) = x) (hab : g a = b) : f b = a := by grind",
    ),
    (
        "ematch_multi_pattern",
        "example (R : Nat → Nat → Prop) (a b c : Nat) (ht : ∀ x y z, R x y → R y z → R x z) (hab : R a b) (hbc : R b c) : R a c := by grind",
    ),
    (
        "ematch_repeated_variable",
        "example (R : Nat → Nat → Prop) (P : Nat → Prop) (a b : Nat) (h : ∀ x, R x x → P x) (hab : a = b) (hr : R a b) : P b := by grind",
    ),
    (
        "quantifier_after_premise",
        "example (P Q : Nat → Prop) (a b : Nat) (h : ∀ x, P x → ∀ y, Q y) (ha : P a) : Q b := by grind",
    ),
    (
        "ematch_chain",
        "example (P Q R : Nat → Prop) (a : Nat) (hpq : ∀ x, P x → Q x) (hqr : ∀ x, Q x → R x) (ha : P a) : R a := by grind",
    ),
    (
        "quantified_dependent_domains",
        "example (A : Nat → Type) (f : ∀ n, A n → Nat) (n : Nat) (x : A n) (h : ∀ i (y : A i), f i y = i) : f n x = n := by grind",
    ),
    (
        "explicit_theorem",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\nexample (a : Nat) : stamp (stamp a) = a := by grind only [stamp_eq]",
    ),
    (
        "explicit_pattern_direction",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\nexample (a : Nat) : stamp a = a := by grind [= stamp_eq]",
    ),
    (
        "polymorphic_theorem",
        "universe u\nopaque marker {α : Type u} (x : α) : α := x\naxiom marker_eq {α : Type u} (x : α) : marker x = x\nexample (a : Nat) : marker (marker a) = a := by grind [marker_eq]\nexample {α : Type u} (a : α) : marker a = a := by grind only [marker_eq]",
    ),
    (
        "independent_theorem_universes",
        "universe u v\nopaque mark (α : Type u) (β : Type v) (a : α) (_ : β) : α := a\naxiom mark_eq (α : Type u) (β : Type v) (a : α) (b : β) : mark α β a b = a\nexample (a : Nat) (b : Bool) : mark Nat Bool a b = a := by grind [mark_eq]\nexample {α : Type u} {β : Type v} (a : α) : mark α (Type v) a β = a := by grind only [mark_eq]",
    ),
    (
        "explicit_proof_term",
        "axiom promise : False\nexample : False := by grind only [(promise)]",
    ),
    (
        "explicit_declaration_without_pattern",
        "axiom promise : False\nexample : False := by grind only [promise]",
    ),
    (
        "bare_name_prefers_a_global_to_a_local",
        "axiom selectedGlobal : False\nexample (selectedGlobal : True) : False := by grind only [selectedGlobal]",
    ),
    (
        "parenthesized_local_proof",
        "example (P : Prop) (h : P) : P := by grind only [(h)]",
    ),
    (
        "bad_parameters_are_recoverable_before_search",
        "example (P : Prop) (h : P) : P := by\n  try grind [h]\n  try grind only [= (h)]\n  try grind only [usr (h)]\n  try grind only [(1 : Nat)]\n  exact h",
    ),
    (
        "invalid_directions_restore_the_goal",
        "opaque stamp : Nat → Nat := fun x => x\naxiom equal (x y : Nat) : stamp x = stamp y\nexample (a : Nat) : a = a := by\n  try grind only [= equal]\n  try grind only [=_ equal]\n  try grind only [→ equal]\n  rfl",
    ),
    (
        "nullary_theorem_and_constructor_facts",
        "axiom Flag : Prop\naxiom flag : Flag\ntheorem witnessFlag : Flag := flag\nexample : Flag := by grind [witnessFlag]\ninductive Done : Prop where\n  | ok\nexample : Done := by grind only [Done.ok]",
    ),
    (
        "ground_predicate_directions",
        "opaque d : Nat := 1\nopaque R : Nat → Prop := fun _ => False\naxiom rd : R d\nexample : R d := by grind only [. rd]\nexample : R d := by grind only [← rd]",
    ),
    (
        "ground_equation_directions",
        "opaque d : Nat := 1\nopaque e : Nat := 0\naxiom de : d = e\nexample : d = e := by grind only [= de]\nexample : d = e := by grind only [=_ de]\nexample : d = e := by grind only [_=_ de]",
    ),
    (
        "ground_modifier_checks_precede_success",
        "opaque d : Nat := 1\nopaque R : Nat → Prop := fun _ => False\naxiom rd : R d\nexample : True := by\n  try grind only [= rd]\n  try grind only [→ rd]\n  exact True.intro",
    ),
    (
        "ground_parameter_activates_without_an_observed_application",
        "opaque P : Nat → Prop := fun _ => True\nopaque a : Nat := 0\naxiom pa : P a\naxiom bad (x : Nat) : P x → False\nexample : False := by grind only [pa, → bad]",
    ),
    (
        "ground_parameter_feeds_congruence",
        "opaque P : Nat → Prop := fun _ => True\nopaque a : Nat := 0\nopaque b : Nat := 1\naxiom pa : P a\naxiom ab : a = b\nexample : P b := by grind only [pa, ab]",
    ),
    (
        "invalid_global_parameters_restore_the_goal",
        "opaque P : Nat → Prop := fun _ => True\nopaque Q : Nat → Prop := fun _ => True\naxiom pq (x : Nat) : P x → Q x\ndef proof : True := True.intro\nexample : True := by\n  try grind only [P]\n  try grind only [proof]\n  try grind only [= pq]\n  exact True.intro",
    ),
    (
        "only_keeps_unselected_definitions_folded",
        "def token : Nat := 137\ndef mark (a : Nat) := a\nexample : token = 137 := by\n  try grind only\n  rfl\nexample : mark 137 = 137 := by\n  try grind only\n  rfl\nexample : token = 137 := by grind only [token]\nexample : mark 137 = 137 := by grind only [mark]",
    ),
    (
        "failed_local_only_search_restores_the_goal",
        "example (P Q : Prop) (h : P) : Q ∨ P := by\n  first | (apply Or.inl; grind only) | (apply Or.inr; exact h)",
    ),
    (
        "failed_proposition_rolls_back_before_the_next_branch",
        "example (P Q : Prop) (h : P) : Q ∨ P := by\n  first | (apply Or.inl; grind) | (apply Or.inr; exact h)",
    ),
    (
        "failed_existential_rolls_back_before_the_next_branch",
        "example (P : Nat → Prop) (a : Nat) (h : ∃ x, P x) : P a ∨ (∃ x, P x) := by\n  first | (apply Or.inl; grind) | (apply Or.inr; exact h)",
    ),
    (
        "failed_arithmetic_rolls_back_before_the_next_branch",
        "example (n : Nat) (h : n ≤ 3) : n < 3 ∨ n ≤ 3 := by\n  first | (apply Or.inl; grind) | (apply Or.inr; exact h)",
    ),
    (
        "arithmetic_identity",
        "example (a : Nat) : a + 0 = a := by grind only []",
    ),
    (
        "arithmetic_nat_chain",
        "example (i j k : Nat) (h : i + 3 ≤ j) (h' : j + 4 ≤ k) : i + 7 ≤ k := by grind",
    ),
    (
        "arithmetic_integer_rounding",
        "example (x : Int) (h : 2 * x ≤ 3) (h' : 2 ≤ x) : False := by grind",
    ),
    (
        "arithmetic_negative_integer",
        "example (x : Int) (h : 2 * x ≤ -1) : x ≤ -1 := by grind",
    ),
    (
        "arithmetic_antisymmetry",
        "example (x y : Int) (h : x ≤ y) (h' : y ≤ x) : x = y := by grind",
    ),
    (
        "arithmetic_nat_nonnegative",
        "example (n : Nat) : 0 ≤ n := by grind",
    ),
    (
        "arithmetic_negated_bound",
        "example (n : Nat) (h : ¬ n ≤ 3) : 4 ≤ n := by grind",
    ),
    (
        "arithmetic_implication_premise",
        "example (P : Prop) (n : Nat) (h : n ≤ 3) (step : n < 5 → P) : P := by grind",
    ),
    (
        "arithmetic_quantified_consequence",
        "example (P : Nat → Prop) (a : Nat) (h : ∀ x, P x → x ≤ 3) (ha : P a) : a < 5 := by grind",
    ),
    (
        "arithmetic_propositional_branches",
        "example (n : Nat) (h : n ≤ 3 ∨ 7 ≤ n) : n ≠ 5 := by grind",
    ),
    (
        "arithmetic_mixed_domains",
        "example (n : Nat) (z : Int) (h : (n : Int) + 2 ≤ z) (hz : z < 0) : False := by grind",
    ),
    (
        "arithmetic_congruence_arguments",
        "example (f : Nat → Nat) (n : Nat) : f (n + 1) = f (1 + n) := by grind",
    ),
    (
        "arithmetic_congruence_bounds",
        "example (f : Int → Nat) (x y : Int) (h : x ≤ y) (h' : y ≤ x) : f x = f y := by grind",
    ),
    (
        "arithmetic_nested_congruence",
        "example (f g : Nat → Nat) (n : Nat) : f (g (n + 1)) = f (g (1 + n)) := by grind",
    ),
    (
        "arithmetic_predicate_congruence",
        "example (P : Nat → Prop) (n : Nat) (h : P (n + 1)) : P (1 + n) := by grind",
    ),
    (
        "arithmetic_nested_predicate_congruence",
        "example (P : Bool → Prop) (f : Nat → Bool) (n : Nat) (h : P (f (n + 1))) : P (f (1 + n)) := by grind",
    ),
    (
        "arithmetic_equal_predicate_congruence",
        "example (P Q : Nat → Prop) (n : Nat) (hPQ : P = Q) (h : P (n + 1)) : Q (1 + n) := by grind",
    ),
    (
        "arithmetic_predicate_bound_congruence",
        "example (P : Int → Prop) (x y : Int) (hxy : x ≤ y) (hyx : y ≤ x) (h : P x) : P y := by grind",
    ),
    (
        "arithmetic_curried_predicate_congruence",
        "example (P : Nat → Nat → Prop) (n m : Nat) (h : P (n + 1) (m + 2)) : P (1 + n) (2 + m) := by grind",
    ),
    (
        "arithmetic_quantified_predicate_congruence",
        "example (P Q : Nat → Prop) (n : Nat) (h : P (n + 1)) (step : ∀ x, P x → Q x) : Q (1 + n) := by grind",
    ),
    (
        "arithmetic_quantified_premise_congruence",
        "example (P Q : Nat → Prop) (n : Nat) (h : P (1 + n)) (step : ∀ x, P (x + 1) → Q x) : Q n := by grind",
    ),
    (
        "named_function_congruence_requires_both_heads",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nopaque other : Nat → Nat := fun _ => 0\nexample (a b : Nat) (h : fixed a = other) : fixed a b = other b := by grind only [funCC fixed, funCC other]",
    ),
    (
        "named_function_congruence_same_head",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nexample (a b c : Nat) (h : fixed a = fixed b) : fixed a c = fixed b c := by grind only [funCC fixed]",
    ),
    (
        "global_function_congruence_survives_only",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nattribute [grind funCC] fixed\nattribute [grind funCC] fixed\nexample (a b c : Nat) (h : fixed a = fixed b) : fixed a c = fixed b c := by grind only",
    ),
    (
        "partial_application_failure_restores_the_next_branch",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nexample (a b c : Nat) (h : fixed a = fixed b) : fixed a c = fixed b c := by\n  first | grind | grind [funCC fixed]",
    ),
    (
        "custom_addition_failure_restores_the_next_branch",
        "def customAdd : Add Nat := ⟨fun left _ => left⟩\nexample (P : Nat → Prop) (n : Nat) (h : P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat customAdd) n 1)) : P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat customAdd) 1 n) ∨ P n := by\n  first | (apply Or.inl; grind) | (apply Or.inr; exact h)",
    ),
    (
        "arithmetic_custom_add_control",
        "def customAdd : Add Nat := ⟨fun left _ => left⟩\nexample (n : Nat) : @HAdd.hAdd Nat Nat Nat (@instHAdd Nat customAdd) n 1 = n := rfl",
    ),
];

const REFUSE: &[(&str, &str)] = &[
    ("unrelated", "example (P Q : Prop) (h : P) : Q := by grind"),
    (
        "noninjective",
        "example (f : Nat → Nat) (a b : Nat) (h : f a = f b) : a = b := by grind",
    ),
    (
        "missing_conjunct",
        "example (P Q : Prop) (h : P) : P ∧ Q := by grind",
    ),
    (
        "existential_witness_is_not_arbitrary",
        "example (P : Nat → Prop) (a : Nat) (h : ∃ x, P x) : P a := by grind",
    ),
    (
        "existential_witnesses_are_distinct",
        "example (P Q : Nat → Prop) (h : ∃ x, P x) (h' : ∃ y, Q y) (bad : ∀ x, P x → Q x → False) : False := by grind",
    ),
    (
        "existential_unrelated_predicate",
        "example (P Q : Nat → Prop) (h : ∃ x, P x) : ∃ x, Q x := by grind",
    ),
    (
        "existential_missing_inhabitant",
        "example {α : Type} (P : α → Prop) (h : ∀ x, P x) : ∃ x, P x := by grind",
    ),
    (
        "converse",
        "example (P Q : Prop) (h : P → Q) (hq : Q) : P := by grind",
    ),
    (
        "wrong_argument",
        "example (f g : Nat → Nat) (a b : Nat) (h : f = g) : f a = g b := by grind",
    ),
    (
        "after_success",
        "example (a : Nat) : a = a := by grind; rfl",
    ),
    (
        "try_must_not_skip",
        "example (a : Nat) : a + 0 = a := by try grind; rfl",
    ),
    (
        "constant_partial_function",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nopaque other : Nat → Nat := fun _ => 0\nexample (a b : Nat) (h : fixed a = other) : fixed a b = other b := by grind",
    ),
    (
        "only_one_function_congruence_head",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nopaque other : Nat → Nat := fun _ => 0\nexample (a b : Nat) (h : fixed a = other) : fixed a b = other b := by grind [funCC fixed]",
    ),
    (
        "constant_partial_equality",
        "opaque fixed : Nat → Nat → Nat := fun _ _ => 0\nexample (a b c : Nat) (h : fixed a = fixed b) : fixed a c = fixed b c := by grind",
    ),
    (
        "universal_missing_premise",
        "example (P Q : Nat → Prop) (a : Nat) (h : ∀ x, P x → Q x) : Q a := by grind",
    ),
    (
        "ematch_inconsistent_repetition",
        "example (R : Nat → Nat → Prop) (P : Nat → Prop) (a b : Nat) (h : ∀ x, R x x → P x) (hr : R a b) : P a := by grind",
    ),
    (
        "ematch_unrelated_term",
        "example (f : Nat → Nat) (P : Nat → Prop) (a b : Nat) (h : ∀ x, P (f x)) : P b := by grind",
    ),
    (
        "explicit_redundant_local",
        "example (P : Prop) (h : P) : P := by grind [h]",
    ),
    (
        "explicit_nonproof",
        "example : True := by grind only [(1 : Nat)]",
    ),
    (
        "bare_fact_is_not_activated_when_omitted",
        "axiom promise : False\nexample : False := by grind only []",
    ),
    (
        "arithmetic_strict_bound_is_not_nonstrict",
        "example (n : Nat) (h : n ≤ 3) : n < 3 := by grind",
    ),
    (
        "arithmetic_missing_premise",
        "example (P : Prop) (n : Nat) (h : n ≤ 5) (step : n < 5 → P) : P := by grind",
    ),
    (
        "arithmetic_consistent_integer_bounds",
        "example (x : Int) (h : 2 * x ≤ 4) (h' : 2 ≤ x) : False := by grind",
    ),
    (
        "arithmetic_congruence_unequal_arguments",
        "example (f : Nat → Nat) (n : Nat) : f (n + 1) = f (n + 2) := by grind",
    ),
    (
        "arithmetic_predicate_unequal_arguments",
        "example (P : Nat → Prop) (n : Nat) (h : P (n + 1)) : P (n + 2) := by grind",
    ),
    (
        "arithmetic_predicate_unrelated_heads",
        "example (P Q : Nat → Prop) (n : Nat) (h : P (n + 1)) : Q (1 + n) := by grind",
    ),
    (
        "arithmetic_predicate_one_way_bound",
        "example (P : Int → Prop) (x y : Int) (hxy : x ≤ y) (h : P x) : P y := by grind",
    ),
    (
        "arithmetic_curried_predicate_unequal_arguments",
        "example (P : Nat → Nat → Prop) (n m : Nat) (h : P (n + 1) (m + 2)) : P (1 + n) (3 + m) := by grind",
    ),
    (
        "arithmetic_predicate_custom_add",
        "def customAdd : Add Nat := ⟨fun left _ => left⟩\nexample (P : Nat → Prop) (n : Nat) (h : P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat customAdd) n 1)) : P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat customAdd) 1 n) := by grind",
    ),
    (
        "arithmetic_quantified_predicate_unequal_arguments",
        "example (P Q : Nat → Prop) (n : Nat) (h : P (n + 1)) (step : ∀ x, P x → Q x) : Q (2 + n) := by grind",
    ),
    (
        "arithmetic_quantified_predicate_custom_add",
        "def grindQuantifiedCustomAdd : Add Nat := ⟨fun left _ => left⟩\nexample (P Q : Nat → Prop) (n : Nat) (h : P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat grindQuantifiedCustomAdd) n 1)) (step : ∀ x, P x → Q x) : Q (1 + n) := by grind",
    ),
];

// A semicolon belongs to try's tactic sequence; a separate line follows try.
// Bind both failure classes to the live pin before checking the native driver.
const GOAL_ACCOUNTING: &[(&str, &str, &str, &str)] = &[
    (
        "semicolon_restores_the_try_state",
        "example (a : Nat) : a + 0 = a := by try grind; rfl",
        "unsolved goals",
        "UnsolvedGoals",
    ),
    (
        "separate_tactic_sees_no_goals",
        "example (a : Nat) : a + 0 = a := by\n  try grind\n  rfl",
        "No goals to be solved",
        "NoGoals",
    ),
    (
        "arithmetic_success_preserves_goal_accounting",
        "example (i j k : Nat) (h : i + 3 ≤ j) (h2 : j + 4 ≤ k) : i + 7 ≤ k := by\n  try grind\n  rfl",
        "No goals to be solved",
        "NoGoals",
    ),
];

const UNSUPPORTED: &[(&str, &str)] = &[
    (
        "explicit_ematch_configuration",
        "example (a : Nat) : a = a := by grind (ematch := 1)",
    ),
    (
        "minimal_pattern_selection",
        "opaque stamp : Nat → Nat := fun x => x\naxiom stamp_eq (x : Nat) : stamp x = x\nexample (a : Nat) : stamp a = a := by grind [! stamp_eq]",
    ),
];

const EXHAUST: &str = "example (P : Nat → Prop) (f : Nat → Nat) (a : Nat) (ha : P a) (step : ∀ x, P x → P (f x)) : False := by grind";
const EXISTENTIAL_EXHAUST: &str = "example (P : Nat → Prop) (R : Nat → Nat → Prop) (a : Nat) (ha : P a) (step : ∀ x, P x → ∃ y, P y ∧ R x y) : False := by grind";
const EXHAUST_CASES: &[(&str, &str)] = &[
    ("instantiation_limit", EXHAUST),
    ("existential_instantiation_limit", EXISTENTIAL_EXHAUST),
];

fn cancelled(_: &[LinearConstraint], _: OmegaLimits) -> OmegaOutcome {
    OmegaOutcome::Inconclusive {
        reason: OmegaInconclusive::Cancelled,
        steps_used: 1,
    }
}

fn exhausted(_: &[LinearConstraint], _: OmegaLimits) -> OmegaOutcome {
    OmegaOutcome::Inconclusive {
        reason: OmegaInconclusive::ResourceLimit {
            resource: OmegaResource::Rows,
            limit: 1,
            observed: 2,
        },
        steps_used: 1,
    }
}

fn malformed(inputs: &[LinearConstraint], _: OmegaLimits) -> OmegaOutcome {
    OmegaOutcome::Unsat {
        certificate: OmegaCertificate {
            version: 1,
            inputs: inputs.to_vec(),
            steps: Vec::new(),
            conclusion: 0,
        },
        steps_used: 1,
    }
}

fn assert_arithmetic_provider_boundary(base: &Engine) {
    // Fault injection at the actual native provider boundary: if grind catches
    // one of these as an ordinary failed search, `try` would accept via rfl.
    let parsed = fln_parse::parse_definition(
        b"theorem boundary (n : Nat) : n + 0 = n := by\n  try grind\n  rfl",
    )
    .unwrap();
    for (provider, cause) in [
        (
            cancelled as fn(&[LinearConstraint], OmegaLimits) -> OmegaOutcome,
            "cancelled",
        ),
        (exhausted, "resource"),
        (malformed, "certificate"),
    ] {
        let scope = SourceScope {
            arithmetic: Some(ArithmeticProvider(provider)),
            ..SourceScope::default()
        };
        let result = fln_elab::elaborate_definition_in_scope_with_budget(
            parsed.syntax(),
            base.environment(),
            limits().admission.kernel,
            &scope,
        );
        match (cause, result) {
            (
                "cancelled",
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::ArithmeticInconclusive(reason),
                )),
            ) => assert!(matches!(reason.cause, InconclusiveCause::Cancelled { .. })),
            (
                "resource",
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::ArithmeticInconclusive(reason),
                )),
            ) => assert!(matches!(
                reason.cause,
                InconclusiveCause::ResourceExhausted { .. }
            )),
            (
                "certificate",
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(reason))),
            ) => assert_eq!(
                reason.to_string(),
                "native arithmetic returned an invalid certificate"
            ),
            (_, result) => panic!("grind swallowed arithmetic {cause}: {result:?}"),
        }
    }
}

#[test]
fn ground_and_quantified_grind_proofs_and_refusals_match_the_live_pin() {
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
            let commit = Command::new(&compiler).arg("--githash").output().unwrap();
            assert!(commit.status.success(), "{commit:?}");
            assert_eq!(
                String::from_utf8(commit.stdout).unwrap().trim(),
                fln::OLEAN_PIN_COMMIT,
                "the grind oracle must match the artifact epoch"
            );
            let directory = std::env::temp_dir().join(format!("fln-grind-{}", std::process::id()));
            std::fs::create_dir_all(&directory).unwrap();
            for (accepted, check_diagnostic, cases) in [
                (true, false, ACCEPT),
                (false, true, REFUSE),
                (true, false, UNSUPPORTED),
                (false, false, EXHAUST_CASES),
            ] {
                for (label, source) in cases {
                    let path = directory.join(format!("{label}.lean"));
                    std::fs::write(&path, format!("{HEADER}{source}\n")).unwrap();
                    let result = Command::new(&compiler)
                        .arg("-j1")
                        .arg(&path)
                        .output()
                        .unwrap();
                    assert_eq!(
                        result.status.success(),
                        accepted,
                        "pin {label}: {}{}",
                        String::from_utf8_lossy(&result.stdout),
                        String::from_utf8_lossy(&result.stderr)
                    );
                    if check_diagnostic {
                        // A missing imported lemma (e.g. Lean.Grind.Order.nat_eq)
                        // also exits 1. Require the actual tactic or script error.
                        let expected = match *label {
                            "after_success" => "No goals to be solved",
                            "try_must_not_skip" => "unsolved goals",
                            "explicit_redundant_local" => "redundant parameter",
                            "explicit_nonproof" => "proof term expected",
                            _ => "`grind` failed",
                        };
                        let output = format!(
                            "{}{}",
                            String::from_utf8_lossy(&result.stdout),
                            String::from_utf8_lossy(&result.stderr)
                        );
                        assert!(output.contains(expected), "pin {label}: {output}");
                    }
                }
            }
            for (label, source, diagnostic, _) in GOAL_ACCOUNTING {
                let path = directory.join(format!("{label}.lean"));
                std::fs::write(&path, format!("{HEADER}{source}\n")).unwrap();
                let result = Command::new(&compiler)
                    .arg("-j1")
                    .arg(&path)
                    .output()
                    .unwrap();
                let output = format!(
                    "{}{}",
                    String::from_utf8_lossy(&result.stdout),
                    String::from_utf8_lossy(&result.stderr)
                );
                assert!(
                    !result.status.success() && output.contains(*diagnostic),
                    "pin {label}: expected {diagnostic:?}, got {output}"
                );
            }
            let imported = import_roots(&library, ROOTS, 4);
            let engine = imported.engine.clone();
            assert_grind_references(imported, &compiler, &directory);
            assert_arithmetic_provider_boundary(&engine);
            let options = KVMap::new();
            let before = engine.logical_root(&options);
            let mut failures = Vec::new();
            for (label, source) in ACCEPT {
                eprintln!("grind: native accept {label}");
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Ok(Outcome::Complete(_)) => {}
                    Ok(Outcome::Inconclusive(reason)) => {
                        record_failure(&mut failures, label, format!("inconclusive: {reason:?}"))
                    }
                    Ok(Outcome::InternalFault(fault)) => {
                        record_failure(&mut failures, label, format!("internal fault: {fault:?}"))
                    }
                    Err(error) => record_failure(&mut failures, label, format!("{error:?}")),
                }
                if engine.logical_root(&options) != before {
                    record_failure(&mut failures, label, "input logical root mutated".into());
                }
            }
            for (label, source) in REFUSE {
                eprintln!("grind: native refuse {label}");
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Err(error) => {
                        let disposition = error.disposition();
                        if disposition.0 != "elaboration" || disposition.2 != 1 {
                            record_failure(
                                &mut failures,
                                label,
                                format!("semantic elaboration refusal required: {error:?}"),
                            );
                        }
                    }
                    Ok(Outcome::Complete(_)) => {
                        record_failure(&mut failures, label, "false acceptance".into());
                    }
                    Ok(Outcome::Inconclusive(reason)) => record_failure(
                        &mut failures,
                        label,
                        format!("inconclusive instead of refusal: {reason:?}"),
                    ),
                    Ok(Outcome::InternalFault(fault)) => record_failure(
                        &mut failures,
                        label,
                        format!("internal fault instead of refusal: {fault:?}"),
                    ),
                }
                if engine.logical_root(&options) != before {
                    record_failure(
                        &mut failures,
                        label,
                        "refusal mutated input logical root".into(),
                    );
                }
            }
            for (label, source) in UNSUPPORTED {
                eprintln!("grind: native capability boundary {label}");
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Err(error) if format!("{error:?}").contains("UnsupportedTactic") => {}
                    other => record_failure(
                        &mut failures,
                        label,
                        format!("explicit unsupported configuration required: {other:?}"),
                    ),
                }
                if engine.logical_root(&options) != before {
                    record_failure(&mut failures, label, "input logical root mutated".into());
                }
            }
            for (label, source) in EXHAUST_CASES {
                eprintln!("grind: native {label} and recovery");
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Err(error) if error.disposition().2 == 3 => {}
                    Ok(Outcome::Inconclusive(_)) => {}
                    other => record_failure(
                        &mut failures,
                        label,
                        format!("typed resource non-answer required: {other:?}"),
                    ),
                }
                if engine.logical_root(&options) != before {
                    record_failure(&mut failures, label, "input logical root mutated".into());
                }
            }
            let recovery = ACCEPT
                .iter()
                .find(|(label, _)| *label == "ematch_nested_equality")
                .unwrap()
                .1;
            let first = engine.check_source_files(&[recovery.as_bytes()], &options, limits());
            let second = engine.check_source_files(&[recovery.as_bytes()], &options, limits());
            match (first, second) {
                (Ok(Outcome::Complete(first)), Ok(Outcome::Complete(second))) => {
                    if first.result_logical_root != second.result_logical_root {
                        record_failure(
                            &mut failures,
                            "ematch_recovery",
                            "repeated proof search changed the logical root".into(),
                        );
                    }
                }
                other => record_failure(&mut failures, "ematch_recovery", format!("{other:?}")),
            }
            for (label, source, _, diagnostic) in GOAL_ACCOUNTING {
                eprintln!("grind: native {label}");
                match engine.check_source_files(&[source.as_bytes()], &options, limits()) {
                    Err(error) => {
                        if !format!("{error:?}").contains(*diagnostic) {
                            record_failure(&mut failures, label, format!("{error:?}"));
                        }
                    }
                    Ok(Outcome::Complete(_)) => record_failure(
                        &mut failures,
                        label,
                        "try grind silently skipped an unsupported arithmetic goal".into(),
                    ),
                    Ok(Outcome::Inconclusive(reason)) => {
                        record_failure(&mut failures, label, format!("inconclusive: {reason:?}"))
                    }
                    Ok(Outcome::InternalFault(fault)) => {
                        record_failure(&mut failures, label, format!("internal fault: {fault:?}"))
                    }
                }
                if engine.logical_root(&options) != before {
                    record_failure(&mut failures, label, "input logical root mutated".into());
                }
            }
            assert!(
                failures.is_empty(),
                "grind failed checks: {}",
                failures.join(", ")
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
