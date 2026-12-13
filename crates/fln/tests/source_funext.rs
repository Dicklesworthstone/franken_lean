//! Function extensionality must produce ordinary checked evidence.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};
use fln_core::{expr::ExprNode, name::Name};
use fln_env::constants::ConstantInfo;

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
    .into_complete()
    .unwrap()
    .engine
}

#[test]
fn named_funext_proves_pointwise_equal_functions_with_real_quotient_evidence() {
    let base = engine();
    let result = check(
        &base,
        "theorem extensional (A B : Type) (f g : A -> B) (h : (x : A) -> f x = g x) : f = g := by\n  funext x\n  exact h x",
    );
    let Some(ConstantInfo::Thm(value)) = result
        .environment()
        .find(&Name::from_components(["extensional"]))
    else {
        panic!("not a theorem")
    };
    assert!(!value.value.has_expr_mvar());
    assert!(!value.value.has_level_mvar());
    assert!(!value.value.has_fvar());
    assert!(!value.value.has_loose_bvars());
    let mut nodes = vec![&value.value];
    let mut constants = Vec::new();
    while let Some(node) = nodes.pop() {
        match node.node() {
            ExprNode::Const { name, .. } => constants.push(name.to_display_string()),
            ExprNode::App { f, a } => nodes.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => nodes.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => nodes.extend([type_, value, body]),
            _ => {}
        }
    }
    assert!(constants.iter().any(|n| n == "Quot.sound"));
    assert!(constants.iter().any(|n| n == "Quot.lift"));
    assert!(!constants.iter().any(|n| n == "sorryAx"));
    assert_eq!(result.environment().len(), base.environment().len() + 1);
}

#[test]
fn funext_handles_dependent_universes_and_multiple_arguments() {
    let base = engine();
    for source in [
        "universe u v\ntheorem t (A : Sort u) (B : A -> Sort v) (f g : (a : A) -> B a) (h : (a : A) -> f a = g a) : f = g := by\n  funext a\n  exact h a",
        "theorem t (F : Nat -> Type) (f g : (n : Nat) -> F n -> Nat) (h : (n : Nat) -> (x : F n) -> f n x = g n x) : f = g := by\n  funext n x\n  exact h n x",
        "theorem t (P : Nat -> Prop) (f g : (n : Nat) -> P n) : f = g := by\n  funext n\n  rfl",
        "theorem t (f : Nat -> Nat) : (fun x => f x) = f := by\n  funext x\n  rfl",
    ] {
        check(&base, source);
    }
}

#[test]
fn bare_funext_repeats_and_is_a_noop_when_the_goal_is_not_a_function_equality() {
    let base = engine();
    for source in [
        "theorem t (A B : Type) (f g : A -> B) (h : (x : A) -> f x = g x) : f = g := by\n  funext\n  apply h",
        "theorem t (f g : Nat -> Nat -> Nat) (h : (x y : Nat) -> f x y = g x y) : f = g := by\n  funext\n  apply h",
        "theorem t (P : Prop) (h : P) : P := by\n  funext\n  exact h",
        "theorem t : True := by\n  constructor\n  funext",
        "theorem t (f : Nat -> Nat) : f = f := by\n  funext _\n  rfl",
    ] {
        check(&base, source);
    }
}

#[test]
fn funext_preserves_sibling_goals_introductions_and_backtracking() {
    let base = engine();
    for source in [
        "theorem t (f g : Nat -> Nat) (h : (x : Nat) -> f x = g x) : (f = g) ∧ True := by\n  constructor\n  · funext x\n    exact h x\n  · constructor",
        "theorem t (f g : Nat -> Nat) : ((x : Nat) -> f x = g x) -> f = g := by\n  intro h\n  funext x\n  exact h x",
        "theorem t (f g : Nat -> Nat) (h : (x : Nat) -> f x = g x) : f = g := by\n  first | (funext x; fail) | skip\n  guard_target = f = g\n  funext y\n  exact h y",
        "theorem t (f : Nat -> Nat -> Nat) : f = f := by\n  funext x\n  guard_target = f x = f x\n  rfl",
    ] {
        check(&base, source);
    }
}

#[test]
fn function_equality_requires_all_pointwise_evidence_and_rejects_unsafe_proofs() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "theorem bad (f g : Nat -> Nat) : f = g := by funext x",
        "theorem bad : (fun (_ : Nat) => 0) = (fun (_ : Nat) => 1) := by funext x; rfl",
        "theorem bad (P : Prop) (h : P) : P := by funext x; exact h",
        "theorem bad (f : Nat -> Nat) : f = f := by funext x y; rfl",
        "theorem bad (f g : Nat -> Nat) (h : (x : Nat) -> f x = g x) : (f = g) ∧ False := by constructor; focus (funext x; exact h x)",
    ] {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(!matches!(result, Ok(fln::Outcome::Complete(_))), "{source}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    let source = "unsafe def forged (a b : Nat) : a = b := forged a b\ntheorem bad (f g : Nat -> Nat) : f = g := by\n  funext x\n  exact forged (f x) (g x)";
    let problem = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_err();
    assert!(
        format!("{problem:?}").contains("SafetyViolation"),
        "{problem:?}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
    check(
        &base,
        "theorem recovered (f : Nat -> Nat) : f = f := by funext x; rfl",
    );
}

#[test]
fn ext_and_ext1_drive_checked_extensionality_proofs_and_reject_invalid_targets() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let result = check(
        &base,
        r#"
theorem ext_fun2 (f g : Nat → Nat → Nat) (h : ∀ a b, f a b = g a b) : f = g := by
  ext a b
  exact h a b

theorem ext_implicit (f g : {α : Type} → α → α) (h : ∀ {α} (x : α), f x = g x) : @f = @g := by
  ext α x
  exact h x

theorem ext_bare (f g : Nat → Nat → Nat) (h : ∀ a b, f a b = g a b) : f = g := by
  ext
  apply h

theorem ext_rintro_tuple (f g : And True True → Nat) (h : ∀ a b, f ⟨a, b⟩ = g ⟨a, b⟩) : f = g := by
  ext ⟨a, b⟩
  exact h a b

theorem ext_rintro_typed (f g : Nat → Nat → Nat) (h : ∀ a b, f a b = g a b) : f = g := by
  ext (a : Nat) _
  apply h

theorem ext1_once (f g : Nat → Nat → Nat) (h : ∀ a, f a = g a) : f = g := by
  ext1 a
  exact h a

theorem ext_depth_1 (f g : Nat → Nat → Nat) (h : ∀ a, f a = g a) : f = g := by
  ext a : 1
  exact h a

theorem ext_depth_0 (a : Nat) : a = a := by
  ext : 0
  rfl

theorem ext_prop (p q : Prop) (h : p ↔ q) : p = q := by
  ext
  exact h

theorem ext_first_fallback (n : Nat) : n = n := by
  first | ext | rfl
"#,
    );
    assert!(
        result
            .environment()
            .contains(&Name::from_components(["ext_implicit"]))
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
    for bad in [
        "theorem bad (n : Nat) : n = n := by ext",
        "theorem bad : True := by ext",
        "theorem bad (f g : Nat → Nat → Nat) (h : ∀ a b, f a b = g a b) : f = g := by ext1 a b; exact h a b",
    ] {
        let outcome = base.check_source_files(
            &[bad.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(!matches!(outcome, Ok(fln::Outcome::Complete(_))), "{bad}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn ext_honors_imported_olean_ext_extension_reducible_keys_priority_and_scopes() {
    use fln::source_check::modules::imported::SourceOleanImportLimits;
    use fln::{OleanCheckLimits, OleanModuleInput};
    use fln_olean::source_extensions::{
        DiscrTreeKey, ExtEntry, ReducibilityEntry, ReducibilityStatus,
    };
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};

    let n = |s: &str| Name::from_components(s.split('.'));
    let base = Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let setup = base
        .check_source_files(
            &[r#"
def MyFun := Nat → Nat
abbrev RedFun := Nat → Nat
def OpaqueFun := Nat → Nat
structure MyBox where
  val : Nat
structure ScopedBox where
  val : Nat
theorem MyFun.ext {f g : MyFun} (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x
theorem MyBox.ext_low {a b : MyBox} (h : False) : a = b := False.rec _ h
theorem MyBox.ext_high {a b : MyBox} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl
theorem ScopedBox.ext {a b : ScopedBox} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl
theorem seed_funext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}
    (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x
"#
            .as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let base_names: std::collections::HashSet<_> = base
        .environment()
        .constants()
        .map(|(name, _)| name.clone())
        .collect();
    let new_constants: Vec<_> = setup
        .engine
        .environment()
        .constants()
        .filter(|(name, _)| !base_names.contains(*name))
        .map(|(_, info)| info.clone())
        .collect();
    let metadata = SourceMetadata {
        exts: vec![
            ExtEntry {
                declaration: n("seed_funext"),
                priority: 1000,
                keys: vec![DiscrTreeKey::Arrow, DiscrTreeKey::Star],
                scope: None,
            },
            ExtEntry {
                declaration: n("MyFun.ext"),
                priority: 1000,
                keys: vec![DiscrTreeKey::Const(n("MyFun"), 0)],
                scope: None,
            },
            ExtEntry {
                declaration: n("MyBox.ext_low"),
                priority: 1000,
                keys: vec![DiscrTreeKey::Const(n("MyBox"), 0)],
                scope: None,
            },
            ExtEntry {
                declaration: n("MyBox.ext_high"),
                priority: 2000,
                keys: vec![DiscrTreeKey::Const(n("MyBox"), 0)],
                scope: None,
            },
            ExtEntry {
                declaration: n("ScopedBox.ext"),
                priority: 1000,
                keys: vec![DiscrTreeKey::Const(n("ScopedBox"), 0)],
                scope: Some(n("ExtScope")),
            },
        ],
        reducibility: vec![ReducibilityEntry {
            declaration: n("RedFun"),
            status: ReducibilityStatus::Reducible,
        }],
        ..SourceMetadata::default()
    };
    let encoded = encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &new_constants,
            extra_const_names: &[],
        },
        &metadata,
        OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap();
    let module_name = n("ExtLib");
    let imported = base
        .import_olean_modules_for_source(
            &[OleanModuleInput {
                name: &module_name,
                artifact: &encoded.bytes,
                server_artifact: None,
                private_artifact: None,
            }],
            std::slice::from_ref(&module_name),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(1 << 20, limits().kernel)),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(imported.modules[0].exts, 5);
    assert_eq!(
        fln_elab::ext::read(imported.engine.environment())
            .unwrap()
            .len(),
        5
    );
    let consumer = imported
        .engine
        .check_source_files(
            &[r#"
theorem use_semireducible_ext (f g : MyFun) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

theorem use_reducible_abbrev_funext (f g : RedFun) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

theorem use_high_priority_ext (a b : MyBox) (h : a.val = b.val) : a = b := by
  ext
  exact h

open scoped ExtScope in
theorem use_scoped_ext (a b : ScopedBox) (h : a.val = b.val) : a = b := by
  ext
  exact h

def wrapNat (n : Nat) : Nat := n
theorem wrap_rule (n : Nat) : wrapNat n = n := rfl
theorem simp_under_binder (f : (Nat → Nat) → Nat) :
    f (fun x => wrapNat x) = f (fun x => x) := by
  simp [wrapNat, wrap_rule]
"#
            .as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    for expected in [
        "use_semireducible_ext",
        "use_reducible_abbrev_funext",
        "use_high_priority_ext",
        "use_scoped_ext",
        "simp_under_binder",
    ] {
        assert!(
            consumer.engine.environment().contains(&n(expected)),
            "{expected}"
        );
    }
    // Negative controls:
    // 1. Semireducible `OpaqueFun` has no @[ext] theorem and must NOT unfold to funext.
    // 2. Dormant scoped `ScopedBox.ext` must NOT fire without `open scoped ExtScope`.
    for bad in [
        "theorem bad_opaque (f g : OpaqueFun) (h : ∀ x, f x = g x) : f = g := by ext x; exact h x",
        "theorem bad_dormant_scope (a b : ScopedBox) (h : a.val = b.val) : a = b := by ext; exact h",
    ] {
        let outcome = imported.engine.check_source_files(
            &[bad.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(!matches!(outcome, Ok(fln::Outcome::Complete(_))), "{bad}");
    }
}
