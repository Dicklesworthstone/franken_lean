//! Nested SizeOf computing instances and proof-producing constructor equations
//! travel through the public source path and both checker seats.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, Outcome, SourceCheckLimits};
use fln_env::constants::ConstantInfo;
use fln_kernel::Declaration;
use std::sync::OnceLock;

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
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
    .unwrap_or_else(|error| panic!("{error}\n{source}"))
    .into_complete()
    .expect("nested SizeOf source completed")
    .engine
}

fn fixture() -> &'static Engine {
    static BASE: OnceLock<Engine> = OnceLock::new();
    BASE.get_or_init(|| {
        let seed = Engine::with_source_seed(limits())
            .unwrap()
            .into_complete()
            .unwrap();
        checked(
            &seed,
            r#"
            universe u
            class SizeOf (α : Sort u) where
              sizeOf : α → Nat
            instance : SizeOf Nat where
              sizeOf n := n
            deriving instance SizeOf for List, Option
            inductive Children (α : Type u) where
              | none
              | more (child : α) (rest : Children α)
            "#,
        )
    })
}

fn has_theorem(engine: &Engine, text: &str) {
    assert!(
        matches!(
            engine.environment().find(&name(text)),
            Some(ConstantInfo::Thm(_))
        ),
        "missing checked theorem {text}"
    );
}

#[test]
fn automatic_nested_size_of_proves_list_option_and_user_container_equations() {
    let result = checked(
        fixture(),
        r#"
        inductive Rose where
          | leaf
          | branch (children : List Rose)
        inductive OptionalRose where
          | leaf
          | branch (child : Option OptionalRose)
        inductive CustomRose where
          | leaf
          | branch (children : Children CustomRose)
        theorem roseEquation (xs : List Rose) :
            SizeOf.sizeOf (Rose.branch xs) = 1 + SizeOf.sizeOf xs :=
          Rose.branch.sizeOf_spec xs
        theorem roseHelper (xs : List Rose) :
            Rose._sizeOf_2 xs = SizeOf.sizeOf xs := Rose._sizeOf_2_eq xs
        theorem optionEquation (child : Option OptionalRose) :
            SizeOf.sizeOf (OptionalRose.branch child) = 1 + SizeOf.sizeOf child :=
          OptionalRose.branch.sizeOf_spec child
        theorem customEquation (xs : Children CustomRose) :
            SizeOf.sizeOf (CustomRose.branch xs) = 1 + SizeOf.sizeOf xs :=
          CustomRose.branch.sizeOf_spec xs
        theorem simpUsesEquation (xs : List Rose) :
            SizeOf.sizeOf (Rose.branch xs) = 1 + SizeOf.sizeOf xs := by simp
        theorem roseComputes :
            SizeOf.sizeOf (Rose.branch (List.cons Rose.leaf List.nil)) = 4 := rfl
        theorem optionComputes :
            SizeOf.sizeOf (OptionalRose.branch (Option.some OptionalRose.leaf)) = 3 := rfl
        theorem customComputes :
            SizeOf.sizeOf (CustomRose.branch (Children.more CustomRose.leaf Children.none)) = 4 := rfl
        "#,
    );
    for family in ["Rose", "OptionalRose", "CustomRose"] {
        assert!(
            result
                .environment()
                .contains(&name(&format!("{family}._sizeOf_inst")))
        );
        has_theorem(&result, &format!("{family}._sizeOf_2_eq"));
        has_theorem(&result, &format!("{family}.branch.sizeOf_spec"));
    }
    for source in [
        "theorem badValue : SizeOf.sizeOf (Rose.branch (List.cons Rose.leaf List.nil)) = 5 := rfl",
        "theorem badSpec (xs : List Rose) : SizeOf.sizeOf (Rose.branch xs) = 2 + SizeOf.sizeOf xs := Rose.branch.sizeOf_spec xs",
        // The helper equality needs induction; it is not a new conversion rule.
        "theorem notDefinitional (xs : List Rose) : Rose._sizeOf_2 xs = SizeOf.sizeOf xs := rfl",
    ] {
        assert!(
            result
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits())
                )
                .is_err(),
            "{source}"
        );
    }
}

#[test]
fn nested_specifications_preserve_universes_deeper_helpers_and_mutual_membership() {
    let result = checked(
        fixture(),
        r#"
        universe u
        inductive LabeledRose (α : Type u) : Type u where
          | leaf (label : α)
          | branch (children : List (LabeledRose α))
        theorem labeledEquation {α : Type u} [SizeOf α] (xs : List (LabeledRose α)) :
            SizeOf.sizeOf (LabeledRose.branch xs) = 1 + SizeOf.sizeOf xs :=
          LabeledRose.branch.sizeOf_spec xs
        theorem labeledComputes :
            SizeOf.sizeOf (LabeledRose.branch (List.cons (LabeledRose.leaf 0) List.nil)) = 4 := rfl
        inductive DeepRose where
          | node (children : List (List DeepRose))
        theorem deepEquation (xs : List (List DeepRose)) :
            SizeOf.sizeOf (DeepRose.node xs) = 1 + SizeOf.sizeOf xs :=
          DeepRose.node.sizeOf_spec xs
        theorem deepComputes :
            SizeOf.sizeOf (DeepRose.node (List.cons List.nil List.nil)) = 4 := rfl
        mutual
        inductive EvenTree where
          | node (children : List OddTree)
        inductive OddTree where
          | node (child : Option EvenTree)
        end
        theorem evenEquation (xs : List OddTree) :
            SizeOf.sizeOf (EvenTree.node xs) = 1 + SizeOf.sizeOf xs :=
          EvenTree.node.sizeOf_spec xs
        theorem oddEquation (child : Option EvenTree) :
            SizeOf.sizeOf (OddTree.node child) = 1 + SizeOf.sizeOf child :=
          OddTree.node.sizeOf_spec child
        theorem mutualComputes :
            SizeOf.sizeOf (EvenTree.node (List.cons (OddTree.node Option.none) List.nil)) = 5 := rfl
        "#,
    );
    for theorem in [
        "LabeledRose._sizeOf_2_eq",
        "DeepRose._sizeOf_3_eq",
        "DeepRose._sizeOf_2_eq",
        "EvenTree._sizeOf_3_eq",
        "EvenTree._sizeOf_4_eq",
        "EvenTree.node.sizeOf_spec",
        "OddTree.node.sizeOf_spec",
    ] {
        has_theorem(&result, theorem);
    }
    assert!(!result.environment().contains(&name("OddTree._sizeOf_1")));
    assert!(!result.environment().contains(&name("OddTree._sizeOf_3_eq")));
}

#[test]
fn explicit_nested_deriving_and_failed_specifications_are_atomic() {
    let base = checked(
        fixture(),
        r#"
        set_option genSizeOf false in
        inductive DeferredRose where
          | branch (children : List DeferredRose)
        "#,
    );
    let before = base.logical_root(&KVMap::new());
    for (index, source) in [
        "def DeferredRose._sizeOf_2 : Nat := 7\nderiving instance SizeOf for DeferredRose",
        "def DeferredRose._sizeOf_2_eq : Nat := 7\nderiving instance SizeOf for DeferredRose",
        // A missing container equation cannot leave the new computing
        // dictionary visible after the specification phase fails.
        "set_option genSizeOfSpec false in\ninductive NoSpec (α : Type) where\n | none\n | more (head : α) (tail : NoSpec α)\ninductive Rejected where\n | node (xs : NoSpec Rejected)",
        // Selecting an unrelated size function does not justify the generated
        // recursor's structural sum, even when its constructor names match.
        "instance (priority := 2000) [SizeOf α] : SizeOf (List α) where\n sizeOf _ := 0\ninductive WrongDictionary where\n | node (xs : List WrongDictionary)",
    ].into_iter().enumerate() {
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err(
                "unsupported or conflicting specifications must abort the source transaction",
            );
        let expected = if index == 0 {
            ("input", false, 1)
        } else {
            ("capability", false, 5)
        };
        assert_eq!(error.disposition(), expected, "{error}");
        if index != 0 {
            assert!(matches!(
                &error,
                fln::SourceCheckError::Command { error, .. }
                    if matches!(error.as_ref(), fln::EngineExecutionError::NotImplemented { feature }
                        if feature.contains("SizeOf") && feature.contains("specifications"))
            ), "{error}");
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        for missing in [
            "DeferredRose._sizeOf_inst",
            "Rejected._sizeOf_inst",
            "WrongDictionary._sizeOf_inst",
        ] {
            assert!(!base.environment().contains(&name(missing)), "{missing}");
        }
    }
    let result = checked(
        &base,
        r#"
        deriving instance SizeOf for DeferredRose
        theorem deferredEquation (xs : List DeferredRose) :
            SizeOf.sizeOf (DeferredRose.branch xs) = 1 + SizeOf.sizeOf xs :=
          DeferredRose.branch.sizeOf_spec xs
        "#,
    );
    has_theorem(&result, "DeferredRose._sizeOf_2_eq");
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

#[test]
fn nested_equality_predecessors_are_ordered_and_generation_retains_resource_stops() {
    let base = checked(
        fixture(),
        r#"
        set_option genSizeOfSpec false in
        inductive Deep where
          | node (children : List (List Deep))
        "#,
    );
    let ConstantInfo::Induct(family) = base.environment().find(&name("Deep")).unwrap() else {
        panic!("checked inductive");
    };
    let generated = fln_elab::source::size_of::generate_inductive_size_of_specs(
        base.environment(),
        std::slice::from_ref(family),
        limits().kernel,
    )
    .unwrap()
    .expect("nested specification candidates");
    let names: Vec<_> = generated
        .declarations
        .iter()
        .map(|declaration| {
            let Declaration::Thm(theorem) = declaration else {
                panic!("specification candidates must be proved theorems");
            };
            theorem.base.name.clone()
        })
        .collect();
    assert_eq!(
        names,
        vec![
            name("Deep._sizeOf_3_eq"),
            name("Deep._sizeOf_2_eq"),
            name("Deep.node.sizeOf_spec")
        ]
    );
    assert_eq!(generated.theorems, vec![name("Deep.node.sizeOf_spec")]);
    assert!(!base.environment().contains(&name("Deep._sizeOf_2_eq")));
    let outcome = base
        .admit_declarations(&generated.declarations, &KVMap::new(), limits())
        .unwrap();
    assert!(matches!(outcome, Outcome::Complete(_)));

    let stopped = fln_elab::source::size_of::generate_inductive_size_of_specs(
        base.environment(),
        std::slice::from_ref(family),
        limits().kernel.narrowed(0, limits().kernel.depth),
    );
    let Err(error) = stopped else {
        panic!("a zero-step proof generator must not report success");
    };
    assert!(
        matches!(
            &error,
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::Unification(error)
            ) if matches!(error.as_ref(),
                fln_elab::constraint::unify::UnificationError::AssignmentCheck { outcome, .. }
                    if matches!(outcome.as_ref(), Outcome::Inconclusive(reason)
                        if matches!(reason.cause, fln_core::outcome::InconclusiveCause::ResourceExhausted { .. }))
            )
        ),
        "{error}"
    );
    let error = fln::SourceCheckError::Command {
        file: 0,
        command: 0,
        offset: 0,
        error: Box::new(fln::EngineExecutionError::Frontend(
            fln_elab::DefinitionFrontendError::Elaborate(error),
        )),
    };
    assert_eq!(error.disposition(), ("inconclusive", false, 3), "{error}");
    assert!(!base.environment().contains(&name("Deep._sizeOf_2_eq")));
}

#[test]
fn module_mode_private_constructor_size_of_hides_helpers_and_exposes_instances() {
    use fln::SourceModuleInput;
    use fln::source_check::modules::SourceModuleCheckLimits;

    let seed = Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let module_limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(limits()));
    let prelude_src = r#"module
prelude
public section
universe u
class SizeOf (α : Sort u) where
  sizeOf : α → Nat
export SizeOf (sizeOf)
instance : SizeOf Nat where
  sizeOf n := n
@[simp] theorem sizeOf_nat (n : Nat) : sizeOf n = n := rfl
end
"#
    .as_bytes();
    let base_src = br#"module
prelude
public section
structure PrivBox where private mk ::
  val : Nat
structure PrivField where
  pubVal : Nat
  private hiddenVal : Nat
end
"#;
    let api_src = br#"module
prelude
public import PreludeSizeOf
public import Base
public section
deriving instance SizeOf for PrivBox
deriving instance SizeOf for PrivField
structure PrivAuto where private mk ::
  x : Nat
private theorem localAutoSpec (n : Nat) : sizeOf (PrivAuto.mk n) = 1 + n := by simp
end
"#;
    let main_src = br#"module
prelude
public import PreludeSizeOf
public import Api
public section
def usePrivBox (x : PrivBox) : Nat := sizeOf x
def usePrivField (x : PrivField) : Nat := sizeOf x
def usePrivAuto (x : PrivAuto) : Nat := sizeOf x
theorem boxInstExposed (x : PrivBox) : sizeOf x = PrivBox._sizeOf_1 x := rfl
theorem fieldInstExposed (x : PrivField) : sizeOf x = PrivField._sizeOf_1 x := rfl
theorem autoInstExposed (x : PrivAuto) : sizeOf x = PrivAuto._sizeOf_1 x := rfl
end
"#;
    let prelude_name = name("PreludeSizeOf");
    let base_name = name("Base");
    let api_name = name("Api");
    let main_name = name("Main");
    let inputs = [
        SourceModuleInput {
            name: &main_name,
            source: main_src,
        },
        SourceModuleInput {
            name: &api_name,
            source: api_src,
        },
        SourceModuleInput {
            name: &base_name,
            source: base_src,
        },
        SourceModuleInput {
            name: &prelude_name,
            source: prelude_src,
        },
    ];
    let checked_main = seed
        .check_source_modules(&inputs, &main_name, &KVMap::new(), module_limits)
        .unwrap_or_else(|error| panic!("{error:?}"))
        .into_complete()
        .expect("module-mode private-ctor SizeOf completed");
    let env = checked_main.checked.engine.environment();
    for family in ["PrivBox", "PrivField", "PrivAuto"] {
        assert!(
            matches!(
                env.find(&name(&format!("{family}._sizeOf_1"))),
                Some(ConstantInfo::Axiom(_))
            ),
            "{family}._sizeOf_1 must export as hidden-body Axiom in public interface"
        );
        assert!(
            matches!(
                env.find(&name(&format!("{family}._sizeOf_inst"))),
                Some(ConstantInfo::Defn(_))
            ),
            "{family}._sizeOf_inst must remain exposed Defn in public interface"
        );
    }
    let priv_box_spec =
        Name::num(name("_private.Base"), 0).append_core(&name("PrivBox.mk.sizeOf_spec"));
    let priv_auto_spec =
        Name::num(name("_private.Api"), 0).append_core(&name("PrivAuto.mk.sizeOf_spec"));
    assert!(
        !env.contains(&priv_box_spec),
        "private constructor sizeOf_spec must not export to importers"
    );
    assert!(
        !env.contains(&priv_auto_spec),
        "automatic private constructor sizeOf_spec must not export to importers"
    );

    // Check that Api's own private world retains the full `_sizeOf_1` Defns
    // and private `sizeOf_spec` theorems.
    let api_inputs = [
        SourceModuleInput {
            name: &api_name,
            source: api_src,
        },
        SourceModuleInput {
            name: &base_name,
            source: base_src,
        },
        SourceModuleInput {
            name: &prelude_name,
            source: prelude_src,
        },
    ];
    let checked_api = seed
        .check_source_modules(&api_inputs, &api_name, &KVMap::new(), module_limits)
        .unwrap_or_else(|error| panic!("{error:?}"))
        .into_complete()
        .expect("Api module completed");
    let api_env = checked_api.checked.engine.environment();
    for family in ["PrivBox", "PrivField", "PrivAuto"] {
        assert!(
            matches!(
                api_env.find(&name(&format!("{family}._sizeOf_1"))),
                Some(ConstantInfo::Defn(_))
            ),
            "{family}._sizeOf_1 must retain full Defn in Api's private world"
        );
    }
    assert!(
        matches!(api_env.find(&priv_auto_spec), Some(ConstantInfo::Thm(_))),
        "Api's private world must retain automatic private sizeOf_spec theorem"
    );
}
