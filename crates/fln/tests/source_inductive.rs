//! The public source command path constructs and dually checks actual ADTs.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, Outcome, SourceCheckLimits};
fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(text: &str) -> fln::SourceFileCheck {
    engine()
        .check_source_files(
            &[text.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{text}\n{error}"))
        .into_complete()
        .unwrap()
}

#[test]
fn prelude_class_inductives_bootstrap_without_seeded_declarations() {
    let initial = Engine::builder().build_empty();
    let result = initial
        .check_source_files(
            &[br#"universe u
class inductive Nonempty (A : Sort u) : Prop where
  | intro (value : A) : Nonempty A
inductive False : Prop
def Not (p : Prop) : Prop := p -> False
class inductive Decidable (p : Prop) where
  | isFalse (proof : Not p) : Decidable p
  | isTrue (proof : p) : Decidable p
def passNonempty {A : Sort u} [witness : Nonempty A] : Nonempty A := witness
def passDecidable {p : Prop} [decision : Decidable p] : Decidable p := decision
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(initial.environment().is_empty());
    let registry =
        fln_elab::instances::InstanceRegistry::read(result.engine.environment()).unwrap();
    for family in ["Nonempty", "Decidable"] {
        let name = Name::from_components([family]);
        assert!(registry.is_class(&name));
        assert!(registry.candidates(&name).is_empty());
        assert!(
            result
                .engine
                .environment()
                .contains(&Name::str(name, "recOn"))
        );
    }
}

#[test]
fn class_inductives_register_namespaced_dictionaries_and_compute_eliminators() {
    let result = check(
        r#"universe u
namespace Native
class inductive Witness (A : Sort u) : Prop where
  | intro (value : A) : Witness A
instance natWitness : Witness Nat := Witness.intro 7
theorem foundWitness : Witness Nat := inferInstance
class inductive Choice where | off | on
instance choice : Choice := Choice.on
def selected [value : Choice] : Nat :=
  match value with
  | .off => 0
  | .on => 1
theorem selected_on : selected = 1 := by rfl
end Native
"#,
    );
    let registry =
        fln_elab::instances::InstanceRegistry::read(result.engine.environment()).unwrap();
    assert!(registry.is_class(&Name::from_components(["Native", "Witness"])));
    assert!(registry.is_class(&Name::from_components(["Native", "Choice"])));
    assert!(!registry.is_class(&Name::from_components(["Witness"])));
    assert!(registry.is_instance(&Name::from_components(["Native", "natWitness"])));
    assert!(registry.is_instance(&Name::from_components(["Native", "choice"])));
    assert!(!registry.is_instance(&Name::from_components(["Native", "Choice", "on"])));
    // The Prop-valued natWitness instance is admitted as a theorem too.
    assert!(matches!(
        result
            .engine
            .environment()
            .find(&Name::from_components(["Native", "natWitness"])),
        Some(fln_env::constants::ConstantInfo::Thm(_))
    ));
    assert_eq!(result.theorems, 3);
}

#[test]
fn class_inductive_deriving_keeps_the_pins_ignored_suffix() {
    // At the pin both suffixes parse and the class is admitted, but neither
    // invokes a handler: the shared upstream view reads the ordinary slot 6.
    for suffix in ["Inhabited", "UnknownClass"] {
        let prefix = format!("class inductive Flag where | off | on deriving {suffix}\n");
        let result = check(&prefix);
        let registry =
            fln_elab::instances::InstanceRegistry::read(result.engine.environment()).unwrap();
        assert!(registry.is_class(&Name::from_components(["Flag"])));
        assert!(
            registry
                .candidates(&Name::from_components(["Flag"]))
                .is_empty()
        );
        assert!(
            result
                .engine
                .check_source_files(
                    &[b"def missing : Inhabited Flag := inferInstance"],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
            "an ignored class-inductive suffix cannot supply an instance"
        );
    }
}

#[test]
fn invalid_class_inductives_and_mutual_classes_never_publish() {
    let initial = engine();
    let root = initial.logical_root(&KVMap::new());
    for source in [
        "class inductive Bad where | mk : Nat",
        "class inductive Bad where | mk (negative : Bad -> Nat)",
        "class inductive Bad where | same | same",
        "class inductive Bad : Type where | mk (large : Type)",
        "mutual\nclass inductive Bad where | mk\ninductive Other where | mk\nend",
        "mutual\ninductive Other where | mk\nclass inductive Bad where | mk\nend",
        "class inductive Bad where | mk\ntheorem falseResult : 1 = 2 := by rfl",
    ] {
        assert!(
            initial
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
            "{source}"
        );
        assert_eq!(initial.logical_root(&KVMap::new()), root);
        assert!(
            !initial
                .environment()
                .contains(&Name::from_components(["Bad"]))
        );
        assert!(
            !fln_elab::instances::InstanceRegistry::read(initial.environment())
                .unwrap()
                .is_class(&Name::from_components(["Bad"]))
        );
    }
    check("mutual\nclass inductive Only where | mk\nend\ndef useOnly [x : Only] : Only := x");
}

#[test]
fn class_registration_failures_and_resource_stops_are_atomic() {
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let error = initial
        .check_source_files(
            &[br#"def outParam.{u} (A : Sort u) : Sort u := A
class inductive Bad (A : outParam Type) (value : A) where
  | mk : Bad A value
"#],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_err();
    assert!(error.to_string().contains("depends on `outParam`"));
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    let mut bounded = limits();
    bounded.kernel = bounded.kernel.narrowed(0, bounded.kernel.depth);
    let result = initial.check_source_files(
        &[b"class inductive Flag : Type where | off | on"],
        &KVMap::new(),
        SourceCheckLimits::new(bounded),
    );
    assert!(matches!(result, Ok(Outcome::Inconclusive(_))));
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    assert!(initial.environment().is_empty());
}

#[test]
fn source_enumerations_and_payload_variants_are_usable_by_later_commands() {
    let result = check(
        "inductive Message where | stop | number (n : Nat) | text (s : String)\ndef message : Message := Message.number 13\ntheorem message_ok : message = Message.number 13 := by rfl",
    );
    assert_eq!(result.commands, 3);
    assert_eq!(result.theorems, 1);
    assert!(
        result
            .engine
            .environment()
            .contains(&Name::from_components(["Message", "rec"]))
    );
}
/// A constructor's doc comment is its `ctor`'s optional slot, as at the pin, and means nothing to
/// the kernel: the inductive is admitted with it.
#[test]
fn documented_constructors_are_admitted() {
    let result = check(
        "inductive Coin where\n  /-- Heads. -/\n  | heads\n  /-- Tails. -/\n  | tails : Coin\ndef coin : Coin := Coin.heads\n",
    );
    assert_eq!(result.commands, 2);
}
#[test]
fn source_uniform_parameters_and_result_annotations_are_preserved() {
    check(
        "inductive Maybe (A : Type) where | none : Maybe A | some (x : A) : Maybe A\ndef zero : Maybe Nat := Maybe.none\ndef one : Maybe Nat := Maybe.some 1\ntheorem one_ok : one = Maybe.some 1 := by rfl",
    );
    check(
        "inductive Either (A B : Type) where | left : A -> Either A B | right : B -> Either A B\ndef leftValue : Either Nat Bool := Either.left 9\ndef rightValue : Either Nat Bool := Either.right true",
    );
}
#[test]
fn source_direct_recursion_reaches_regenerated_induction_rules() {
    check(
        "inductive Chain where | nil | cons (head : Nat) (tail : Chain)\ndef two : Chain := Chain.cons 2 (Chain.cons 1 Chain.nil)\ntheorem two_ok : two = Chain.cons 2 (Chain.cons 1 Chain.nil) := by rfl",
    );
    check(
        "inductive Unary where | zero : Unary | succ : Unary -> Unary\ndef one : Unary := Unary.succ Unary.zero",
    );
}
#[test]
fn source_dependent_constructor_fields_infer_the_required_universe() {
    check(
        "inductive Payload where | unit | package (A : Type) (x : A)\ndef wrapped : Payload := Payload.package Nat 19\ntheorem wrapped_ok : wrapped = Payload.package Nat 19 := by rfl",
    );
}
#[test]
fn wrong_results_negative_recursion_and_unresolved_domains_do_not_publish() {
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    for text in [
        "inductive Bad where | constructor : Nat",
        "inductive Bad where | constructor (f : Bad -> Nat)",
        "inductive Bad where | same | same",
        "inductive Bad : Type where | package (A : Type)",
        "inductive Bad where | constructor (x : Missing)",
        "inductive Bad where | constructor (x : _)",
        "inductive Bad : Prop where | constructor (f : Bad -> Nat)",
        "inductive Bad (A : Type) where | constructor : Bad Nat",
    ] {
        assert!(
            !matches!(
                e.check_source_files(
                    &[text.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits())
                ),
                Ok(Outcome::Complete(_))
            ),
            "{text}"
        );
        assert_eq!(e.logical_root(&KVMap::new()), root);
        assert!(!e.environment().contains(&Name::from_components(["Bad"])));
    }
}
#[test]
fn constructor_collision_and_late_failure_leave_the_base_snapshot_unchanged() {
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    for text in [
        "def Item.mk : Nat := 7\ninductive Item where | mk",
        "inductive Valid where | ok\ntheorem false : 1 = 2 := by rfl",
    ] {
        assert!(!matches!(
            e.check_source_files(
                &[text.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            ),
            Ok(Outcome::Complete(_))
        ));
        assert_eq!(e.logical_root(&KVMap::new()), root);
    }
    check("inductive Valid where | ok\ntheorem good : Valid.ok = Valid.ok := by rfl");
}

#[test]
fn source_recursors_compute_and_false_computation_does_not_publish() {
    let prefix = "inductive Chain where | nil | cons (head : Nat) (tail : Chain)\n";
    let term = "Chain.rec 0 (fun n tail ih => ih + 1) (Chain.cons 2 Chain.nil)";
    let good = format!("{prefix}theorem count : {term} = 1 := by rfl");
    let bad = format!("{prefix}theorem count : {term} = 2 := by rfl");
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    let error = e
        .check_source_files(
            &[bad.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_err();
    // A false `by rfl` is refused while elaborating, as at the pin ("Tactic `rfl` failed").
    assert_eq!(error.disposition(), ("elaboration", false, 1));
    assert_eq!(e.logical_root(&KVMap::new()), root);
    assert_eq!(check(&good).theorems, 1);
}

#[test]
fn zero_field_constructors_cannot_erase_unresolved_header_or_result_obligations() {
    let prefix = "def resultSort {A : Type} [Inhabited A] := Type\n\
                  def plainSort {A : Type} := Type\n\
                  def resultFamily (A : Type) {B : Type} [Inhabited B] : Type := A\n";
    let e = check(prefix).engine;
    let root = e.logical_root(&KVMap::new());
    for source in [
        "inductive Bad : resultSort where | mk",
        "inductive Bad : plainSort where | mk",
        "inductive Bad where | mk : resultFamily Bad",
        "inductive Bad : resultSort where",
    ] {
        let result = e.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        let Err(error) = result else {
            panic!("unresolved obligation accepted: {source}");
        };
        assert_eq!(
            error.disposition(),
            ("elaboration", false, 1),
            "{source}: {error}"
        );
        assert_eq!(e.logical_root(&KVMap::new()), root);
    }
    let complete = e
        .check_source_files(
            &[b"inductive Good where | mk\ntheorem good : Good.mk = Good.mk := by rfl"],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(complete.theorems, 1);
}

#[test]
fn constructor_ascriptions_can_name_the_final_inferred_sort() {
    check("inductive Large where | mk (T : Type) : (Large : Type 1)");
    check("inductive Param (A : Type) where | mk (T : Type) : (Param : Type -> Type 1) A");
    check("inductive Later where | empty : (Later : Type 1) | pack (A : Type)");
    check("inductive Small where | mk : (Small : Type 1)\ndef higher : Type 1 := Small");
    check("inductive Sized where | mk (A : Type) : (Sized : Type _)");
    check("inductive Wrapped where | step (prev : (Wrapped : Type 1)) | pack (A : Type)");
    check(
        "inductive Boxed (A : Type) where | mk (T : Type) : (Boxed A : Type 1)\ndef sample : Boxed Nat := Boxed.mk Nat",
    );
    check(
        "universe u\ninductive Pack (A : Type u) where | mk (T : Type u) : (Pack A : Type (u+1))",
    );
}

#[test]
fn nested_fields_and_partial_sort_constraints_fix_the_result_universe() {
    check(
        "inductive LevelRose where | leaf (T : Type) | branch (kids : List LevelRose)\n\
         def high : Type 1 := LevelRose\n\
         def rose : LevelRose := LevelRose.branch (List.cons (LevelRose.leaf Nat) List.nil)",
    );
    check(
        "inductive Choice where | prove (h : True) : (Choice : Type _)\n\
         def dataSort : Type := Choice",
    );
    check("inductive Family where | mk : (Family : Type (_+1))\ndef high : Type 1 := Family");
    check(
        "inductive Recursive (A : Type) where | unit | step (prior : (Recursive : Type → Type 1) A)\n\
         def high : Type → Type 1 := Recursive",
    );
}

#[test]
fn discarded_type_assertions_are_checked_before_constructor_publication() {
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    // The pin refuses the first two with "Type mismatch" (a sort is not `Nat`, `Bad : Type`
    // is not `Nat`): rigid mismatches, refused at elaboration here too (fln-azxg). The other
    // cases are the pin's "Invalid universe level in constructor"; here K1 refuses them.
    let elaboration = ("elaboration", false, 1);
    let kernel = ("kernel-rejection", true, 1);
    for (source, stage) in [
        ("inductive Bad : (Type : Nat) where | mk", elaboration),
        ("inductive Bad where | mk : (Bad : Nat)", elaboration),
        (
            "inductive Bad where | package (A : Type) : (Bad : Type)",
            kernel,
        ),
        (
            "inductive Bad where | unit : (Bad : Type) | package (A : Type)",
            kernel,
        ),
        (
            "inductive Bad (A : Type) where | mk (T : Type) : (Bad : Type -> Type) A",
            kernel,
        ),
        (
            "inductive Bad (A : Type) where | mk (T : Type) : (Bad A : Type)",
            kernel,
        ),
        (
            "inductive Bad where | step (prev : (Bad : Type)) | pack (A : Type)",
            kernel,
        ),
    ] {
        let result = e.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        let Err(error) = result else {
            panic!("invalid type assertion accepted: {source}");
        };
        assert_eq!(error.disposition(), stage, "{source}: {error}");
        if stage == elaboration {
            assert!(
                error.to_string().contains("Type mismatch"),
                "{source}: {error}"
            );
        }
        assert_eq!(e.logical_root(&KVMap::new()), root);
    }
    check("inductive Good where | mk : (Good : Type)\ntheorem good : Good.mk = Good.mk := by rfl");
}

#[test]
fn constructor_results_keep_the_declared_family_head() {
    for source in [
        "def family (A : Type) : Type := A\ninductive Bad where | mk : family Bad",
        "inductive Bad where | mk : (fun T => T) Bad",
        "def family (A : Type) : Type := Nat -> A\ninductive Bad where | mk : family Bad",
        "inductive Bad where | mk : (fun T => Nat -> T) Bad",
    ] {
        let result = engine().check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        let Err(error) = result else {
            panic!("indirect constructor result accepted: {source}");
        };
        assert_eq!(error.disposition(), ("elaboration", false, 1), "{error}");
    }
    check("inductive Good where | mk : Nat -> Good\ndef value : Good := Good.mk 4");
    check("inductive Good where | mk : (Nat -> Good : Type)\ndef value : Good := Good.mk 4");
    check(
        "inductive Box (A : Type) where | mk (x : A) : (Box : Type -> Type) A\ndef packed : Box Nat := Box.mk 3",
    );
}

#[test]
fn resolved_dictionary_obligations_and_empty_families_are_accepted() {
    check(
        "class Witness where\n value : Nat\n\
           def chosen [Witness] : Nat := 0\n\
           def erased (n : Nat) := Type\n\
           instance witness : Witness := { value := 1 }\n\
           inductive Good : erased chosen where | mk\n\
           theorem good : Good.mk = Good.mk := by rfl\n\
           inductive EmptyFamily where\n\
           theorem empty_elimination (x : EmptyFamily) : 1 = 2 := by exact EmptyFamily.rec (fun y => 1 = 2) x\n\
           inductive EmptyWithParameter (A : Type) where\n\
           theorem empty_parameter (x : EmptyWithParameter Nat) : 1 = 2 := by exact EmptyWithParameter.rec (fun y => 1 = 2) x",
    );
}

#[test]
fn constructor_generation_resource_stops_keep_their_wire_disposition() {
    let e = engine();
    let syntax = fln_parse::parse_definition(b"inductive Flag where | off | on").unwrap();
    let error = fln_elab::source::elaborate_inductive(
        syntax.syntax(),
        e.environment(),
        limits().kernel,
        fln_elab::records::RecordBudget {
            max_binders: 256,
            max_nodes: 0,
        },
    )
    .unwrap_err();
    assert!(matches!(
        error,
        fln_elab::NatDefinitionElabError::Inference(
            fln_elab::source::SourceInferenceError::Inductive(
                fln_elab::inductive::InductiveError::ResourceLimit
            )
        )
    ));
    let error = fln::SourceCheckError::Command {
        file: 0,
        command: 0,
        offset: 0,
        error: Box::new(fln::EngineExecutionError::Frontend(
            fln_elab::DefinitionFrontendError::Elaborate(error),
        )),
    };
    assert_eq!(error.disposition(), ("resource", false, 3));
    check("inductive Flag where | off | on\ndef selected : Flag := Flag.on");
}

#[test]
fn annotation_check_kernel_exhaustion_is_inconclusive_and_atomic() {
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    let mut limited = limits();
    limited.kernel = limited.kernel.narrowed(0, limited.kernel.depth);
    let result = e.check_source_files(
        &[b"inductive Flag : Type where | off | on"],
        &KVMap::new(),
        SourceCheckLimits::new(limited),
    );
    // A kernel nonanswer is an `Ok(Outcome::Inconclusive)` at every source entry
    // point since 70db74df ("preserve kernel nonanswers across source entry points").
    let Ok(Outcome::Inconclusive(reason)) = result else {
        panic!("expected bounded annotation-check stop");
    };
    assert!(
        matches!(
            reason.cause,
            fln_core::outcome::InconclusiveCause::ResourceExhausted { .. }
        ),
        "a zero-step kernel budget is a resource stop: {reason:?}"
    );
    assert_eq!(e.logical_root(&KVMap::new()), root);
    check("inductive Flag : Type where | off | on");
}

#[test]
fn nested_size_of_instances_compute_container_sizes_when_specs_are_disabled() {
    let initial = check(
        r#"
        inductive Children (α : Type) where
          | none
          | more (child : α) (rest : Children α)
        inductive Rose where
          | leaf
          | branch (kids : Children Rose)
        class SizeOf (α : Sort u) where
          sizeOf : α → Nat
    "#,
    )
    .engine;
    let options = KVMap::new();
    let limits = SourceCheckLimits::new(limits());
    let error = initial
        .check_source_files(&[b"deriving instance SizeOf for Rose"], &options, limits)
        .expect_err("Children was declared before SizeOf and has no instance or specifications");
    assert!(
        error.to_string().contains("checked specifications"),
        "{error}"
    );
    let collision = initial
        .check_source_files(
            &[b"def Rose._sizeOf_2 : Nat := 42
deriving instance SizeOf for Rose"],
            &options,
            limits,
        )
        .expect_err("the required nested helper name is already occupied");
    assert!(
        collision.to_string().contains("Rose._sizeOf_2"),
        "{collision}"
    );
    let checked = initial.check_source_files(&[br#"
        set_option genSizeOfSpec false in
        deriving instance SizeOf for Rose
        set_option genSizeOfSpec false in
        inductive AutoRose where
          | branch (kids : Children AutoRose)
        theorem autoSize : SizeOf.sizeOf (AutoRose.branch Children.none) = 2 := by rfl
        theorem leafSize : SizeOf.sizeOf Rose.leaf = 1 := by rfl
        theorem emptySize : SizeOf.sizeOf (Rose.branch (Children.none)) = 2 := by rfl
        theorem childSize : SizeOf.sizeOf (Rose.branch (Children.more Rose.leaf Children.none)) = 4 := by rfl
        theorem deepSize : SizeOf.sizeOf (Rose.branch (Children.more (Rose.branch Children.none) Children.none)) = 5 := by rfl
    "#], &options, limits).unwrap().into_complete().unwrap();
    let name = |components: &str| Name::from_components(components.split('.'));
    for missing in ["AutoRose.branch.sizeOf_spec", "AutoRose._sizeOf_2_eq"] {
        assert!(
            !checked.engine.environment().contains(&name(missing)),
            "{missing}"
        );
    }
    for helper in ["Rose._sizeOf_1", "Rose._sizeOf_2", "Rose._sizeOf_inst"] {
        assert!(
            checked.engine.environment().contains(&name(helper)),
            "{helper}"
        );
        assert!(!initial.environment().contains(&name(helper)), "{helper}");
    }
    assert!(
        !checked
            .engine
            .environment()
            .contains(&name("Rose.branch.sizeOf_spec"))
    );
    assert!(
        !checked
            .engine
            .environment()
            .contains(&name("Children._sizeOf_inst"))
    );
}
