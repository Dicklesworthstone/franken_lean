//! Nested-family layouts and recursor groups execute without a foreign runtime.
#![forbid(unsafe_code)]
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, ClosedVmValue, Engine, EngineExecutionLimits, KVMap, Mode, Name, OleanCheckLimits,
    OleanModuleInput,
};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

const STACK: usize = 128 * 1024 * 1024;
const TREE: &str =
    "inductive NestedTree where\n  | leaf (value : Nat)\n  | node (children : List NestedTree)\n";
const VALUE: &str = "NestedTree.node (List.cons (NestedTree.leaf 40) (List.cons (NestedTree.node (List.cons (NestedTree.leaf 2) List.nil)) List.nil))";
const MOTIVES: &str = "(fun (_ : NestedTree) => Nat) (fun (_ : List NestedTree) => Nat)";
const MINORS: &str = "(fun (n : Nat) => n) (fun (_ : List NestedTree) (ih : Nat) => ih) 0 (fun (_ : NestedTree) (_ : List NestedTree) (head tail : Nat) => head + tail)";

fn limits() -> EngineExecutionLimits {
    EngineExecutionLimits::new(Budget::for_stack_bytes(STACK))
}
fn with_fixture(test: impl FnOnce(&Engine, &Engine, &Path) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            static FIXTURE: OnceLock<Option<(Engine, Engine, PathBuf)>> = OnceLock::new();
            let fixture = FIXTURE.get_or_init(|| {
                let row = include_str!("../../../SUITE.lock")
                    .lines()
                    .find(|line| line.starts_with("reference leanprover/lean4 "))
                    .unwrap();
                let field = |key: &str| {
                    row.split_whitespace()
                        .find_map(|word| word.strip_prefix(key))
                        .unwrap()
                };
                let library = std::env::var_os("FLN_REFERENCE_LIB")
                    .map(PathBuf::from)
                    .or_else(|| {
                        std::env::var_os("HOME").map(|home| {
                            PathBuf::from(home)
                                .join(".elan/toolchains")
                                .join(format!("leanprover--lean4---{}", field("tag=")))
                                .join("lib/lean")
                        })
                    })
                    .filter(|path| path.join("Init/Prelude.olean").is_file());
                let Some(library) = library else {
                    assert!(
                        std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                        "pinned Reference required"
                    );
                    eprintln!("SKIP: pinned Reference library absent");
                    return None;
                };
                let compiler = library.parent().unwrap().parent().unwrap().join("bin/lean");
                let version = Command::new(&compiler).arg("--version").output().unwrap();
                let text = String::from_utf8(version.stdout).unwrap();
                assert!(
                    version.status.success()
                        && text.contains(field("tag=").trim_start_matches('v'))
                        && text.contains(field("commit=")),
                    "{text}"
                );
                let path = library.join("Init/Prelude.olean");
                let parts = [
                    std::fs::read(&path).unwrap(),
                    std::fs::read(path.with_extension("olean.server")).unwrap(),
                    std::fs::read(path.with_extension("olean.private")).unwrap(),
                ];
                let module = Name::from_components(["Init", "Prelude"]);
                let inputs = [OleanModuleInput {
                    name: &module,
                    artifact: &parts[0],
                    server_artifact: Some(&parts[1]),
                    private_artifact: Some(&parts[2]),
                }];
                let import = |mode| {
                    Engine::builder()
                        .mode(mode)
                        .build_empty()
                        .import_olean_modules_for_source(
                            &inputs,
                            std::slice::from_ref(&module),
                            &KVMap::new(),
                            SourceOleanImportLimits::new(OleanCheckLimits::new(
                                STACK,
                                limits().kernel,
                            )),
                        )
                        .unwrap()
                        .into_complete()
                        .unwrap()
                        .engine
                };
                Some((import(Mode::DEFAULT), import(Mode::Frontier), compiler))
            });
            if let Some((sound, frontier, compiler)) = fixture {
                test(sound, frontier, compiler);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
fn reference(compiler: &Path, source: &str, expected: &str) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!("fln-nested-runtime-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join(format!("{}.lean", NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(&path, source).unwrap();
    let output = Command::new(compiler).arg(path).output().unwrap();
    assert!(
        output.status.success(),
        "{source}\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().trim(),
        expected,
        "{source}"
    );
}
fn run(engine: &Engine, source: &str, expected: usize) -> u64 {
    run_value(engine, source, ClosedVmValue::Scalar(expected))
}
fn run_value(engine: &Engine, source: &str, expected: ClosedVmValue) -> u64 {
    let options = KVMap::new();
    let root = engine.logical_root(&options);
    let execute = || {
        engine
            .execute_source_definitions(&[source.as_bytes()], &options, limits())
            .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
            .into_complete()
            .unwrap()
    };
    let first = execute();
    let execution = first.executions.last().unwrap();
    assert_eq!(
        fln::closed_vm_value(&execution.exit).unwrap(),
        Some(expected.clone()),
        "{source}"
    );
    let replay = fln::execute_flbc_artifact(&execution.flbc_artifact, &options, Default::default())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(fln::closed_vm_value(&replay).unwrap(), Some(expected));
    let second = execute();
    assert_eq!(
        execution.flbc_artifact,
        second.executions.last().unwrap().flbc_artifact
    );
    assert_eq!(
        first.engine.logical_root(&options),
        second.engine.logical_root(&options)
    );
    assert_eq!(engine.logical_root(&options), root);
    let fln::VmExit::Returned(value) = &execution.exit else {
        panic!("returned value")
    };
    value.usage.steps
}

#[test]
fn ordinary_nested_matches_execute_from_the_imported_prelude() {
    with_fixture(|engine, _, compiler| {
        let defs = format!(
            "{TREE}def width : NestedTree -> Nat\n  | .leaf _ => 1\n  | .node children => List.length children\n"
        );
        for (value, expected) in [
            ("NestedTree.leaf 7", 1),
            ("NestedTree.node List.nil", 0),
            (VALUE, 2),
        ] {
            let source = format!("{defs}#eval width ({value})\n");
            reference(compiler, &source, &expected.to_string());
            run(engine, &source, expected);
        }
    });
}

#[test]
fn nested_structural_calls_execute_descendant_results_and_replay() {
    with_fixture(|engine, _, compiler| {
        let definitions = format!(
            r#"{TREE}
def total (tree : NestedTree) (acc : Nat) : Nat := match tree with
  | .leaf n => n + acc
  | .node .nil => acc
  | .node (.cons child .nil) => total child (acc + 1)
  | .node (.cons first (.cons second _)) => total first acc + total second acc
termination_by structural tree
"#
        );
        let value = "NestedTree.node (List.cons (NestedTree.leaf 15) (List.cons (NestedTree.node (List.cons (NestedTree.leaf 20) List.nil)) List.nil))";
        let source = format!("{definitions}#eval total ({value}) 3\n");
        reference(compiler, &source, "42");
        run(engine, &source, 42);
    });
}

#[test]
fn nested_structural_history_does_not_execute_unused_sibling_results() {
    with_fixture(|engine, _, compiler| {
        let definitions = format!(
            r#"{TREE}
partial def spin (n : Nat) : Nat := spin n
def first : NestedTree → Nat
  | .leaf 0 => spin 0
  | .leaf (n + 1) => n + 1
  | .node .nil => 0
  | .node (.cons child _) => first child
termination_by structural tree => tree
"#
        );
        let source = format!(
            "{definitions}#eval first (NestedTree.node (List.cons (NestedTree.leaf 42) (List.cons (NestedTree.leaf 0) List.nil)))\n"
        );
        reference(compiler, &source, "42");
        run(engine, &source, 42);
    });
}

#[test]
fn nested_folds_execute_the_original_and_auxiliary_members() {
    with_fixture(|_, engine, compiler| {
        for (entry, ty, value) in [
            ("NestedTree.rec", "NestedTree", VALUE),
            (
                "NestedTree.rec_1",
                "List NestedTree",
                "List.cons (NestedTree.leaf 40) (List.cons (NestedTree.leaf 2) List.nil)",
            ),
        ] {
            let def =
                format!("def total (value : {ty}) : Nat := @{entry} {MOTIVES} {MINORS} value\n");
            // Raw recursors are a Frontier execution surface: the pin checks
            // and reduces these definitions but will not compile them either.
            reference(
                compiler,
                &format!("{TREE}noncomputable {def}#reduce total ({value})\n"),
                "42",
            );
            run(engine, &format!("{TREE}{def}#eval total ({value})\n"), 42);
        }
    });
}

#[test]
fn nested_parameter_specializations_preserve_owned_fields() {
    with_fixture(|engine, _, compiler| {
        let source = r#"
universe u
inductive Rose (A : Type u) : Type u where
  | node (value : A) (children : List (Rose A))
def rootValue {A : Type u} (tree : Rose A) : A :=
  match tree with
  | .node value _ => value
"#;
        let number = format!("{source}#eval rootValue (Rose.node 42 List.nil)\n");
        reference(compiler, &number, "42");
        run(engine, &number, 42);
        let string = format!("{source}#eval rootValue (Rose.node \"hello\" List.nil)\n");
        reference(compiler, &string, "\"hello\"");
        run_value(engine, &string, ClosedVmValue::String("hello".into()));
    });
}

#[test]
fn repeated_container_heads_select_the_actual_auxiliary_instantiation() {
    with_fixture(|_, engine, compiler| {
        let data =
            "inductive Layers where\n | leaf (n : Nat)\n | nest (children : List (List Layers))\n";
        let motives = "(fun (_ : Layers) => Nat) (fun (_ : List (List Layers)) => Nat) (fun (_ : List Layers) => Nat)";
        let minors = "(fun (n : Nat) => n) (fun (_ : List (List Layers)) (ih : Nat) => ih) 0 (fun (_ : List Layers) (_ : List (List Layers)) (head tail : Nat) => head + tail) 0 (fun (_ : Layers) (_ : List Layers) (head tail : Nat) => head + tail)";
        let list = "List.cons (Layers.leaf 40) (List.cons (Layers.leaf 2) List.nil)";
        for (entry, ty, value) in [
            (
                "Layers.rec",
                "Layers",
                format!("Layers.nest (List.cons ({list}) List.nil)"),
            ),
            (
                "Layers.rec_1",
                "List (List Layers)",
                format!("List.cons ({list}) List.nil"),
            ),
            ("Layers.rec_2", "List Layers", list.to_owned()),
        ] {
            let def =
                format!("def total (value : {ty}) : Nat := @{entry} {motives} {minors} value\n");
            reference(
                compiler,
                &format!("{data}noncomputable {def}#reduce total ({value})\n"),
                "42",
            );
            run(engine, &format!("{data}{def}#eval total ({value})\n"), 42);
        }
    });
}

#[test]
fn nested_cases_return_callbacks_with_captured_owned_values() {
    with_fixture(|engine, _, compiler| {
        let source = format!(
            r#"{TREE}
def choose (offset : Nat) (tree : NestedTree) : Nat -> Nat :=
  match tree with
  | .leaf n => fun x => offset + n + x
  | .node children => fun x => offset + List.length children + x
#eval let f := choose 1 (NestedTree.leaf 36); f 5
"#
        );
        reference(compiler, &source, "42");
        run(engine, &source, 42);
        let source = format!(
            r#"{TREE}
def choose (label : String) (tree : NestedTree) : Nat -> String :=
  match tree with
  | .leaf _ => fun _ => label
  | .node _ => fun _ => "other"
#eval let f := choose "kept" (NestedTree.leaf 36); f 5
"#
        );
        reference(compiler, &source, "\"kept\"");
        run_value(engine, &source, ClosedVmValue::String("kept".into()));
    });
}

#[test]
fn nested_matches_keep_unselected_branches_lazy_and_selected_work_strict() {
    with_fixture(|engine, _, compiler| {
        let defs = format!(
            r#"{TREE}
partial def spin (n : Nat) : Nat := spin n
def choose : NestedTree -> Nat
  | .leaf n => n
  | .node _ => spin 0
"#
        );
        let source = format!("{defs}#eval choose (NestedTree.leaf 42)\n");
        reference(compiler, &source, "42");
        run(engine, &source, 42);
        for term in [
            "choose (NestedTree.node List.nil)",
            "let paid := spin 0; choose (NestedTree.leaf 42)",
        ] {
            let source = format!("{defs}#eval {term}\n");
            let mut low = limits();
            low.vm.max_steps = 256;
            let root = engine.logical_root(&KVMap::new());
            let result = engine
                .execute_source_definitions(&[source.as_bytes()], &KVMap::new(), low)
                .unwrap_or_else(|error| panic!("{source}: {error:?}"));
            assert!(
                matches!(result, fln::Outcome::Inconclusive(_)),
                "{result:?}"
            );
            assert_eq!(engine.logical_root(&KVMap::new()), root);
        }
    });
}

#[test]
fn heterogeneous_nested_containers_keep_their_constructor_fields() {
    with_fixture(|engine, _, compiler| {
        let definitions = r#"
inductive Packet where
  | data (value : Nat)
  | group (children : Array Packet) (selected : Option Packet)
def inspect : Packet -> Nat
  | .data value => value
  | .group children selected =>
    match selected with
    | .none => match children with
      | .mk values => List.length values
    | .some child => match child with
      | .data value => value
      | .group _ _ => 7
"#;
        for (value, expected) in [
            (
                "Packet.group (Array.mk (List.cons (Packet.data 12) List.nil)) (Option.some (Packet.data 42))",
                42,
            ),
            (
                "Packet.group (Array.mk (List.cons (Packet.data 12) List.nil)) Option.none",
                1,
            ),
            ("Packet.group (Array.mk List.nil) Option.none", 0),
            (
                "Packet.group (Array.mk List.nil) (Option.some (Packet.group (Array.mk List.nil) Option.none))",
                7,
            ),
        ] {
            let source = format!("{definitions}#eval inspect ({value})\n");
            reference(compiler, &source, &expected.to_string());
            run(engine, &source, expected);
        }
    });
}

fn resource_error(error: &fln::EngineExecutionError) -> bool {
    match error {
        fln::EngineExecutionError::BatchCommand { error, .. } => resource_error(error),
        fln::EngineExecutionError::Ingress(fln::IngressError::ResourceLimit { .. }) => true,
        _ => false,
    }
}
#[test]
fn nested_runtime_limits_publish_nothing_and_retries_reproduce_the_bytecode() {
    with_fixture(|_, engine, _| {
        let source = format!(
            "{TREE}def total (value : NestedTree) : Nat := @NestedTree.rec {MOTIVES} {MINORS} value\n#eval total ({VALUE})\n"
        );
        let options = KVMap::new();
        let root = engine.logical_root(&options);
        for which in 0..4 {
            let mut low = limits();
            match which {
                0 => low.ingress.max_nodes = 10,
                1 => low.ingress.fir.max_constructors = 1,
                2 => low.ingress.max_lambda_bindings = 1,
                _ => low.vm.max_steps = 1,
            }
            match engine.execute_source_definitions(&[source.as_bytes()], &options, low) {
                Ok(fln::Outcome::Inconclusive(_)) => {}
                Err(error) if resource_error(&error) => {}
                other => panic!("expected a resource stop at {which}: {other:?}"),
            }
            assert_eq!(engine.logical_root(&options), root);
            assert!(
                !engine
                    .environment()
                    .contains(&Name::from_components(["total"]))
            );
        }
        run(engine, &source, 42);
    });
}

const INDEXED_NESTED: &str = r#"
inductive Children (A : Type) where
  | nil : Children A
  | cons (head : A) (tail : Children A) : Children A
inductive IndexedTree : Nat → Type where
  | leaf (value : Nat) : IndexedTree 0
  | step (i : Nat) (child : IndexedTree i) : IndexedTree (Nat.succ i)
  | node (children : Children (IndexedTree 1)) : IndexedTree 2
"#;
const INDEXED_MOTIVES: &str =
    "(fun (i : Nat) (_ : IndexedTree i) => Nat) (fun (_ : Children (IndexedTree 1)) => Nat)";
const INDEXED_MINORS: &str = "(fun (n : Nat) => n) (fun (i : Nat) (_ : IndexedTree i) (ih : Nat) => Nat.add (Nat.succ i) ih) (fun (_ : Children (IndexedTree 1)) (ih : Nat) => ih) 0 (fun (_ : IndexedTree 1) (_ : Children (IndexedTree 1)) (x xs : Nat) => Nat.add x xs)";
const INDEXED_CHILDREN: &str = "Children.cons (IndexedTree.step 0 (IndexedTree.leaf 20)) (Children.cons (IndexedTree.step 0 (IndexedTree.leaf 20)) Children.nil)";

#[test]
fn indexed_nested_folds_preserve_each_childs_index_and_select_both_recursor_entries() {
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let engine = Engine::builder().mode(Mode::Frontier)
            .build_with_source_seed(fln::EngineAdmissionLimits::new(limits().kernel))
            .unwrap().into_complete().unwrap();
        for (entry, telescope, major, call, expected) in [
            ("IndexedTree.rec", "(i : Nat) (t : IndexedTree i)", "i t",
                format!("3 (IndexedTree.step 2 (IndexedTree.node ({INDEXED_CHILDREN})))"), 45),
            ("IndexedTree.rec_1", "(xs : Children (IndexedTree 1))", "xs",
                format!("({INDEXED_CHILDREN})"), 42),
        ] {
            let def = format!("def total {telescope} : Nat := @{entry} {INDEXED_MOTIVES} {INDEXED_MINORS} {major}");
            run(&engine, &format!("{INDEXED_NESTED}{def}\n#eval total {call}\n"), expected);
        }
    }).unwrap().join().unwrap();
}

#[test]
fn indexed_nested_match_executes_through_ordinary_source_admission() {
    std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let engine = Engine::with_source_seed(fln::EngineAdmissionLimits::new(limits().kernel))
            .unwrap().into_complete().unwrap();
        let definitions = format!("{INDEXED_NESTED}def inspect {{n : Nat}} (tree : IndexedTree n) : Nat := match tree with\n  | .leaf value => value\n  | .step i _ => Nat.succ i\n  | .node _ => 17\n");
        for (major, expected) in [
            ("IndexedTree.leaf 42", 42),
            ("IndexedTree.step 2 (IndexedTree.node Children.nil)", 3),
            ("IndexedTree.node Children.nil", 17),
        ] {
            run(&engine, &format!("{definitions}#eval inspect ({major})\n"), expected);
        }
    }).unwrap().join().unwrap();
}

#[test]
fn indexed_nested_layout_sharing_keeps_distinct_nat_and_bool_peer_motives() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let engine = Engine::builder()
                .mode(Mode::Frontier)
                .build_with_source_seed(fln::EngineAdmissionLimits::new(limits().kernel))
                .unwrap()
                .into_complete()
                .unwrap();
            let data = r#"
inductive PeerChildren (A : Type) where
  | nil
  | cons (head : A) (tail : PeerChildren A)
inductive MarkedTree : Nat → Type where
  | leaf (index value : Nat) : MarkedTree index
  | fork (left : PeerChildren (MarkedTree 0)) (right : PeerChildren (MarkedTree 1)) : MarkedTree 2
"#;
            let branches = r#"
    (fun (i : Nat) (_ : MarkedTree i) => Nat)
    (fun (_ : PeerChildren (MarkedTree 0)) => Nat)
    (fun (_ : PeerChildren (MarkedTree 1)) => Bool)
    (fun (_ n : Nat) => n)
    (fun (_ : PeerChildren (MarkedTree 0)) (_ : PeerChildren (MarkedTree 1))
      (left : Nat) (right : Bool) => if right then Nat.add left 10 else left)
    3 (fun (_ : MarkedTree 0) (_ : PeerChildren (MarkedTree 0)) (x xs : Nat) => Nat.add x xs)
    false (fun (_ : MarkedTree 1) (_ : PeerChildren (MarkedTree 1)) (_ : Nat) (_ : Bool) => true)"#;
            let left = "PeerChildren.cons (MarkedTree.leaf 0 29) PeerChildren.nil";
            let right = "PeerChildren.cons (MarkedTree.leaf 1 8) PeerChildren.nil";
            let main = format!("{data}def score (n : Nat) (t : MarkedTree n) : Nat :=\n  @MarkedTree.rec {branches} n t\n");
            run(&engine, &format!("{main}#eval score 2 (MarkedTree.fork ({left}) ({right}))"), 42);
            let zeros = format!("{data}def subtotal (xs : PeerChildren (MarkedTree 0)) : Nat :=\n  @MarkedTree.rec_1 {branches} xs\n");
            run(&engine, &format!("{zeros}#eval subtotal ({left})"), 32);
            let ones = format!("{data}def present (xs : PeerChildren (MarkedTree 1)) : Bool :=\n  @MarkedTree.rec_2 {branches} xs\n");
            run(&engine, &format!("{ones}#eval if present ({right}) then 10 else 0"), 10);
        })
        .unwrap()
        .join()
        .unwrap();
}
