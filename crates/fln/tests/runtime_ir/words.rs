//! Native unsigned words retain every bit across boxed FIR calls and the
//! pinned scalar ABI. Logical source words still require their checked record
//! adapters; only the private native representation crosses these calls.

use super::*;
use fln_comp::{fir, flbc};

fn arithmetic_program(wide: bool, captured: bool) -> fir::ValidatedProgram {
    use fir::ValueType::{Nat, UInt32, UInt64};
    use fir::{Binding, Block, BlockId, FunctionId, IntrinsicId, Operation, Terminator, ValueId};
    use flbc::ArgumentOwnership::{Borrowed, Scalar};

    let word = if wide { UInt64 } else { UInt32 };
    let family = if wide { "UInt64" } else { "UInt32" };
    let value = ValueId::new;
    let intrinsic = IntrinsicId::new;
    let function = FunctionId::new;
    let mut intrinsics = Vec::new();
    for (operation, arguments, argument_ownership, result, result_ownership) in [
        (
            "add",
            vec![word; 2],
            vec![Scalar; 2],
            word,
            flbc::ResultOwnership::Scalar,
        ),
        (
            "ofNat",
            vec![Nat],
            vec![Borrowed],
            word,
            flbc::ResultOwnership::Scalar,
        ),
        (
            "shiftRight",
            vec![word; 2],
            vec![Scalar; 2],
            word,
            flbc::ResultOwnership::Scalar,
        ),
        (
            "toNat",
            vec![word],
            vec![Scalar],
            Nat,
            flbc::ResultOwnership::Owned,
        ),
        (
            "xor",
            vec![word; 2],
            vec![Scalar; 2],
            word,
            flbc::ResultOwnership::Scalar,
        ),
    ] {
        intrinsics.push(fir::IntrinsicDecl {
            id: intrinsic(intrinsics.len() as u32),
            row: format!("extern:{family}.{operation}"),
            arguments,
            argument_ownership,
            result,
            result_ownership,
            effect: fir::EffectClass::Pure,
        });
    }
    let binding = |id, ty, operation| Binding {
        id: value(id),
        ty,
        operation,
    };
    let call = |id, args: &[u32]| Operation::Intrinsic {
        intrinsic: intrinsic(id),
        args: args.iter().copied().map(value).collect(),
    };
    let maximum = || {
        if wide {
            Operation::NatBig(vec![u64::MAX])
        } else {
            Operation::Nat(u64::from(u32::MAX))
        }
    };
    let mut program = fir::Program::new(
        function(0),
        Vec::new(),
        Vec::new(),
        intrinsics,
        vec![
            fir::Function {
                id: function(0),
                parameters: Vec::new(),
                parameter_ownership: Vec::new(),
                result: Nat,
                result_ownership: flbc::CallableResultOwnership::OwnedOrScalar,
                blocks: vec![Block {
                    id: BlockId::new(0),
                    bindings: vec![
                        binding(0, Nat, maximum()),
                        binding(1, word, call(1, &[0])),
                        binding(
                            2,
                            word,
                            Operation::Call {
                                function: function(1),
                                args: vec![value(1)],
                            },
                        ),
                        binding(3, Nat, call(3, &[2])),
                    ],
                    terminator: Terminator::Return { value: value(3) },
                }],
            },
            fir::Function {
                id: function(1),
                parameters: vec![word],
                parameter_ownership: vec![Borrowed],
                result: word,
                result_ownership: if wide {
                    flbc::CallableResultOwnership::Owned
                } else {
                    flbc::CallableResultOwnership::Scalar
                },
                blocks: vec![Block {
                    id: BlockId::new(0),
                    bindings: vec![
                        binding(1, Nat, Operation::Nat(2)),
                        binding(2, word, call(1, &[1])),
                        binding(3, word, call(0, &[0, 2])),
                        binding(4, Nat, Operation::Nat(5)),
                        binding(5, word, call(1, &[4])),
                        // The same borrowed word participates in two distinct
                        // native calls, including after a fresh result exists.
                        binding(6, word, call(2, &[0, 5])),
                        binding(7, word, call(4, &[3, 6])),
                    ],
                    terminator: Terminator::Return { value: value(7) },
                }],
            },
        ],
    );
    if captured {
        let closure_type = fir::ClosureTypeId::new(0);
        let result_ownership = program.functions[1].result_ownership;
        program.closure_types.push(fir::ClosureTypeDecl {
            id: closure_type,
            parameters: vec![Nat],
            parameter_ownership: vec![Borrowed],
            result: word,
            result_ownership,
        });
        // Capture a native heap word, then apply the closure after its original
        // register has become dead. The target borrows both its captured word
        // and the Nat used to construct its second arithmetic operand.
        program.functions[1].parameters.push(Nat);
        program.functions[1].parameter_ownership.push(Borrowed);
        program.functions[1].blocks[0].bindings.remove(0);
        program.functions[0].blocks[0].bindings = vec![
            binding(0, Nat, maximum()),
            binding(1, word, call(1, &[0])),
            binding(
                2,
                fir::ValueType::Closure(closure_type),
                Operation::Closure {
                    closure_type,
                    function: function(1),
                    captures: vec![value(1)],
                    capture_ownership: vec![Borrowed],
                },
            ),
            binding(3, Nat, Operation::Nat(2)),
            binding(
                4,
                word,
                Operation::Apply {
                    closure: value(2),
                    args: vec![value(3)],
                    argument_ownership: vec![Borrowed],
                    result_ownership,
                },
            ),
            binding(5, Nat, call(3, &[4])),
        ];
        program.functions[0].blocks[0].terminator = Terminator::Return { value: value(5) };
    }
    fir::validate(program, Default::default()).unwrap()
}

#[test]
fn native_word_calls_box_results_and_unbox_scalar_arguments() {
    for (wide, captured) in [(false, false), (true, false), (false, true), (true, true)] {
        let program = arithmetic_program(wide, captured);
        let compiled = ir::compile(&program, &name("compiled"), CompileLimits::default()).unwrap();
        let scalar = if wide { IrType::UInt64 } else { IrType::UInt32 };
        let boxed = if wide {
            IrType::Object
        } else {
            IrType::TObject
        };
        let mut unboxes = 0;
        let mut boxes = 0;
        for declaration in &compiled.decls {
            let IrDecl::Function { body, .. } = declaration else {
                continue;
            };
            for body in body.bodies() {
                for statement in &body.stmts {
                    match statement {
                        IrStmt::VDecl {
                            ty,
                            expr: IrExpr::Unbox { .. },
                            ..
                        } if ty == &scalar => {
                            unboxes += 1;
                        }
                        IrStmt::VDecl {
                            ty,
                            expr: IrExpr::Box { ty: input, .. },
                            ..
                        } if input == &scalar => {
                            assert_eq!(ty, &boxed, "UInt64 heap boxes must never be tagged values");
                            boxes += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
        assert_eq!(boxes, 6);
        assert_eq!(unboxes, 7);
        assert!(matches!(
            ir::compile(
                &program,
                &name("compiled"),
                CompileLimits {
                    max_work: 8,
                    ..CompileLimits::default()
                }
            ),
            Err(ir::CompileError::Limit)
        ));
    }
}

fn reference_required() -> Option<PathBuf> {
    let Some(lean) = reference() else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference is required"
        );
        eprintln!("SKIP: native word IR compilation consumer requires the pin");
        return None;
    };
    let pin = include_str!("../../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference "))
        .unwrap()
        .split_whitespace()
        .find_map(|field| field.strip_prefix("commit="))
        .unwrap();
    let identity = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(identity.status.success());
    assert_eq!(String::from_utf8(identity.stdout).unwrap().trim(), pin);
    Some(lean)
}

fn directory(label: &str) -> PathBuf {
    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = root.join(format!(
        "native-word-ir-{}-{unique}-{label}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn consume_word_ir(
    lean: &Path,
    dir: &Path,
    label: &str,
    probe: &RuntimeProbe<'_>,
) -> std::process::Output {
    // These primitive signatures need only the environment/interpreter API.
    // Keep the same typed dynamic lookup and original/native/mutant controls
    // without loading Lean's full elaborator and tactic module closure.
    consume_ir_with_imports(
        lean,
        dir,
        label,
        probe,
        "import Lean.Environment\nimport Lean.ImportingFlag",
    )
}

#[test]
fn the_pin_executes_native_word_arithmetic_with_full_width_values() {
    let Some(lean) = reference_required() else {
        return;
    };
    for (wide, captured, expected) in [
        (false, false, "134217726"),
        (true, false, "576460752303423486"),
        (false, true, "134217726"),
        (true, true, "576460752303423486"),
    ] {
        let compiled = ir::compile(
            &arithmetic_program(wide, captured),
            &name("compiled"),
            CompileLimits::default(),
        )
        .unwrap();
        let dir = directory(if wide { "uint64" } else { "uint32" });
        std::fs::write(
            dir.join("NativeIrCase.lean"),
            format!("module\npublic opaque compiled : Nat := {expected}\n"),
        )
        .unwrap();
        let generated = Command::new(&lean)
            .current_dir(&dir)
            .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
            .output()
            .unwrap();
        assert_probe(generated, &dir, "compile", "");
        let original = std::fs::read(dir.join("NativeIrCase.ir")).unwrap();
        let probe = RuntimeProbe {
            ty: "Nat",
            application: "compiled",
            entry: "compiled",
            check_meta: false,
            higher_universe: false,
            heap_call: None,
        };
        let expected = format!("{expected}\n{expected}");
        assert_probe(
            consume_word_ir(&lean, &dir, "original", &probe),
            &dir,
            "original",
            &expected,
        );
        std::fs::write(dir.join("NativeIrCase.ir"), encode(&compiled, &original)).unwrap();
        assert_probe(
            consume_word_ir(&lean, &dir, "native", &probe),
            &dir,
            "native",
            &expected,
        );
        // The unchanged logical companion cannot supply the answer: changing
        // only the native entry must change the pinned consumer's observation.
        let mut changed = compiled;
        let IrDecl::Function { body, .. } = changed
            .decls
            .iter_mut()
            .find(|decl| decl.name() == &name("compiled"))
            .unwrap()
        else {
            panic!("native entry")
        };
        *body = IrBody {
            stmts: vec![IrStmt::VDecl {
                x: 1,
                ty: IrType::TObject,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(99))),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
        };
        std::fs::write(dir.join("NativeIrCase.ir"), encode(&changed, &original)).unwrap();
        assert_probe(
            consume_word_ir(&lean, &dir, "changed", &probe),
            &dir,
            "changed",
            "99\n99",
        );
    }
}

#[test]
fn boxed_native_word_replay_releases_every_temporary_and_capture() {
    const CHILD: &str = "FLN_WORD_OWNERSHIP_CHILD";
    if std::env::var_os(CHILD).is_none() {
        // Ownership-shadow state is process-global. A private invocation
        // keeps unrelated parallel integration tests outside this recording.
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "words::boxed_native_word_replay_releases_every_temporary_and_capture",
                "--test-threads=1",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{} {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    use fln_rt::obj::shadow;
    for (wide, expected) in [(false, "134217726"), (true, "576460752303423486")] {
        for captured in [false, true] {
            let program = arithmetic_program(wide, captured);
            let lowered = fir::lower_to_flbc_with_ownership(&program, Default::default()).unwrap();
            shadow::enable();
            for _ in 0..32 {
                let result =
                    fln_vm::interpreter::execute(lowered.program(), Default::default(), None)
                        .into_complete()
                        .unwrap();
                let VmExit::Returned(returned) = &result else {
                    panic!("native word replay must return")
                };
                assert_eq!(
                    fln_vm::interpreter::nat_decimal(&returned.value).as_deref(),
                    Some(expected)
                );
                drop(result);
            }
            let (events, live) = shadow::disable_and_drain();
            assert_eq!(
                live, 0,
                "boxed word temporaries and captures must be released"
            );
            assert!(!events.iter().any(|event| matches!(
                event.kind,
                shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
            )));
            if wide || captured {
                // UInt32 arithmetic without a closure uses only immediates;
                // native UInt64 boxes and captured closures must allocate.
                assert!(
                    events
                        .iter()
                        .any(|event| event.kind == shadow::EventKind::Alloc)
                );
            }
        }
    }
}

#[test]
fn the_pin_executes_source_hash_exports_with_checked_word_adapters() {
    let Some(lean) = reference_required() else {
        return;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| lean.parent().unwrap().parent().unwrap().join("lib/lean"));
    let stack = 64 * 1024 * 1024;
    std::thread::Builder::new().stack_size(stack).spawn(move || {
        // Prelude supplies the real opaque hash/mixer and the complete logical
        // UInt64/BitVec/Fin layout. Both source checkers admit the imported
        // environment and every new definition; no name-shaped scalar fixture
        // authorizes this production source path.
        let base = imported_strings(&library, stack, "Init.Prelude");
        let options = KVMap::new();
        let logical_root = base.logical_root(&options);
        for (label, ty, expression, application, known) in [
            (
                "hash", "String -> Nat",
                "fun s => (String.hash s).toBitVec.toFin.val",
                "(compiled \"FrankenLean\", compiled \"λ🙂\")",
                Some(("(18168417062959771867, 1785745366694679329)", "18168417062959771867")),
            ),
            (
                "reuse", "String -> Nat",
                "fun s => let digest := String.hash s; Nat.add digest.toBitVec.toFin.val digest.toBitVec.toFin.val",
                "(compiled \"FrankenLean\", compiled \"λ🙂\")",
                Some(("(36336834125919543734, 3571490733389358658)", "36336834125919543734")),
            ),
            (
                "mix-alias", "String -> Nat",
                "fun s => let digest := String.hash s; (mixHash digest digest).toBitVec.toFin.val",
                "(compiled \"FrankenLean\", compiled \"λ🙂\")",
                None,
            ),
            (
                "capture", "String -> Nat",
                "fun s => let mixer := mixHash (String.hash s); (mixer (String.hash \"salt\")).toBitVec.toFin.val",
                "(compiled \"FrankenLean\", compiled \"λ🙂\")",
                None,
            ),
            (
                "branch", "Bool -> Nat",
                "fun flag => let digest := String.hash \"FrankenLean\"; if flag then digest.toBitVec.toFin.val else (mixHash digest digest).toBitVec.toFin.val",
                "(compiled true, compiled false)",
                None,
            ),
        ] {
            let source = format!("def compiled : {ty} := {expression}");
            let (declaration, checked) = checked_definition(&base, &source);
            let mut no_execution = EngineExecutionLimits::new(Budget::for_stack_bytes(stack));
            no_execution.vm.max_steps = 0;
            let compiled = ir::compile_source_definition(&base, declaration, &options, no_execution, CompileLimits::default())
                .unwrap_or_else(|error| panic!("{label}: {error:?}"))
                .into_complete().unwrap();
            assert_definition_admission(&base, &checked, &compiled, &options);
            assert_eq!(base.logical_root(&options), logical_root);
            for required in ["String.hash", "UInt64.toNat"] {
                assert!(compiled.module.decls.iter().any(|declaration| {
                    let IrDecl::Function { body, .. } = declaration else { return false };
                    body.bodies().iter().any(|body| body.stmts.iter().any(|statement| {
                        matches!(statement, IrStmt::VDecl { expr: IrExpr::Fap { function, .. }, .. } if function == &name(required))
                    }))
                }), "{label}: the compiled body must call {required}");
            }
            let dir = directory(label);
            std::fs::write(dir.join("NativeIrCase.lean"), format!("module\npublic opaque compiled : {ty} := {expression}\n")).unwrap();
            let generated = Command::new(&lean).current_dir(&dir)
                .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"]).output().unwrap();
            assert_probe(generated, &dir, "compile", "");
            let original = std::fs::read(dir.join("NativeIrCase.ir")).unwrap();
            // The file read creates a fresh heap String. Reusing it after the
            // native hash call observes the caller's still-live borrowed owner.
            std::fs::write(dir.join("heap-input.txt"), "FrankenLean").unwrap();
            let probe = RuntimeProbe { ty, application, entry: "compiled", check_meta: false, higher_universe: false, heap_call: (ty == "String -> Nat").then_some("compiled saved") };
            let oracle = consume_word_ir(&lean, &dir, "original", &probe);
            assert!(oracle.status.success(), "{label}: {} {}", String::from_utf8_lossy(&oracle.stdout), String::from_utf8_lossy(&oracle.stderr));
            let expected = String::from_utf8(oracle.stdout.clone()).unwrap().trim().to_owned();
            assert!(!expected.is_empty());
            if let Some((known, heap)) = known {
                assert_eq!(expected, format!("{known}\n{known}\n({heap}, \"FrankenLean\")"));
            }
            assert_probe(oracle, &dir, "original", &expected);
            std::fs::write(dir.join("NativeIrCase.ir"), encode(&compiled.module, &original)).unwrap();
            assert_probe(consume_word_ir(&lean, &dir, "native", &probe), &dir, "native", &expected);
        }
    }).unwrap().join().unwrap();
}

#[test]
fn the_pin_executes_multiargument_string_length_exports_and_preserves_heap_inputs() {
    let Some(lean) = reference_required() else {
        return;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| lean.parent().unwrap().parent().unwrap().join("lib/lean"));
    let stack = 64 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            // Use the actual checked String models and externally imported
            // attributes, not handwritten approximations of their ABI.
            let base = imported_strings(&library, stack, "Init.Data.String.Length");
            let options = KVMap::new();
            let original_root = base.logical_root(&options);
            for (label, native, expression, application, heap_call, reduced) in [
                (
                    "scalar-length",
                    "String.length",
                    "fun s n => Nat.add (String.length s) n",
                    "(compiled \"Hi\" 40, compiled \"λ🙂\" 40)",
                    "compiled saved 40",
                    false,
                ),
                (
                    "byte-length",
                    "String.utf8ByteSize",
                    "fun s n => Nat.add (String.utf8ByteSize s) n",
                    "(compiled \"Hi\" 40, compiled \"λ🙂\" 36)",
                    "compiled saved 36",
                    false,
                ),
                (
                    "discarded-length",
                    "String.length",
                    "fun s n => let ignored := String.length s; n",
                    "(compiled \"Hi\" 42, compiled \"λ🙂\" 42)",
                    "compiled saved 42",
                    true,
                ),
            ] {
                let ty = "String -> Nat -> Nat";
                let source = format!("def compiled : {ty} := {expression}");
                let (declaration, checked) = checked_definition(&base, &source);
                let mut no_execution = EngineExecutionLimits::new(Budget::for_stack_bytes(stack));
                no_execution.vm.max_steps = 0;
                let compiled = ir::compile_source_definition(
                    &base, declaration, &options, no_execution, CompileLimits::default()
                )
                .unwrap_or_else(|error| panic!("{label}: {error:?}"))
                .into_complete()
                .unwrap();
                assert_definition_admission(&base, &checked, &compiled, &options);
                assert_eq!(base.logical_root(&options), original_root);
                assert_eq!(
                    compiled.module.decls.iter().any(|decl| {
                        decl.name() == &name("compiled._redArg")
                    }),
                    reduced,
                    "{label}: exact source ReduceArity"
                );
                if !reduced {
                    assert!(compiled.module.decls.iter().any(|declaration| {
                        let IrDecl::Function { body, .. } = declaration else { return false };
                        body.bodies().iter().any(|body| body.stmts.iter().any(|stmt| {
                            matches!(stmt, IrStmt::VDecl {
                                expr: IrExpr::Fap { function, .. }, ..
                            } if function == &name(native))
                        }))
                    }), "{label}: native length call must survive");
                }
                let dir = directory(label);
                std::fs::write(
                    dir.join("NativeIrCase.lean"),
                    format!("module\npublic opaque compiled : {ty} := {expression}\n"),
                ).unwrap();
                assert_probe(
                    Command::new(&lean).current_dir(&dir)
                        .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
                        .output().unwrap(),
                    &dir, "compile", ""
                );
                let original = std::fs::read(dir.join("NativeIrCase.ir")).unwrap();
                std::fs::write(dir.join("heap-input.txt"), "λ🙂").unwrap();
                let probe = RuntimeProbe {
                    ty, application, entry: "compiled", check_meta: false,
                    higher_universe: false, heap_call: Some(heap_call),
                };
                let expected = "(42, 42)\n(42, 42)\n(42, \"λ🙂\")";
                assert_probe(
                    consume_word_ir(&lean, &dir, "original", &probe),
                    &dir, "original", expected
                );
                std::fs::write(
                    dir.join("NativeIrCase.ir"),
                    encode(&compiled.module, &original)
                ).unwrap();
                assert_probe(
                    consume_word_ir(&lean, &dir, "native", &probe),
                    &dir, "native", expected
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn the_pin_executes_binary_string_predicates_and_preserves_borrowed_aliases() {
    let Some(lean) = reference_required() else {
        return;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| lean.parent().unwrap().parent().unwrap().join("lib/lean"));
    let stack = 64 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            let base = imported_strings(&library, stack, "Init.Data.String.Length");
            let options = KVMap::new();
            let original_root = base.logical_root(&options);
            for (label, native, expression, application, heap_call) in [
                (
                    "dec-equality",
                    "String.decEq",
                    "fun x y => String.decEq x y",
                    "(compiled \"α\" \"α\", compiled \"α\" \"β\")",
                    "compiled saved saved",
                ),
                (
                    "prefix",
                    "String.Internal.isPrefixOf",
                    "fun x y => String.Internal.isPrefixOf x y",
                    "(compiled \"α\" \"αβ\", compiled \"β\" \"αβ\")",
                    "compiled saved (saved ++ \"β\")",
                ),
            ] {
                let ty = "String -> String -> Bool";
                let source = format!("def compiled : {ty} := {expression}");
                let (declaration, checked) = checked_definition(&base, &source);
                let mut limits = EngineExecutionLimits::new(Budget::for_stack_bytes(stack));
                limits.vm.max_steps = 0;
                let compiled = ir::compile_source_definition(
                    &base, declaration, &options, limits, CompileLimits::default()
                )
                .unwrap_or_else(|error| panic!("{label}: {error:?}"))
                .into_complete()
                .unwrap();
                assert_definition_admission(&base, &checked, &compiled, &options);
                assert_eq!(base.logical_root(&options), original_root);
                for (left, right, expected) in [
                    ("\"α\"", "\"α\"", true),
                    ("\"α\"", "\"β\"", false),
                    ("\"α\"", "\"αβ\"", label == "prefix"),
                ] {
                    let source = format!("def result : Bool := compiled {left} {right}");
                    let executed = checked
                        .execute_source_definitions(
                            &[source.as_bytes()],
                            &options,
                            EngineExecutionLimits::new(Budget::for_stack_bytes(stack)),
                        )
                        .unwrap_or_else(|error| panic!("{label}: {source}: {error:?}"))
                        .into_complete()
                        .unwrap();
                    let VmExit::Returned(result) = &executed.executions[0].exit else {
                        panic!("{label}: source predicate application");
                    };
                    assert!(result.value.is_scalar());
                    assert_eq!(result.value.unbox(), usize::from(expected));
                }
                let IrDecl::Function { params, result, .. } = compiled
                    .module.decls.iter()
                    .find(|declaration| declaration.name() == &name("compiled"))
                    .unwrap() else { panic!("public binary String predicate") };
                assert_eq!(params.len(), 2);
                assert!(params.iter().all(|p| p.ty == IrType::Object));
                assert_eq!(*result, IrType::UInt8);
                assert!(!compiled.module.decls.iter().any(|declaration| {
                    declaration.name() == &name("compiled._redArg")
                }));
                assert!(compiled.module.decls.iter().any(|declaration| {
                    let IrDecl::Function { body, .. } = declaration else { return false };
                    body.bodies().iter().any(|body| body.stmts.iter().any(|stmt| {
                        matches!(stmt, IrStmt::VDecl {
                            expr: IrExpr::Fap { function, .. }, ..
                        } if function == &name(native))
                    }))
                }), "{label}: native function must be emitted");
                let dir = directory(label);
                std::fs::write(
                    dir.join("NativeIrCase.lean"),
                    format!("module\npublic opaque compiled : {ty} := {expression}\n")
                ).unwrap();
                assert_probe(
                    Command::new(&lean).current_dir(&dir)
                        .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
                        .output().unwrap(),
                    &dir, "compile", "",
                );
                let original = std::fs::read(dir.join("NativeIrCase.ir")).unwrap();
                std::fs::write(dir.join("heap-input.txt"), "α").unwrap();
                let probe = RuntimeProbe {
                    ty,
                    application,
                    entry: "compiled",
                    check_meta: false,
                    higher_universe: false,
                    heap_call: Some(heap_call),
                };
                let expected = "(true, false)\n(true, false)\n(true, \"α\")";
                assert_probe(
                    consume_word_ir(&lean, &dir, "original", &probe),
                    &dir, "original", expected,
                );
                std::fs::write(
                    dir.join("NativeIrCase.ir"),
                    encode(&compiled.module, &original),
                ).unwrap();
                assert_probe(
                    consume_word_ir(&lean, &dir, "native", &probe),
                    &dir, "native", expected,
                );
                // Keep the logical definition and its companion constant:
                // mutating the emitted native public entry must be visible.
                let mut changed = compiled.module;
                let IrDecl::Function { params, body, .. } = changed
                    .decls.iter_mut()
                    .find(|declaration| declaration.name() == &name("compiled"))
                    .unwrap() else { panic!("public source entry") };
                replace_boolean_result(params, body, IrType::UInt8, false);
                std::fs::write(
                    dir.join("NativeIrCase.ir"),
                    encode(&changed, &original),
                ).unwrap();
                assert_probe(
                    consume_word_ir(&lean, &dir, "mutated", &probe),
                    &dir, "mutated",
                    "(false, false)\n(false, false)\n(false, \"α\")",
                );

            for source in [
                "def compiled (x y : String) : Bool := String.decEq x x",
                "def compiled (x y : String) : Bool := String.Internal.isPrefixOf x x",
                "def compiled (x y : String) : Bool := String.Internal.isPrefixOf x \"\"",
            ] {
                let (declaration, _) = checked_definition(&base, source);
                let refused = ir::compile_source_definition(
                    &base,
                    declaration,
                    &options,
                    EngineExecutionLimits::new(Budget::for_stack_bytes(stack)),
                    CompileLimits::default(),
                );
                assert!(
                    matches!(
                        refused,
                        Err(ir::DefinitionCompileError::Ir(
                            ir::CompileError::Unsupported {
                                what: "specializable source arithmetic"
                            }
                        ))
                    ),
                    "repeated or constant String operands must not claim a reduced ABI: {source}"
                );
                assert_eq!(base.logical_root(&options), original_root);
            }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
