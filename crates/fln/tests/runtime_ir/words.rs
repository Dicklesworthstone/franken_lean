//! Native unsigned words retain every bit across boxed FIR calls and the
//! pinned scalar ABI. Logical source words still require their checked record
//! adapters; only the private native representation crosses these calls.

#![forbid(unsafe_code)]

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
        let mut has_full_word = false;
        for declaration in &compiled.decls {
            let IrDecl::Function { body, .. } = declaration else {
                continue;
            };
            for body in body.bodies() {
                for statement in &body.stmts {
                    match statement {
                        IrStmt::VDecl {
                            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(u64::MAX))),
                            ..
                        } => has_full_word = true,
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
        assert_eq!(has_full_word, wide);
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
        let original = ReferenceIr::read(&dir);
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
            let original = ReferenceIr::read(&dir);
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
                    "fun s n => let _ignored := String.length s; n",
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
                    &base,
                    declaration,
                    &options,
                    no_execution,
                    CompileLimits::default(),
                )
                .unwrap_or_else(|error| panic!("{label}: {error:?}"))
                .into_complete()
                .unwrap();
                assert_definition_admission(&base, &checked, &compiled, &options);
                assert_eq!(base.logical_root(&options), original_root);
                assert_eq!(
                    compiled
                        .module
                        .decls
                        .iter()
                        .any(|decl| { decl.name() == &name("compiled._redArg") }),
                    reduced,
                    "{label}: exact source ReduceArity"
                );
                if !reduced {
                    assert!(
                        compiled.module.decls.iter().any(|declaration| {
                            let IrDecl::Function { body, .. } = declaration else {
                                return false;
                            };
                            body.bodies().iter().any(|body| {
                                body.stmts.iter().any(|stmt| {
                                    matches!(stmt, IrStmt::VDecl {
                                expr: IrExpr::Fap { function, .. }, ..
                            } if function == &name(native))
                                })
                            })
                        }),
                        "{label}: native length call must survive"
                    );
                }
                let dir = directory(label);
                std::fs::write(
                    dir.join("NativeIrCase.lean"),
                    format!("module\npublic opaque compiled : {ty} := {expression}\n"),
                )
                .unwrap();
                assert_probe(
                    Command::new(&lean)
                        .current_dir(&dir)
                        .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
                        .output()
                        .unwrap(),
                    &dir,
                    "compile",
                    "",
                );
                let original = ReferenceIr::read(&dir);
                std::fs::write(dir.join("heap-input.txt"), "λ🙂").unwrap();
                let probe = RuntimeProbe {
                    ty,
                    application,
                    entry: "compiled",
                    check_meta: false,
                    higher_universe: false,
                    heap_call: Some(heap_call),
                };
                let expected = "(42, 42)\n(42, 42)\n(42, \"λ🙂\")";
                assert_probe(
                    consume_word_ir(&lean, &dir, "original", &probe),
                    &dir,
                    "original",
                    expected,
                );
                std::fs::write(
                    dir.join("NativeIrCase.ir"),
                    encode(&compiled.module, &original),
                )
                .unwrap();
                assert_probe(
                    consume_word_ir(&lean, &dir, "native", &probe),
                    &dir,
                    "native",
                    expected,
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
            // The imported instance returns Decidable (x = y). The pin also
            // rejects the unprojected decision at a Boolean result type.
            let invalid = b"def compiled : String -> String -> Bool := fun x y => String.decEq x y";
            let Err(fln::SourceCheckError::Command { error, .. }) = base.check_source_files(
                &[invalid],
                &options,
                fln::SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(stack))),
            ) else {
                panic!("a raw decision cannot inhabit Bool");
            };
            assert!(matches!(
                error.as_ref(),
                fln::EngineExecutionError::Frontend(fln_elab::DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::TypeMismatch { actual, expected }
                    )
                )) if actual.starts_with("Decidable") && expected == "Bool"
            ), "{error:?}");
            for (label, native, expression, application, heap_call) in [
                (
                    "dec-equality",
                    "String.decEq",
                    "fun x y => @Decidable.decide (x = y) (String.decEq x y)",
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
                let original = ReferenceIr::read(&dir);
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
            }

            for source in [
                "def compiled (x y : String) : Bool := @Decidable.decide (x = x) (String.decEq x x)",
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
        })
        .unwrap()
        .join()
        .unwrap();
}

fn floating_program(
    wide: bool,
    captured: bool,
    operation: &str,
    left_bits: u64,
    right_bits: u64,
) -> fir::ValidatedProgram {
    use fir::ValueType::{Float, Float32, Nat, UInt32, UInt64};
    use fir::{Binding, Block, BlockId, FunctionId, IntrinsicId, Operation, Terminator, ValueId};
    use flbc::ArgumentOwnership::{Borrowed, Scalar};

    let (float, word, family, integer) = if wide {
        (Float, UInt64, "Float", "UInt64")
    } else {
        (Float32, UInt32, "Float32", "UInt32")
    };
    let value = ValueId::new;
    let function = FunctionId::new;
    let intrinsic = IntrinsicId::new;
    let mut intrinsics = Vec::new();
    for (row, arguments, ownership, result, result_ownership) in [
        (
            format!("extern:{integer}.ofNat"),
            vec![Nat],
            vec![Borrowed],
            word,
            flbc::ResultOwnership::Scalar,
        ),
        (
            format!("extern:{family}.ofBits"),
            vec![word],
            vec![Scalar],
            float,
            flbc::ResultOwnership::Scalar,
        ),
        (
            format!(
                "extern:{family}.{}",
                if operation == "identity" {
                    "add"
                } else {
                    operation
                }
            ),
            vec![float; 2],
            vec![Scalar; 2],
            float,
            flbc::ResultOwnership::Scalar,
        ),
        (
            format!("extern:{family}.toBits"),
            vec![float],
            vec![Scalar],
            word,
            flbc::ResultOwnership::Scalar,
        ),
        (
            format!("extern:{integer}.toNat"),
            vec![word],
            vec![Scalar],
            Nat,
            flbc::ResultOwnership::Owned,
        ),
    ] {
        intrinsics.push(fir::IntrinsicDecl {
            id: intrinsic(intrinsics.len() as u32),
            row,
            arguments,
            argument_ownership: ownership,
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
    // Source order identifies the five operations below. FIR requires
    // lexical row order, which varies with the selected float operation.
    intrinsics.sort_unstable_by(|left, right| left.row.cmp(&right.row));
    let mut slots = [intrinsic(0); 5];
    for (index, decl) in intrinsics.iter_mut().enumerate() {
        let id = intrinsic(index as u32);
        slots[decl.id.get() as usize] = id;
        decl.id = id;
    }
    let call = |id: usize, args: &[u32]| Operation::Intrinsic {
        intrinsic: slots[id],
        args: args.iter().copied().map(value).collect(),
    };
    let bits = |bits| {
        if bits <= (usize::MAX >> 1) as u64 {
            Operation::Nat(bits)
        } else {
            Operation::NatBig(vec![bits])
        }
    };
    let mut entry = vec![
        binding(0, Nat, bits(left_bits)),
        binding(1, word, call(0, &[0])),
        binding(2, float, call(1, &[1])),
        binding(3, Nat, bits(right_bits)),
        binding(4, word, call(0, &[3])),
        binding(5, float, call(1, &[4])),
    ];
    let closure = fir::ClosureTypeId::new(0);
    let result = if captured {
        entry.push(binding(
            6,
            fir::ValueType::Closure(closure),
            Operation::Closure {
                closure_type: closure,
                function: function(1),
                captures: vec![value(2)],
                capture_ownership: vec![Borrowed],
            },
        ));
        entry.push(binding(
            7,
            float,
            Operation::Apply {
                closure: value(6),
                args: vec![value(5)],
                argument_ownership: vec![Borrowed],
                result_ownership: flbc::CallableResultOwnership::Owned,
            },
        ));
        7
    } else {
        entry.push(binding(
            6,
            float,
            Operation::Call {
                function: function(1),
                args: vec![value(2), value(5)],
            },
        ));
        6
    };
    entry.push(binding(result + 1, word, call(3, &[result])));
    entry.push(binding(result + 2, Nat, call(4, &[result + 1])));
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
                    bindings: entry,
                    terminator: Terminator::Return {
                        value: value(result + 2),
                    },
                }],
            },
            fir::Function {
                id: function(1),
                parameters: vec![float; 2],
                parameter_ownership: vec![Borrowed; 2],
                result: float,
                result_ownership: flbc::CallableResultOwnership::Owned,
                blocks: vec![Block {
                    id: BlockId::new(0),
                    bindings: if operation == "identity" {
                        Vec::new()
                    } else {
                        vec![binding(2, float, call(2, &[0, 1]))]
                    },
                    terminator: Terminator::Return {
                        value: value(if operation == "identity" { 0 } else { 2 }),
                    },
                }],
            },
        ],
    );
    if captured {
        program.closure_types.push(fir::ClosureTypeDecl {
            id: closure,
            parameters: vec![float],
            parameter_ownership: vec![Borrowed],
            result: float,
            result_ownership: flbc::CallableResultOwnership::Owned,
        });
    }
    fir::validate(program, Default::default()).unwrap()
}

// Independent IEEE-754 bit patterns: arithmetic, signed zero, subnormal,
// infinity, precision boundaries and the pin's public NaN normalization.
fn floating_cases(wide: bool) -> [(&'static str, u64, u64, u64); 11] {
    if wide {
        let left = 0x3ff8_0000_0000_0000;
        let right = 0x4002_0000_0000_0000;
        [
            ("add", left, right, 0x400e_0000_0000_0000),
            ("sub", left, right, 0xbfe8_0000_0000_0000),
            ("mul", left, right, 0x400b_0000_0000_0000),
            ("div", left, right, 0x3fe5_5555_5555_5555),
            (
                "pow",
                2.0_f64.to_bits(),
                3.0_f64.to_bits(),
                8.0_f64.to_bits(),
            ),
            ("div", 0, 0, 0x7ff8_0000_0000_0000),
            ("identity", 0x8000_0000_0000_0000, 0, 0x8000_0000_0000_0000),
            ("identity", 1, 0, 1),
            ("identity", 0x7ff0_0000_0000_0000, 0, 0x7ff0_0000_0000_0000),
            ("identity", 0xfff0_0000_0000_0042, 0, 0x7ff8_0000_0000_0000),
            (
                "add",
                0x4340_0000_0000_0000,
                0x3ff0_0000_0000_0000,
                0x4340_0000_0000_0000,
            ),
        ]
    } else {
        [
            ("add", 0x3fc0_0000, 0x4010_0000, 0x4070_0000),
            ("sub", 0x3fc0_0000, 0x4010_0000, 0xbf40_0000),
            ("mul", 0x3fc0_0000, 0x4010_0000, 0x4058_0000),
            ("div", 0x3fc0_0000, 0x4010_0000, 0x3f2a_aaab),
            ("pow", 0x4000_0000, 0x4040_0000, 0x4100_0000),
            ("div", 0, 0, 0x7fc0_0000),
            ("identity", 0x8000_0000, 0, 0x8000_0000),
            ("identity", 1, 0, 1),
            ("identity", 0x7f80_0000, 0, 0x7f80_0000),
            ("identity", 0xff80_0042, 0, 0x7fc0_0000),
            ("add", 0x4b80_0000, 0x3f80_0000, 0x4b80_0000),
        ]
    }
}

#[test]
fn native_float_calls_preserve_owned_heap_boxes_and_work_limits() {
    for wide in [false, true] {
        for captured in [false, true] {
            for (operation, left, right, _) in floating_cases(wide) {
                let program = floating_program(wide, captured, operation, left, right);
                let compiled =
                    ir::compile(&program, &name("compiled"), CompileLimits::default()).unwrap();
                let scalar = if wide { IrType::Float } else { IrType::Float32 };
                let mut boxes = 0;
                let mut unboxes = 0;
                for declaration in &compiled.decls {
                    let IrDecl::Function { body, .. } = declaration else {
                        continue;
                    };
                    for body in body.bodies() {
                        for statement in &body.stmts {
                            match statement {
                                IrStmt::VDecl {
                                    ty,
                                    expr: IrExpr::Box { ty: input, .. },
                                    ..
                                } if input == &scalar => {
                                    assert_eq!(ty, &IrType::Object);
                                    boxes += 1;
                                }
                                IrStmt::VDecl {
                                    ty,
                                    expr: IrExpr::Unbox { .. },
                                    ..
                                } if ty == &scalar => unboxes += 1,
                                _ => {}
                            }
                        }
                    }
                }
                assert!(boxes >= 2 && unboxes > 0);
                assert!(matches!(
                    ir::compile(
                        &program,
                        &name("compiled"),
                        CompileLimits {
                            max_work: 8,
                            ..CompileLimits::default()
                        },
                    ),
                    Err(ir::CompileError::Limit)
                ));
            }
        }
    }
}

#[test]
fn boxed_float_replay_releases_arithmetic_results_and_borrowed_captures() {
    const CHILD: &str = "FLN_FLOAT_IR_OWNERSHIP_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "words::boxed_float_replay_releases_arithmetic_results_and_borrowed_captures",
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
    for wide in [false, true] {
        for captured in [false, true] {
            for (operation, left, right, expected) in floating_cases(wide) {
                let program = floating_program(wide, captured, operation, left, right);
                let lowered =
                    fir::lower_to_flbc_with_ownership(&program, Default::default()).unwrap();
                let expected = expected.to_string();
                shadow::enable();
                for _ in 0..4 {
                    let result =
                        fln_vm::interpreter::execute(lowered.program(), Default::default(), None)
                            .into_complete()
                            .unwrap();
                    let VmExit::Returned(returned) = &result else {
                        panic!("native float replay must return")
                    };
                    assert_eq!(
                        fln_vm::interpreter::nat_decimal(&returned.value).as_deref(),
                        Some(expected.as_str()),
                        "{wide}/{captured}/{operation}"
                    );
                    drop(result);
                }
                let (events, live) = shadow::disable_and_drain();
                assert_eq!(live, 0, "both float widths own heap boxes");
                assert!(!events.iter().any(|event| matches!(
                    event.kind,
                    shadow::EventKind::DoubleRelease | shadow::EventKind::ForeignPointer
                )));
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
fn checked_source_exports_compile_internal_float_arithmetic_without_execution() {
    let base = base();
    let options = KVMap::new();
    let original = base.logical_root(&options);
    let mut no_execution = limits();
    no_execution.vm.max_steps = 0;
    for (ty, expression, expected) in [
        (
            "Nat",
            "UInt64.toNat (Float.toBits (Float.neg (Float.ofBits (UInt64.ofNat 0))))",
            "9223372036854775808",
        ),
        (
            "Nat",
            "UInt32.toNat (Float32.toBits (Float32.neg (Float32.ofBits (UInt32.ofNat 0))))",
            "2147483648",
        ),
        ("Nat", "UInt64.toNat (Float.toUInt64 (1.5 + 2.25))", "3"),
        ("Nat", "UInt32.toNat (Float32.toUInt32 (1.5 + 2.25))", "3"),
        ("Bool", "Float.isNaN (Float.sqrt (-1.0))", "true"),
        ("Bool", "Float32.isFinite (Float32.pow 2.0 3.0)", "true"),
        (
            "Bool",
            "let x : Float := 1.5; let f := fun (y : Float) => x + y; Float.beq (f 2.25) 3.75",
            "true",
        ),
        (
            "Bool",
            "Float32.beq (Float.toFloat32 (Float32.toFloat 1.5)) 1.5",
            "true",
        ),
        (
            "Bool",
            "if (1.5 : Float) < 2.25 then true else false",
            "true",
        ),
        (
            "Bool",
            "if (1.5 : Float32) <= 1.5 then true else false",
            "true",
        ),
    ] {
        let source = format!("def compiled : {ty} := {expression}");
        let (declaration, checked) = checked_definition(&base, &source);
        let compiled = ir::compile_source_definition(
            &base,
            declaration.clone(),
            &options,
            no_execution,
            CompileLimits::default(),
        )
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
        .into_complete()
        .unwrap();
        assert_definition_admission(&base, &checked, &compiled, &options);
        assert!(
            compiled.module.decls.iter().any(|declaration| {
                let IrDecl::Function { body, .. } = declaration else {
                    return false;
                };
                body.bodies().iter().any(|body| {
                    body.stmts.iter().any(|statement| {
                        matches!(
                            statement,
                            IrStmt::VDecl {
                                expr: IrExpr::Box {
                                    ty: IrType::Float | IrType::Float32,
                                    ..
                                },
                                ..
                            }
                        )
                    })
                })
            }),
            "the source float computation must survive native lowering: {source}"
        );
        let result = format!("def result : {ty} := compiled");
        let executed = checked
            .execute_source_definitions(&[result.as_bytes()], &options, limits())
            .unwrap()
            .into_complete()
            .unwrap();
        let VmExit::Returned(value) = &executed.executions[0].exit else {
            panic!("checked source float result")
        };
        if ty == "Nat" {
            assert_eq!(
                fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
                Some(expected)
            );
        } else {
            assert!(value.value.is_scalar());
            assert_eq!(value.value.unbox(), usize::from(expected == "true"));
        }
        assert!(matches!(
            ir::compile_source_definition(
                &base,
                declaration,
                &options,
                no_execution,
                CompileLimits {
                    max_work: 0,
                    ..CompileLimits::default()
                },
            ),
            Err(ir::DefinitionCompileError::Ir(ir::CompileError::Limit))
        ));
        assert_eq!(base.logical_root(&options), original);
    }
}

#[test]
fn the_pin_executes_native_float_ir_and_observes_its_bit_results() {
    let Some(lean) = reference_required() else {
        return;
    };
    for wide in [false, true] {
        for (index, (operation, left, right, expected)) in
            floating_cases(wide).into_iter().enumerate()
        {
            // Alternate direct and captured calls across the independent
            // arithmetic and exceptional-value cases at both precisions.
            let program = floating_program(wide, index % 2 == 0, operation, left, right);
            let compiled =
                ir::compile(&program, &name("compiled"), CompileLimits::default()).unwrap();
            let dir = directory(if wide { "float64" } else { "float32" });
            std::fs::write(
                dir.join("NativeIrCase.lean"),
                format!("module\npublic opaque compiled : Nat := {expected}\n"),
            )
            .unwrap();
            assert_probe(
                Command::new(&lean)
                    .current_dir(&dir)
                    .args(["-j", "1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
                    .output()
                    .unwrap(),
                &dir,
                "compile",
                "",
            );
            let original = ReferenceIr::read(&dir);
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
            // The native entry, rather than its unchanged logical companion,
            // must determine the result observed by the pinned consumer.
            let mut changed = compiled;
            let IrDecl::Function { body, .. } = changed
                .decls
                .iter_mut()
                .find(|declaration| declaration.name() == &name("compiled"))
                .unwrap()
            else {
                panic!("native float entry")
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
}
