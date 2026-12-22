//! Bounded word literals and pinned Name hashing through native boxed closures.

#![forbid(unsafe_code)]

use fln::imported_ir::modules::{ModuleArtifacts, ModuleLoadError, ModuleLoadLimits};
use fln::imported_ir::{
    CompiledCallableIr, IrExecutionError, IrExecutionLimits, VerifiedPartition, compile_callable,
};
use fln_comp::flbc;
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_hash::ir_graph::GraphClass;
use fln_olean::ir::{IrArg, IrBody, IrDecl, IrExpr, IrModule, IrParam, IrStmt, IrTerminal, IrType};
use fln_rt::obj::Obj;
use fln_vm::interpreter::{ExecutionLimits, VmExit, execute_function, nat_decimal};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

#[derive(Clone, Copy)]
struct WordLiteral {
    family: &'static str,
    constructor: &'static str,
    scalar: &'static IrType,
    boxed: &'static IrType,
    natural: &'static IrType,
    maximum: u64,
}

const WORD_LITERALS: [WordLiteral; 5] = [
    WordLiteral {
        family: "UInt8",
        constructor: "UInt8.ofNatLT",
        scalar: &IrType::UInt8,
        boxed: &IrType::Tagged,
        natural: &IrType::Tagged,
        maximum: u8::MAX as u64,
    },
    WordLiteral {
        family: "UInt16",
        constructor: "UInt16.ofNatLT",
        scalar: &IrType::UInt16,
        boxed: &IrType::Tagged,
        natural: &IrType::Tagged,
        maximum: u16::MAX as u64,
    },
    WordLiteral {
        family: "UInt32",
        constructor: "UInt32.ofNatLT",
        scalar: &IrType::UInt32,
        boxed: &IrType::TObject,
        natural: &IrType::TObject,
        maximum: u32::MAX as u64,
    },
    WordLiteral {
        family: "UInt64",
        constructor: "UInt64.ofNatLT",
        scalar: &IrType::UInt64,
        boxed: &IrType::Object,
        natural: &IrType::TObject,
        maximum: u64::MAX,
    },
    WordLiteral {
        family: "USize",
        constructor: "USize.ofNatLT",
        scalar: &IrType::USize,
        boxed: &IrType::TObject,
        natural: &IrType::TObject,
        maximum: usize::MAX as u64,
    },
];

const CHARACTER_LITERAL: WordLiteral = WordLiteral {
    // Char's runtime representation is the UInt32 field; validity is erased.
    family: "UInt32",
    constructor: "Char.ofNatAux",
    scalar: &IrType::UInt32,
    boxed: &IrType::TObject,
    natural: &IrType::TObject,
    maximum: 0x10ffff,
};

#[derive(Debug, Clone, Copy)]
enum WordCall {
    Direct,
    Boxed,
    Partial(usize),
}

fn word_literal_caller(word: WordLiteral, style: WordCall, proof: IrArg) -> IrDecl {
    let bind = |x, ty, expr| IrStmt::VDecl { x, ty, expr };
    let call = |function, args| IrExpr::Fap {
        function: name(function),
        args,
    };
    let var = IrArg::Var;
    let primitive = word.constructor;
    let boxed = format!("{primitive}._boxed");
    let to_nat = format!("{}.toNat", word.family);
    let mut stmts = Vec::new();
    let result = if !matches!(style, WordCall::Direct) {
        if let WordCall::Partial(captured) = style {
            stmts.push(bind(
                2,
                IrType::Object,
                IrExpr::Pap {
                    function: name(&boxed),
                    args: if captured == 0 { vec![] } else { vec![var(1)] },
                },
            ));
        }
        // Even after capturing the Nat, the proof is still pending. Reusing
        // this closure verifies both saturation and borrowed-Nat ownership.
        for x in [3, 6] {
            stmts.push(bind(
                x,
                word.boxed.clone(),
                match style {
                    WordCall::Boxed => call(&boxed, vec![var(1), proof]),
                    WordCall::Partial(captured) => IrExpr::Ap {
                        x: 2,
                        args: if captured == 0 {
                            vec![var(1), proof]
                        } else {
                            vec![proof]
                        },
                    },
                    WordCall::Direct => unreachable!(),
                },
            ));
            stmts.push(bind(x + 1, word.scalar.clone(), IrExpr::Unbox { x }));
            stmts.push(bind(
                x + 2,
                word.natural.clone(),
                call(&to_nat, vec![var(x + 1)]),
            ));
        }
        stmts.push(bind(
            9,
            IrType::TObject,
            call("Nat.add", vec![var(5), var(8)]),
        ));
        stmts.push(bind(
            10,
            IrType::TObject,
            call("Nat.add", vec![var(9), var(1)]),
        ));
        10
    } else {
        stmts.push(bind(
            2,
            word.scalar.clone(),
            call(primitive, vec![var(1), proof]),
        ));
        stmts.push(bind(3, word.natural.clone(), call(&to_nat, vec![var(2)])));
        stmts.push(bind(
            4,
            IrType::TObject,
            call("Nat.add", vec![var(3), var(1)]),
        ));
        stmts.push(bind(
            5,
            IrType::TObject,
            call("Nat.add", vec![var(4), var(1)]),
        ));
        5
    };
    IrDecl::Function {
        name: name("NativeWordProbe.main"),
        params: vec![IrParam {
            x: 1,
            borrow: false,
            ty: IrType::TObject,
        }],
        result: IrType::TObject,
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(var(result))),
        },
        sorry_dep: None,
    }
}

fn compile_word_literal(
    partition: &VerifiedPartition,
    declarations: &[IrDecl],
    caller: IrDecl,
) -> Result<CompiledCallableIr, IrExecutionError> {
    let mut decls = declarations.to_vec();
    decls.push(caller);
    compile_callable(
        &[IrModule {
            decls,
            ..IrModule::default()
        }],
        &name("NativeWordProbe.main"),
        partition,
        &BTreeSet::from([name("NativeWordProbe.main")]),
        IrExecutionLimits::default(),
    )
}

fn check_word_literal_bridge(
    partition: &VerifiedPartition,
    declarations: &[IrDecl],
    word: WordLiteral,
) {
    for style in [
        WordCall::Direct,
        WordCall::Boxed,
        WordCall::Partial(0),
        WordCall::Partial(1),
    ] {
        let caller = word_literal_caller(word, style, IrArg::Erased);
        let compiled = compile_word_literal(partition, declarations, caller.clone()).unwrap();
        assert_eq!(compiled.reference_functions().len(), 1);
        assert!(
            compiled
                .native_externs()
                .iter()
                .any(|row| row == &format!("extern:{}", word.constructor))
        );
        let bytes =
            flbc::encode_canonical(compiled.program(), flbc::CodecLimits::default()).unwrap();
        let replay = flbc::decode_canonical(&bytes, flbc::CodecLimits::default()).unwrap();
        assert_eq!(
            flbc::encode_canonical(&replay, flbc::CodecLimits::default()).unwrap(),
            bytes
        );
        for value in [0, 1, word.maximum / 2 + 1, word.maximum - 1, word.maximum] {
            for program in [compiled.program(), &replay] {
                let outcome = execute_function(
                    program,
                    compiled.entry_function(),
                    vec![Obj::mk_mpz(&[value], false)],
                    ExecutionLimits::default(),
                    None,
                );
                let Outcome::Complete(VmExit::Returned(value_out)) = outcome else {
                    panic!("{} {style:?}, value={value}: {outcome:?}", word.constructor)
                };
                assert_eq!(
                    nat_decimal(&value_out.value).as_deref(),
                    Some((u128::from(value) * 3).to_string().as_str())
                );
            }
        }
        let selected = usize::from(!matches!(style, WordCall::Direct));
        for slot in 0..2 {
            for borrowing in [false, true] {
                let mut wrong = declarations.to_vec();
                let (IrDecl::Function { params, .. } | IrDecl::Extern { params, .. }) =
                    &mut wrong[selected];
                if borrowing {
                    params[slot].borrow = !params[slot].borrow;
                } else {
                    params[slot].ty = if params[slot].ty == IrType::Erased {
                        IrType::TObject
                    } else {
                        IrType::Erased
                    };
                }
                assert!(matches!(
                    compile_word_literal(partition, &wrong, caller.clone()),
                    Err(IrExecutionError::NativeContract { .. })
                ));
            }
        }
        for wrong_result in [false, true] {
            let mut wrong = declarations.to_vec();
            let (IrDecl::Function { params, result, .. } | IrDecl::Extern { params, result, .. }) =
                &mut wrong[selected];
            if wrong_result {
                *result = if *word.scalar == IrType::UInt32 {
                    IrType::UInt64
                } else {
                    IrType::UInt32
                };
            } else if !matches!(style, WordCall::Direct) {
                params.pop();
            } else {
                params.push(IrParam {
                    x: 3,
                    borrow: false,
                    ty: IrType::Erased,
                });
            }
            assert!(matches!(
                compile_word_literal(partition, &wrong, caller.clone()),
                Err(IrExecutionError::NativeContract { .. })
            ));
        }
    }
    for proof in [IrArg::Var(1), IrArg::Var(999)] {
        assert!(matches!(
            compile_word_literal(
                partition,
                declarations,
                word_literal_caller(word, WordCall::Direct, proof)
            ),
            Err(IrExecutionError::Unsupported {
                form: "unreviewed native erased operand",
                ..
            })
        ));
    }
    let mut raw_partial = word_literal_caller(word, WordCall::Partial(1), IrArg::Erased);
    let IrDecl::Function { body, .. } = &mut raw_partial else {
        unreachable!()
    };
    let IrStmt::VDecl {
        expr: IrExpr::Pap { function, args },
        ..
    } = &mut body.stmts[0]
    else {
        unreachable!()
    };
    *function = name(word.constructor);
    args.push(IrArg::Erased);
    assert!(matches!(
        compile_word_literal(partition, declarations, raw_partial),
        Err(IrExecutionError::Unsupported {
            form: "first-class erased native primitive",
            ..
        })
    ));
}

#[test]
fn live_pinned_name_hash_direct_and_closure_match_reference_and_replay() {
    let Some(reference) = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required for native Name hashing"
        );
        eprintln!("SKIP: native Name hash oracle requires FLN_REFERENCE_LEAN");
        return;
    };
    let version = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(version.status.success());
    assert_eq!(
        String::from_utf8(version.stdout).unwrap().trim(),
        fln_olean::format::PIN_COMMIT
    );
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            reference
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .join("lib/lean")
        });
    let partition_file = std::env::var_os("FLN_REFERENCE_PARTITION")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition =
        VerifiedPartition::from_pinned_tsv(&std::fs::read_to_string(partition_file).unwrap())
            .unwrap();
    let hash_name = name("Lean.Name.hash._override");
    assert_eq!(
        partition.classify(&hash_name),
        Some(GraphClass::ToolchainApi)
    );

    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = root.join(format!(
        "name-hash-reference-{}-{unique}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    let source = include_str!("../../fln-olean/fixtures/ir/NativeNameHashModule.lean");
    std::fs::write(directory.join("NativeNameHashModule.lean"), source).unwrap();
    let generated = Command::new(&reference)
        .current_dir(&directory)
        .args([
            "-j1",
            "-o",
            "NativeNameHashModule.olean",
            "NativeNameHashModule.lean",
        ])
        .output()
        .unwrap();
    assert!(
        generated.status.success(),
        "{directory:?}: {}{}",
        String::from_utf8_lossy(&generated.stdout),
        String::from_utf8_lossy(&generated.stderr)
    );
    let entry_module = fln::imported_ir::decode_ir_artifact_with_sig(
        &std::fs::read(directory.join("NativeNameHashModule.ir")).unwrap(),
        Some(&std::fs::read(directory.join("NativeNameHashModule.ir.sig")).unwrap()),
        32 * 1024 * 1024,
    )
    .unwrap();
    let users = entry_module
        .decls
        .iter()
        .map(|decl| decl.name().clone())
        .collect();
    // Resolve the real public import tables. A module label never authorizes
    // a Reference function.
    let loaded = fln::imported_ir::modules::load(
        &[name("NativeNameHashModule")],
        ModuleLoadLimits::default(),
        |module, remaining| {
            let relative = module.to_display_string().replace('.', "/");
            let base = if module == &name("NativeNameHashModule") {
                directory.join(relative)
            } else {
                library.join(relative)
            };
            let mut available = remaining;
            let mut read = |extension| {
                let path = base.with_extension(extension);
                let size = std::fs::metadata(&path).unwrap().len();
                if size > available as u64 {
                    return Err(ModuleLoadError::Limit("name hash oracle artifact bytes"));
                }
                available -= size as usize;
                Ok(std::fs::read(path).unwrap())
            };
            let olean = read("olean")?;
            let ir = base
                .with_extension("ir")
                .exists()
                .then(|| read("ir"))
                .transpose()?;
            let ir_sig = ir
                .as_ref()
                .and_then(|_| {
                    base.with_extension("ir.sig")
                        .exists()
                        .then(|| read("ir.sig"))
                })
                .transpose()?;
            Ok(Some(ModuleArtifacts { olean, ir, ir_sig }))
        },
    )
    .unwrap();
    let hash = loaded
        .modules()
        .iter()
        .flat_map(|module| &module.decls)
        .find(|decl| decl.name() == &hash_name)
        .unwrap();
    let IrDecl::Function { params, result, .. } = hash else {
        panic!("pinned Name.hash override is not a function")
    };
    assert_eq!(params.len(), 1);
    assert!(params[0].borrow);
    assert_eq!(params[0].ty, IrType::TObject);
    assert_eq!(*result, IrType::UInt64);
    for word in WORD_LITERALS.into_iter().chain([CHARACTER_LITERAL]) {
        let word_declarations: Vec<_> = ["", "._boxed"]
            .map(|suffix| {
                let target = name(&format!("{}{suffix}", word.constructor));
                loaded
                    .modules()
                    .iter()
                    .flat_map(|module| &module.decls)
                    .find(|decl| decl.name() == &target)
                    .unwrap()
                    .clone()
            })
            .into_iter()
            .collect();
        check_word_literal_bridge(&partition, &word_declarations, word);
    }

    let mut cases = Vec::new();
    for entry in ["nativeNameHash", "nativeNameHashClosure"] {
        for component in [
            "0",
            "1",
            "18446744073709551615",
            "18446744073709551616",
            "18446744073709551617",
        ] {
            cases.push((entry, vec![component]));
        }
    }
    let mut oracle_source = source.to_owned();
    for (entry, inputs) in &cases {
        oracle_source.push_str(&format!("\n#eval {entry} {}\n", inputs.join(" ")));
    }
    std::fs::write(directory.join("Oracle.lean"), oracle_source).unwrap();
    let oracle = Command::new(&reference)
        .current_dir(&directory)
        .args(["-j1", "Oracle.lean"])
        .output()
        .unwrap();
    assert!(
        oracle.status.success(),
        "{directory:?}: {}{}",
        String::from_utf8_lossy(&oracle.stdout),
        String::from_utf8_lossy(&oracle.stderr)
    );
    let output = String::from_utf8(oracle.stdout).unwrap();
    let expected: Vec<_> = output.lines().collect();
    assert_eq!(expected.len(), cases.len());
    for ((entry, inputs), expected) in cases.into_iter().zip(expected) {
        let arguments: Vec<_> = inputs
            .iter()
            .map(|input| {
                let number = input.parse::<u128>().unwrap();
                Obj::mk_mpz(&[number as u64, (number >> 64) as u64], false)
            })
            .collect();
        let compiled = compile_callable(
            loaded.modules(),
            &name(entry),
            &partition,
            &users,
            IrExecutionLimits::default(),
        )
        .unwrap_or_else(|error| panic!("{entry} {inputs:?}: {error:?}; {directory:?}"));
        assert_eq!(compiled.arity(), arguments.len());
        if entry != "nativeNameHash" {
            assert!(
                compiled
                    .native_externs()
                    .iter()
                    .any(|row| row == "mirror:Lean.Name.hash._override._boxed")
            );
        }
        assert!(compiled.reference_functions().iter().all(|function| {
            function.name != hash_name && function.name != name("Lean.Name.hash._override._boxed")
        }));
        let bytes =
            flbc::encode_canonical(compiled.program(), flbc::CodecLimits::default()).unwrap();
        let replay = flbc::decode_canonical(&bytes, flbc::CodecLimits::default()).unwrap();
        assert_eq!(
            flbc::encode_canonical(&replay, flbc::CodecLimits::default()).unwrap(),
            bytes
        );
        for program in [compiled.program(), &replay] {
            let outcome = execute_function(
                program,
                compiled.entry_function(),
                arguments.iter().map(Obj::clone_ref).collect(),
                ExecutionLimits::default(),
                None,
            );
            let Outcome::Complete(VmExit::Returned(value)) = outcome else {
                panic!("{entry} {inputs:?}: {outcome:?}; {directory:?}")
            };
            assert_eq!(
                nat_decimal(&value.value).as_deref(),
                Some(expected),
                "{entry} {inputs:?}"
            );
        }
    }
}
