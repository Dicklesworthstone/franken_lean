use super::*;
use crate::imported_ir::{IrExecutionOptions, compile_with_stdio};

fn read_lines(getter: &str, boxed: bool, echo: bool) -> IrModule {
    let mut stmts = if boxed {
        vec![
            bind(
                0,
                IrExpr::Pap {
                    function: Name::str(name(getter), "_boxed"),
                    args: vec![],
                },
            ),
            bind(
                1,
                IrExpr::Ap {
                    x: 0,
                    args: vec![IrArg::Erased],
                },
            ),
        ]
    } else {
        vec![bind(
            1,
            IrExpr::Fap {
                function: name(getter),
                args: vec![IrArg::Erased],
            },
        )]
    };
    stmts.push(bind(2, IrExpr::Proj { i: 3, x: 1 }));
    if echo {
        stmts.extend([
            bind(
                3,
                IrExpr::Fap {
                    function: name("IO.getStdout"),
                    args: vec![IrArg::Erased],
                },
            ),
            bind(4, IrExpr::Proj { i: 4, x: 3 }),
        ]);
    }
    let mut lines = Vec::new();
    for index in 0..4 {
        let result = 5 + index * 3;
        stmts.extend([
            bind(
                result,
                IrExpr::Ap {
                    x: 2,
                    args: vec![IrArg::Erased],
                },
            ),
            bind(result + 1, IrExpr::Proj { x: result, i: 0 }),
        ]);
        lines.push(IrArg::Var(result + 1));
        if echo {
            stmts.push(bind(
                result + 2,
                IrExpr::Ap {
                    x: 4,
                    args: vec![IrArg::Var(result + 1), IrArg::Erased],
                },
            ));
        }
    }
    stmts.push(bind(
        17,
        IrExpr::Ctor {
            info: fln_olean::ir::IrCtorInfo {
                name: name("Reader.Lines.mk"),
                cidx: 0,
                size: 4,
                usize: 0,
                ssize: 0,
            },
            args: lines,
        },
    ));
    IrModule {
        decls: vec![IrDecl::Function {
            name: name("Reader.main"),
            params: vec![],
            result: IrType::TObject,
            body: IrBody {
                stmts,
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(17))),
            },
            sorry_dep: None,
        }],
        ..IrModule::default()
    }
}

fn compile_reader(
    module: &IrModule,
    input: Option<&str>,
    output: Option<usize>,
) -> Result<CompiledIr, IrExecutionError> {
    compile_with_stdio(
        std::slice::from_ref(module),
        &name("Reader.main"),
        &[],
        &partition(),
        &BTreeSet::from([name("Reader.main")]),
        IrExecutionOptions {
            capture_output_bytes: output,
            ..IrExecutionOptions::default()
        },
        input,
    )
}

#[test]
fn lines_echo_exact_utf8_and_replay_from_the_start() {
    let input = "α\0🙂\r\nlast";
    for boxed in [false, true] {
        for echo in [false, true] {
            let module = read_lines("IO.getStdin", boxed, echo);
            let program =
                compile_reader(&module, Some(input), echo.then_some(input.len())).unwrap();
            for _ in 0..2 {
                let execution = program.execute(ExecutionLimits::default(), None);
                let Outcome::Complete(VmExit::Returned(value)) = execution.outcome else {
                    panic!("read_lines: {:?}", execution.outcome);
                };
                for (index, expected) in ["α\0🙂\r\n", "last", "", ""].iter().enumerate() {
                    let line = value.value.try_ctor_child(index).unwrap();
                    let bytes = line.try_borrow_string_view().unwrap().3;
                    assert_eq!(bytes.strip_suffix(&[0]).unwrap(), expected.as_bytes());
                }
                assert_eq!(
                    execution
                        .captured_output
                        .as_ref()
                        .map(|o| o.bytes.as_slice()),
                    echo.then_some(input.as_bytes())
                );
            }
        }
    }
}

#[test]
fn input_and_output_are_independent_and_wrong_streams_never_consume_input() {
    let stdin = read_lines("IO.getStdin", false, false);
    assert!(matches!(
        compile_reader(&stdin, None, Some(8)),
        Err(IrExecutionError::Unsupported {
            form: "effectful native call",
            ..
        })
    ));
    let oversized = "x".repeat(fln_vm::interpreter::MAX_REFERENCE_STDIN_BYTES + 1);
    assert!(matches!(
        compile_reader(&stdin, Some(&oversized), None),
        Err(IrExecutionError::Limit("Reference stdin bytes"))
    ));
    for getter in ["IO.getStdout", "IO.getStderr"] {
        let wrong = read_lines(getter, false, false);
        assert!(matches!(
            compile_reader(&wrong, Some("secret"), None),
            Err(IrExecutionError::Unsupported {
                form: "effectful native call",
                ..
            })
        ));
        let run = compile_reader(&wrong, Some("secret"), Some(32))
            .unwrap()
            .execute(ExecutionLimits::default(), None);
        assert!(matches!(
            run.outcome,
            Outcome::Complete(VmExit::Refused {
                refusal: VmRefusal::NativeStdoutContract {
                    reason: "getLine callback does not belong to captured stdin"
                },
                ..
            })
        ));
        assert!(run.captured_output.unwrap().bytes.is_empty());
    }
}

fn read_mixed(getter: &str) -> IrModule {
    let mut stmts = vec![
        bind(
            0,
            IrExpr::Fap {
                function: name(getter),
                args: vec![IrArg::Erased],
            },
        ),
        bind(1, IrExpr::Proj { x: 0, i: 1 }),
        bind(2, IrExpr::Proj { x: 0, i: 3 }),
    ];
    let mut payloads = Vec::new();
    for (index, count) in [Some(0), Some(1), None, Some(u64::MAX), Some(8)]
        .into_iter()
        .enumerate()
    {
        let x = 3 + index as u64 * 4;
        let (method, args) = if let Some(count) = count {
            stmts.push(IrStmt::VDecl {
                x,
                ty: IrType::USize,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(count))),
            });
            stmts.push(bind(
                x + 1,
                IrExpr::Box {
                    ty: IrType::USize,
                    x,
                },
            ));
            (1, vec![IrArg::Var(x + 1), IrArg::Erased])
        } else {
            (2, vec![IrArg::Erased])
        };
        stmts.push(bind(x + 2, IrExpr::Ap { x: method, args }));
        stmts.push(bind(x + 3, IrExpr::Proj { x: x + 2, i: 0 }));
        payloads.push(IrArg::Var(x + 3));
    }
    stmts.push(bind(
        23,
        IrExpr::Ctor {
            info: fln_olean::ir::IrCtorInfo {
                name: name("Reader.Result.mk"),
                cidx: 0,
                size: 5,
                usize: 0,
                ssize: 0,
            },
            args: payloads,
        },
    ));
    IrModule {
        decls: vec![IrDecl::Function {
            name: name("Reader.main"),
            params: vec![],
            result: IrType::TObject,
            body: IrBody {
                stmts,
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(23))),
            },
            sorry_dep: None,
        }],
        ..IrModule::default()
    }
}

#[test]
fn binary_reads_and_lines_share_one_replayable_byte_cursor() {
    // Read one byte of a four-byte character. getLine recovers its three
    // remaining continuation bytes as *one* replacement, per the pin.
    let input = b"\xf0\x9f\x99\x82\0\r\n\xff\x00Z";
    let module = read_mixed("IO.getStdin");
    let compiled = crate::imported_ir::compile_with_stdin_bytes(
        &[module],
        &name("Reader.main"),
        &[],
        &partition(),
        &BTreeSet::from([name("Reader.main")]),
        IrExecutionOptions::default(),
        Some(input),
    )
    .unwrap();
    for _ in 0..2 {
        let run = compiled.execute(ExecutionLimits::default(), None);
        let Outcome::Complete(VmExit::Returned(value)) = run.outcome else {
            panic!("{:?}", run.outcome);
        };
        for (slot, expected) in [(0, &b""[..]), (1, &[0xf0]), (3, &[0xff, 0, b'Z']), (4, b"")] {
            let bytes = value.value.try_ctor_child(slot).unwrap();
            let (width, _, _, data) = bytes.try_borrow_sarray_view().unwrap();
            assert_eq!((width, data), (1, expected));
        }
        let text = value.value.try_ctor_child(2).unwrap();
        assert_eq!(
            text.try_borrow_string_view().unwrap().3,
            "�\0\r\n\0".as_bytes()
        );
        assert!(run.captured_output.is_none());
    }
    for getter in ["IO.getStdout", "IO.getStderr"] {
        let compiled = compile_reader(&read_mixed(getter), Some("secret"), Some(64)).unwrap();
        let execution = compiled.execute(ExecutionLimits::default(), None);
        assert!(
            matches!(
                execution.outcome,
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::UnsupportedNativeClosure,
                    ..
                })
            ),
            "{:?}",
            execution.outcome
        );
        assert!(execution.captured_output.unwrap().bytes.is_empty());
    }
}

#[test]
fn binary_stream_copy_is_exact_and_budgeted() {
    let getter = |x, target| {
        bind(
            x,
            IrExpr::Fap {
                function: name(target),
                args: vec![IrArg::Erased],
            },
        )
    };
    let project = |x, receiver, slot| {
        bind(
            x,
            IrExpr::Proj {
                x: receiver,
                i: slot,
            },
        )
    };
    let apply = |x, method, args| bind(x, IrExpr::Ap { x: method, args });
    let body = IrBody {
        stmts: vec![
            getter(0, "IO.getStdin"),
            getter(1, "IO.getStdout"),
            getter(2, "IO.getStderr"),
            project(3, 0, 1),
            project(4, 1, 2),
            project(5, 2, 2),
            project(6, 2, 0),
            IrStmt::VDecl {
                x: 7,
                ty: IrType::USize,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(3))),
            },
            bind(
                8,
                IrExpr::Box {
                    ty: IrType::USize,
                    x: 7,
                },
            ),
            apply(9, 3, vec![IrArg::Var(8), IrArg::Erased]),
            project(10, 9, 0),
            apply(11, 4, vec![IrArg::Var(10), IrArg::Erased]),
            apply(12, 6, vec![IrArg::Erased]),
            apply(13, 3, vec![IrArg::Var(8), IrArg::Erased]),
            project(14, 13, 0),
            apply(15, 5, vec![IrArg::Var(14), IrArg::Erased]),
            project(16, 15, 0),
        ],
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(16))),
    };
    let entry = name("Reader.main");
    let module = IrModule {
        decls: vec![IrDecl::Function {
            name: entry.clone(),
            params: vec![],
            result: IrType::TObject,
            body,
            sorry_dep: None,
        }],
        ..IrModule::default()
    };
    let input = b"\xff\0a\x80\nb";
    let compile = |budget| {
        crate::imported_ir::compile_with_stdin_bytes(
            std::slice::from_ref(&module),
            &entry,
            &[],
            &partition(),
            &BTreeSet::from([entry.clone()]),
            IrExecutionOptions {
                capture_output_bytes: budget,
                ..IrExecutionOptions::default()
            },
            Some(input),
        )
    };
    assert!(compile(None).is_err());
    for (limit, expected_bytes, complete) in [
        (0, &input[..0], false),
        (5, &input[..3], false),
        (6, &input[..], true),
    ] {
        let program = compile(Some(limit)).unwrap();
        for _ in 0..2 {
            let run = program.execute(ExecutionLimits::default(), None);
            if complete {
                assert!(
                    matches!(run.outcome, Outcome::Complete(VmExit::Returned(ref result)) if result.value.is_scalar() && result.value.unbox() == 0),
                    "{:?}",
                    run.outcome
                );
            } else {
                assert!(
                    matches!(run.outcome, Outcome::Inconclusive(_)),
                    "{:?}",
                    run.outcome
                );
            }
            assert_eq!(run.captured_output.unwrap().bytes, expected_bytes);
        }
    }
}
