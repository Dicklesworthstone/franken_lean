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
