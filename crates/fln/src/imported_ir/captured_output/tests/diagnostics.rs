//! Native diagnostics retain their observable behavior across the IR boundary.

use super::*;
use crate::imported_ir::{fir, native_effects};
use fln_vm::extern_table_generated::GeneratedExternRow;
use std::process::Command;

const ENTRY: &str = "LocalDiagnostics.main";
const BEFORE: &str = "before λ\0";
const RECOVER: &str = "recover 🙂\0";
const DEFAULT: &str = "default\0payload";

// Panic policy is process-wide and environment mutation is not safe in a
// parallel test harness. Exercise the real runtime in a controlled child;
// every diagnostic must stay in its explicit capture, never ambient stderr.
fn isolated(case: &str) -> bool {
    const CHILD: &str = "FLN_IMPORTED_DIAGNOSTICS_CASE";
    let module = module_path!().split_once("::").unwrap().1;
    let test = format!("{module}::{case}");
    if std::env::var(CHILD).as_deref() == Ok(test.as_str()) {
        return false;
    }
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", &test, "--nocapture", "--test-threads=1"])
        .env(CHILD, &test)
        .env("LEAN_BACKTRACE", "0")
        .env_remove("LEAN_ABORT_ON_PANIC")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed; 0 failed; 0 ignored"));
    assert!(output.stderr.is_empty(), "diagnostic escaped its capture");
    true
}

fn text(x: u64, value: &str) -> IrStmt {
    IrStmt::VDecl {
        x,
        ty: IrType::Object,
        expr: IrExpr::Lit(IrLit::Str(value.to_owned())),
    }
}

fn call(x: u64, target: &str, args: &[u64]) -> IrStmt {
    bind(
        x,
        IrExpr::Fap {
            function: name(target),
            args: args.iter().copied().map(IrArg::Var).collect(),
        },
    )
}

fn function(target: &str, types: &[IrType], stmts: Vec<IrStmt>, ret: u64) -> IrDecl {
    IrDecl::Function {
        name: name(target),
        params: types
            .iter()
            .enumerate()
            .map(|(index, ty)| IrParam {
                x: index as u64 + 1,
                ty: ty.clone(),
                borrow: false,
            })
            .collect(),
        result: IrType::TObject,
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(ret))),
        },
        sorry_dep: None,
    }
}

fn users(module: &IrModule) -> BTreeSet<Name> {
    module
        .decls
        .iter()
        .filter(|decl| decl.name().parent() == name("LocalDiagnostics"))
        .map(|decl| decl.name().clone())
        .collect()
}

fn prepare(module: &IrModule, max_bytes: usize) -> Result<CompiledIr, IrExecutionError> {
    compile_with_captured_output(
        std::slice::from_ref(module),
        &name(ENTRY),
        &[],
        &partition(),
        &users(module),
        IrExecutionLimits::default(),
        max_bytes,
    )
}

fn diagnostic(stmts: &mut Vec<IrStmt>, mode: u8, x: u64, target: &str, args: [u64; 2]) {
    let mut operands = vec![IrArg::Erased];
    operands.extend(args.map(IrArg::Var));
    let target = if mode < 2 {
        name(target)
    } else {
        Name::str(name(target), "_boxed")
    };
    let expr = if mode == 3 {
        // Neither the captured type nor the first runtime operand may cause
        // the effect: the final argument still has to saturate this closure.
        stmts.push(bind(
            x + 100,
            IrExpr::Pap {
                function: target,
                args: operands[..2].to_vec(),
            },
        ));
        IrExpr::Ap {
            x: x + 100,
            args: operands[2..].to_vec(),
        }
    } else {
        IrExpr::Fap {
            function: target,
            args: operands.into_iter().skip(usize::from(mode == 0)).collect(),
        }
    };
    stmts.push(bind(x, expr));
}

fn pipeline(mode: u8) -> IrModule {
    let mut main = vec![
        text(1, DEFAULT),
        text(2, BEFORE),
        bind(
            3,
            IrExpr::Pap {
                function: name("LocalDiagnostics.continuation"),
                args: vec![IrArg::Var(1)],
            },
        ),
    ];
    diagnostic(&mut main, mode, 4, "dbgTrace", [2, 3]);
    diagnostic(&mut main, mode, 5, "dbgTrace", [2, 3]);
    // The first trace's result is deliberately unused. Repeated arguments
    // must not let DCE/CSE discard either output or either continuation.
    main.push(call(6, "String.append", &[1, 5]));
    let mut callback = vec![text(3, RECOVER)];
    diagnostic(&mut callback, mode, 4, "panicCore", [1, 3]);
    callback.push(call(5, "String.append", &[1, 4]));
    IrModule {
        decls: vec![
            function(ENTRY, &[], main, 6),
            function(
                "LocalDiagnostics.continuation",
                &[IrType::TObject, IrType::Tagged],
                callback,
                5,
            ),
        ],
        ..IrModule::default()
    }
}

fn expected_output() -> Vec<u8> {
    format!("{BEFORE}\n{RECOVER}\n{BEFORE}\n{RECOVER}\n").into_bytes()
}

#[test]
fn direct_boxed_and_partial_diagnostics_preserve_effects_defaults_and_replay() {
    if isolated("direct_boxed_and_partial_diagnostics_preserve_effects_defaults_and_replay") {
        return;
    }
    let expected = expected_output();
    for mode in 0..=3 {
        let module = pipeline(mode);
        assert!(matches!(
            compile(
                std::slice::from_ref(&module),
                &name(ENTRY),
                &[],
                &partition(),
                &users(&module),
                IrExecutionLimits::default(),
            ),
            Err(IrExecutionError::Unsupported {
                form: "effectful native call",
                ..
            })
        ));
        let compiled = prepare(&module, expected.len()).unwrap();
        assert_eq!(compiled.reference_functions().len(), 2);
        for diagnostic in ["extern:panicCore", "extern:dbgTrace"] {
            assert!(
                compiled
                    .native_externs()
                    .iter()
                    .any(|row| row == diagnostic)
            );
        }
        let bytes =
            flbc::encode_canonical(compiled.program.program(), flbc::CodecLimits::default())
                .unwrap();
        let replay = flbc::decode_canonical(&bytes, flbc::CodecLimits::default()).unwrap();
        for _ in 0..2 {
            for program in [compiled.program.program(), &replay] {
                let (outcome, output) = execute(
                    program,
                    ExecutionLimits::default(),
                    None,
                    expected.len(),
                    None,
                );
                let Outcome::Complete(VmExit::Returned(result)) = outcome else {
                    panic!("mode {mode}: {outcome:?}");
                };
                let (size, _, _, text) = result.value.try_string_view().unwrap();
                assert_eq!(&text[..size - 1], DEFAULT.repeat(3).as_bytes());
                assert_eq!(output.bytes, expected, "mode {mode}");
            }
        }
    }
}

#[test]
fn diagnostic_capture_limits_and_cancellation_preserve_prefix_and_allow_retry() {
    if isolated("diagnostic_capture_limits_and_cancellation_preserve_prefix_and_allow_retry") {
        return;
    }
    let module = pipeline(3);
    let expected = expected_output();
    let first = format!("{BEFORE}\n");
    let pair = format!("{BEFORE}\n{RECOVER}\n");
    for (limit, prefix) in [
        (first.len() - 1, String::new()),
        (pair.len() - 1, first.clone()),
        (expected.len() - 1, format!("{pair}{first}")),
    ] {
        let report = prepare(&module, limit)
            .unwrap()
            .execute(ExecutionLimits::default(), None);
        assert!(
            matches!(report.outcome, Outcome::Inconclusive(_)),
            "{report:?}"
        );
        assert_eq!(report.captured_output.unwrap().bytes, prefix.as_bytes());
    }
    let compiled = prepare(&module, expected.len()).unwrap();
    let cancelled = compiled.execute(ExecutionLimits::default(), Some(&|| true));
    assert!(matches!(cancelled.outcome, Outcome::Inconclusive(_)));
    assert!(cancelled.captured_output.unwrap().bytes.is_empty());
    let retried = compiled.execute(ExecutionLimits::default(), None);
    assert!(matches!(
        retried.outcome,
        Outcome::Complete(VmExit::Returned(_))
    ));
    assert_eq!(retried.captured_output.unwrap().bytes, expected);
}

#[test]
fn trace_continuations_keep_native_refusals_and_instruction_limits() {
    for recursive in [false, true] {
        let target = "LocalDiagnostics.continuation";
        let callback = if recursive {
            vec![call(2, target, &[1])]
        } else {
            // Unit is not a String: the callback must report the actual
            // native refusal after the trace, without returning a default.
            vec![call(2, "String.length", &[1])]
        };
        let module = IrModule {
            decls: vec![
                function(
                    ENTRY,
                    &[],
                    vec![
                        text(1, "entered"),
                        bind(
                            2,
                            IrExpr::Pap {
                                function: name(target),
                                args: vec![],
                            },
                        ),
                        call(3, "dbgTrace", &[1, 2]),
                    ],
                    3,
                ),
                function(target, &[IrType::Tagged], callback, 2),
            ],
            ..IrModule::default()
        };
        let report = prepare(&module, 8).unwrap().execute(
            ExecutionLimits {
                max_steps: 200,
                ..ExecutionLimits::default()
            },
            None,
        );
        if recursive {
            assert!(
                matches!(report.outcome, Outcome::Inconclusive(_)),
                "{report:?}"
            );
        } else {
            assert!(
                matches!(report.outcome, Outcome::Complete(VmExit::Refused { .. })),
                "{report:?}"
            );
        }
        assert_eq!(report.captured_output.unwrap().bytes, b"entered\n");
    }
    let malformed = IrModule {
        decls: vec![function(
            ENTRY,
            &[],
            vec![
                text(1, "must not print"),
                bind(2, IrExpr::Lit(IrLit::Num(IrNat::Small(0)))),
                call(3, "dbgTrace", &[1, 2]),
            ],
            3,
        )],
        ..IrModule::default()
    };
    let report = prepare(&malformed, 100)
        .unwrap()
        .execute(ExecutionLimits::default(), None);
    assert!(
        matches!(report.outcome, Outcome::Complete(VmExit::Refused { .. })),
        "{report:?}"
    );
    assert!(report.captured_output.unwrap().bytes.is_empty());
}

fn prototype(target: &str, full: bool) -> IrDecl {
    let runtime = if target == "panicCore" {
        vec![(IrType::TObject, true), (IrType::Object, false)]
    } else {
        vec![(IrType::Object, false), (IrType::TObject, false)]
    };
    IrDecl::Extern {
        name: name(target),
        params: full
            .then_some((IrType::Erased, false))
            .into_iter()
            .chain(runtime)
            .enumerate()
            .map(|(index, (ty, borrow))| IrParam {
                x: index as u64,
                ty,
                borrow,
            })
            .collect(),
        result: IrType::TObject,
        entries: vec![],
    }
}

#[test]
fn diagnostic_telescopes_and_raw_pointer_exception_are_bound_to_reviewed_rows() {
    for target in ["panicCore", "dbgTrace"] {
        let row = native_row(&name(target)).unwrap();
        assert!(Native::with_streams(row, 2, StreamCapabilities::default()).is_err());
        assert_eq!(
            native_effects::classify(row, OUTPUT).unwrap(),
            fir::EffectClass::Io
        );
        let native = Native::with_streams(row, 2, OUTPUT).unwrap();
        assert_eq!(native.result, flbc::ResultOwnership::RawObject);
        assert_eq!(
            native.arguments,
            if target == "panicCore" {
                vec![
                    flbc::ArgumentOwnership::Borrowed,
                    flbc::ArgumentOwnership::Owned,
                ]
            } else {
                vec![flbc::ArgumentOwnership::Owned; 2]
            }
        );
        for full in [false, true] {
            let IrDecl::Extern { params, result, .. } = prototype(target, full) else {
                unreachable!()
            };
            native_signature::validate_extern_signature(row, &params, &result).unwrap();
            assert_eq!(
                native_signature::validated_ir_arity(row, params.len()).unwrap(),
                2
            );
            for index in 0..params.len() {
                let mut wrong = params.clone();
                wrong[index].borrow = !wrong[index].borrow;
                assert!(native_signature::validate_extern_signature(row, &wrong, &result).is_err());
                wrong[index] = params[index].clone();
                wrong[index].ty = IrType::UInt64;
                assert!(native_signature::validate_extern_signature(row, &wrong, &result).is_err());
            }
            assert!(
                native_signature::validate_extern_signature(row, &params, &IrType::Object).is_err()
            );
        }
        for mutation in 0..8 {
            let mut changed = *row;
            match mutation {
                0 => changed.symbol = "foreign_diagnostic",
                1 => changed.module = "Foreign",
                2 => changed.arity = 4,
                3 => changed.levels = 0,
                4 => changed.effect = "io",
                5 => changed.ownership = "rule(borrowed-args,owned-result)",
                6 => changed.partition = "kernel",
                7 => changed.profile = "sound",
                _ => unreachable!(),
            }
            assert!(matches!(
                native_signature::BoxedNative::from_row(&changed),
                Err(IrExecutionError::NativeContract { .. })
            ));
        }
    }
    let panic = native_row(&name("panicCore")).unwrap();
    let unknown = GeneratedExternRow {
        id: "extern:unreviewedRawPointer",
        ..*panic
    };
    assert!(native_signature::argument_ownership(&unknown, 2).is_err());
    assert!(
        Native::with_streams(native_row(&name("dbgTraceIfShared")).unwrap(), 2, OUTPUT).is_err()
    );
}

#[test]
fn direct_diagnostic_type_erasure_cannot_hide_data_or_omit_declared_slots() {
    let mut module = pipeline(1);
    module
        .decls
        .extend([prototype("panicCore", true), prototype("dbgTrace", true)]);
    assert!(prepare(&module, 100).is_ok());
    for omit in [false, true] {
        let mut malformed = module.clone();
        let IrDecl::Function { body, .. } = &mut malformed.decls[0] else {
            unreachable!()
        };
        let IrStmt::VDecl {
            expr: IrExpr::Fap { args, .. },
            ..
        } = &mut body.stmts[3]
        else {
            unreachable!()
        };
        if omit {
            args.remove(0);
        } else {
            args[0] = IrArg::Var(1);
        }
        assert!(
            matches!(prepare(&malformed, 100), Err(IrExecutionError::Unsupported { form, .. })
            if form == if omit {
                "native diagnostic call omits explicit erased telescope"
            } else {
                "unreviewed native erased operand"
            })
        );
    }
    let mut raw_closure = pipeline(1);
    let IrDecl::Function { body, .. } = &mut raw_closure.decls[0] else {
        unreachable!()
    };
    let IrStmt::VDecl { expr, .. } = &mut body.stmts[3] else {
        unreachable!()
    };
    *expr = IrExpr::Pap {
        function: name("dbgTrace"),
        args: vec![IrArg::Erased],
    };
    assert!(matches!(
        prepare(&raw_closure, 100),
        Err(IrExecutionError::Unsupported {
            form: "first-class erased native primitive",
            ..
        })
    ));
}

#[test]
fn live_pinned_diagnostics_match_reference_direct_and_partial_calls() {
    use std::path::PathBuf;

    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let lib = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(lib.parent()?.parent()?.join("bin/lean"))
        });
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference is required for live imported diagnostics"
        );
        eprintln!("SKIP: live imported diagnostic IR requires the pinned Reference");
        return;
    };
    if isolated("live_pinned_diagnostics_match_reference_direct_and_partial_calls") {
        return;
    }
    let pin = include_str!("../../../../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix("commit="))
        })
        .unwrap();
    let version = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(version.status.success());
    assert_eq!(String::from_utf8(version.stdout).unwrap().trim(), pin);

    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = root.join(format!(
        "diagnostics-reference-{}-{unique}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let source = r#"module
prelude
public import Init
public section

@[noinline] def diagnosticApplyString (f : String → String) (s : String) : String :=
  f s
@[noinline] def diagnosticApplyTrace (f : (Unit → String) → String) (s : String) : String :=
  f (fun _ => s)

@[noinline] def diagnosticPanic (value message : String) : String :=
  @panicCore String ⟨value⟩ message
@[noinline] def diagnosticTrace (value message : String) : String :=
  dbgTrace message (fun _ => value)
-- Keeping this declaration template-like disables the pin's eta-expansion of
-- partial applications with instance arguments, preserving panicCore._boxed.
@[noinline, specialize] def diagnosticPanicPartial (value message : String) : String :=
  diagnosticApplyString (@panicCore String ⟨value⟩) message
@[noinline] def diagnosticTracePartial (value message : String) : String :=
  diagnosticApplyTrace (dbgTrace message) value
"#;
    std::fs::write(dir.join("NativeDiagnostics.lean"), source).unwrap();
    let generated = Command::new(&reference)
        .current_dir(&dir)
        .arg("--threads=1")
        .args(["-o", "NativeDiagnostics.olean", "NativeDiagnostics.lean"])
        .output()
        .unwrap();
    std::fs::write(dir.join("compile.stdout"), &generated.stdout).unwrap();
    std::fs::write(dir.join("compile.stderr"), &generated.stderr).unwrap();
    assert!(
        generated.status.success(),
        "{dir:?}: {}{}",
        String::from_utf8_lossy(&generated.stdout),
        String::from_utf8_lossy(&generated.stderr)
    );
    let module = crate::imported_ir::decode_test_ir(
        &dir.join("NativeDiagnostics.ir"),
        &std::fs::read(dir.join("NativeDiagnostics.ir")).unwrap(),
        32 * 1024 * 1024,
    )
    .unwrap();
    std::fs::write(dir.join("decoded-ir.txt"), format!("{module:#?}")).unwrap();
    let users: BTreeSet<_> = module
        .decls
        .iter()
        .filter_map(|decl| match decl {
            IrDecl::Function { name, .. }
                if native_row(name).is_none() && native_signature::boxed_row(name).is_none() =>
            {
                Some(name.clone())
            }
            _ => None,
        })
        .collect();
    for target in ["panicCore", "dbgTrace"] {
        let boxed = Name::str(name(target), "_boxed");
        assert!(
            module.decls.iter().any(|decl| {
                let IrDecl::Function { body, .. } = decl else {
                    return false;
                };
                body.bodies().iter().any(|body| {
                    body.stmts.iter().any(|statement| {
                        matches!(
                            statement,
                            IrStmt::VDecl {
                                expr: IrExpr::Pap { function, .. },
                                ..
                            } if function == &boxed
                        )
                    })
                })
            }),
            "{target} partial application was optimized away; {dir:?}"
        );
    }
    let expected = "diagnostic λ\n".as_bytes();
    for target in [
        "diagnosticPanic",
        "diagnosticTrace",
        "diagnosticPanicPartial",
        "diagnosticTracePartial",
    ] {
        std::fs::write(
            dir.join("Oracle.lean"),
            format!("{source}\n#eval {target} \"kept\" \"diagnostic λ\"\n"),
        )
        .unwrap();
        let oracle = Command::new(&reference)
            .current_dir(&dir)
            .arg("--threads=1")
            .arg("Oracle.lean")
            .output()
            .unwrap();
        std::fs::write(dir.join(format!("{target}.stdout")), &oracle.stdout).unwrap();
        std::fs::write(dir.join(format!("{target}.stderr")), &oracle.stderr).unwrap();
        assert!(
            oracle.status.success(),
            "{target}: {}{}; {dir:?}",
            String::from_utf8_lossy(&oracle.stdout),
            String::from_utf8_lossy(&oracle.stderr)
        );
        assert_eq!(oracle.stdout, [expected, b"\"kept\"\n"].concat());
        assert!(oracle.stderr.is_empty());
        let compiled = compile_with_captured_output(
            std::slice::from_ref(&module),
            &name(target),
            &[
                EntryArgument::String("kept".to_owned()),
                EntryArgument::String("diagnostic λ".to_owned()),
            ],
            &partition(),
            &users,
            IrExecutionLimits::default(),
            expected.len(),
        )
        .unwrap_or_else(|error| panic!("{target}: {error:?}; {dir:?}"));
        let report = compiled.execute(ExecutionLimits::default(), None);
        let Outcome::Complete(VmExit::Returned(result)) = report.outcome else {
            panic!("{target}: {report:?}; {dir:?}");
        };
        let (size, _, _, bytes) = result.value.try_string_view().unwrap();
        assert_eq!(&bytes[..size - 1], b"kept");
        assert_eq!(report.captured_output.unwrap().bytes, expected);
    }
}
