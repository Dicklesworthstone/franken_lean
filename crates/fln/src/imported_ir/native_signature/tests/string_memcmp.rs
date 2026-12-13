use super::*;
use fln_vm::interpreter::VmRefusal;

const MEMCMP: &str = "String.Slice.Pattern.Internal.memcmpStr";

fn invocation(left: &str, right: &str, start: u64, other: u64, len: u64, form: u8) -> IrDecl {
    let mut statements = vec![
        IrStmt::VDecl {
            x: 1,
            ty: IrType::Object,
            expr: IrExpr::Lit(IrLit::Str(left.to_owned())),
        },
        IrStmt::VDecl {
            x: 2,
            ty: IrType::Object,
            expr: IrExpr::Lit(IrLit::Str(right.to_owned())),
        },
        num(3, start),
        num(4, other),
        num(5, len),
    ];
    let mut arguments = (1..=5).map(var).collect::<Vec<_>>();
    if form != 0 {
        arguments.extend([IrArg::Erased, IrArg::Erased]);
    }
    let boxed = form >= 2;
    let function = if boxed {
        Name::str(name(MEMCMP), "_boxed")
    } else {
        name(MEMCMP)
    };
    let capture_count = match form {
        3 => Some(2),
        4 | 5 => Some(5),
        _ => None,
    };
    if let Some(captured) = capture_count {
        statements.push(bind(
            6,
            IrExpr::Pap {
                function: function.clone(),
                args: arguments[..captured].to_vec(),
            },
        ));
        if form == 5 {
            // Supplying just the first proof must return a closure. The
            // native comparison cannot run until the second proof arrives.
            statements.push(bind(
                7,
                IrExpr::Ap {
                    x: 6,
                    args: vec![IrArg::Erased],
                },
            ));
        }
    }
    for x in [8, 9] {
        let expr = match capture_count {
            Some(captured) => IrExpr::Ap {
                x: if form == 5 { 7 } else { 6 },
                args: arguments[if form == 5 { 6 } else { captured }..].to_vec(),
            },
            None => IrExpr::Fap {
                function: function.clone(),
                args: arguments.clone(),
            },
        };
        statements.push(IrStmt::VDecl {
            x,
            ty: if boxed { IrType::Tagged } else { IrType::UInt8 },
            expr,
        });
    }
    if boxed {
        statements.push(call(12, "Nat.add", &[8, 9]));
    } else {
        statements.extend([
            call(10, "UInt8.toNat", &[8]),
            call(11, "UInt8.toNat", &[9]),
            call(12, "Nat.add", &[10, 11]),
        ]);
    }
    // Both original strings remain available after repeated closure calls.
    statements.extend([
        call(13, "String.utf8ByteSize", &[1]),
        call(14, "String.utf8ByteSize", &[2]),
        call(15, "Nat.add", &[13, 14]),
        call(16, "Nat.add", &[12, 15]),
    ]);
    entry(statements, 16)
}

#[test]
fn memcmp_native_erased_and_boxed_calls_compare_byte_ranges_and_replay() {
    for (left, right, start, other, len, equal) in [
        ("", "", 0, 0, 0, true),
        ("same", "same", 0, 0, 4, true),
        ("same", "sand", 0, 0, 4, false),
        ("aλ🦀\0z", "!λ🦀\0?", 1, 1, 7, true),
        // Raw byte ranges need not begin at a Unicode scalar boundary.
        ("aλ", "λa", 2, 1, 1, true),
        ("ab", "cd", 2, 2, 0, true),
        ("a\0b", "a\0c", 0, 0, 3, false),
    ] {
        for form in 0..=5 {
            let compiled =
                compile_declarations(vec![invocation(left, right, start, other, len, form)])
                    .unwrap_or_else(|error| panic!("{left:?}, {right:?}, form={form}: {error}"));
            let expected = left.len() + right.len() + 2 * usize::from(equal);
            assert_nat(&compiled, &expected.to_string());
            assert!(
                compiled
                    .native_externs()
                    .contains(&format!("extern:{MEMCMP}"))
            );
        }
    }
}

#[test]
fn memcmp_erased_bounds_proofs_preserve_native_range_and_overflow_checks() {
    for (start, other, len) in [(0, 0, 4), (4, 0, 0), (0, 4, 0), (u64::MAX, 0, 1)] {
        for form in 0..=5 {
            let compiled =
                compile_declarations(vec![invocation("abc", "abc", start, other, len, form)])
                    .unwrap();
            assert!(matches!(
                compiled.execute(ExecutionLimits::default(), None).outcome,
                Outcome::Complete(VmExit::Refused {
                    refusal: VmRefusal::ArrayIndexOutOfBounds { .. }
                        | VmRefusal::NatOverflow { .. },
                    ..
                })
            ));
        }
    }
}

#[test]
fn memcmp_never_erases_data_or_an_incomplete_proof_telescope() {
    let altered = |arguments: Vec<IrArg>| {
        let mut declaration = invocation("abc", "abc", 0, 0, 3, 1);
        let IrDecl::Function { body, .. } = &mut declaration else {
            unreachable!()
        };
        let IrStmt::VDecl {
            expr: IrExpr::Fap { args, .. },
            ..
        } = &mut body.stmts[5]
        else {
            unreachable!()
        };
        *args = arguments;
        compile_declarations(vec![declaration])
    };
    let valid = || {
        (1..=5)
            .map(var)
            .chain([IrArg::Erased, IrArg::Erased])
            .collect::<Vec<_>>()
    };
    for index in [5, 6] {
        for replacement in [var(1), var(3), var(999)] {
            let mut arguments = valid();
            arguments[index] = replacement;
            assert!(matches!(
                altered(arguments),
                Err(IrExecutionError::Unsupported { .. })
            ));
        }
    }
    for size in [4, 6, 8] {
        let mut arguments = valid();
        arguments.resize(size, IrArg::Erased);
        assert!(matches!(
            altered(arguments),
            Err(IrExecutionError::Unsupported { .. })
        ));
    }
    let mut declaration = invocation("abc", "abc", 0, 0, 3, 4);
    let IrDecl::Function { body, .. } = &mut declaration else {
        unreachable!()
    };
    let IrStmt::VDecl {
        expr: IrExpr::Pap { function, args },
        ..
    } = &mut body.stmts[5]
    else {
        unreachable!()
    };
    *function = name(MEMCMP);
    args.push(IrArg::Erased);
    assert!(matches!(
        compile_declarations(vec![declaration]),
        Err(IrExecutionError::Unsupported { .. })
    ));
}

#[test]
fn memcmp_bridge_authenticates_both_proof_slots_and_native_ownership() {
    let row = crate::imported_ir::native_row(&name(MEMCMP)).unwrap();
    let bridge = BoxedNative::from_row(row).unwrap().unwrap();
    assert_eq!(bridge.arity(), 7);
    assert_eq!(bridge.runtime_parameters(), 0..5);
    let params: Vec<_> = [
        IrType::Object,
        IrType::Object,
        IrType::TObject,
        IrType::TObject,
        IrType::TObject,
        IrType::Erased,
        IrType::Erased,
    ]
    .into_iter()
    .enumerate()
    .map(|(index, ty)| IrParam {
        x: index as u64,
        ty,
        borrow: index < 5,
    })
    .collect();
    validate_extern_signature(row, &params, &IrType::UInt8).unwrap();
    for index in 0..params.len() {
        let mut wrong = params.clone();
        wrong[index].borrow = !wrong[index].borrow;
        assert!(validate_extern_signature(row, &wrong, &IrType::UInt8).is_err());
        wrong = params.clone();
        wrong[index].ty = if index < 5 {
            IrType::Erased
        } else {
            IrType::TObject
        };
        assert!(validate_extern_signature(row, &wrong, &IrType::UInt8).is_err());
    }
    let boxed = IrDecl::Extern {
        name: Name::str(name(MEMCMP), "_boxed"),
        params: params
            .iter()
            .map(|parameter| IrParam {
                x: parameter.x,
                ty: boxed_type(&parameter.ty).clone(),
                borrow: false,
            })
            .collect(),
        result: IrType::Tagged,
        entries: vec![],
    };
    bridge.validate_declaration(&boxed).unwrap();
    for index in [5, 6] {
        let mut wrong = boxed.clone();
        let IrDecl::Extern { params, .. } = &mut wrong else {
            unreachable!()
        };
        params.remove(index);
        assert!(bridge.validate_declaration(&wrong).is_err());
    }
    for changed in [
        GeneratedExternRow {
            symbol: "foreign_memcmp",
            ..*row
        },
        GeneratedExternRow {
            name: "foreign.memcmp",
            ..*row
        },
        GeneratedExternRow {
            module: "Init.Prelude",
            ..*row
        },
        GeneratedExternRow { arity: 5, ..*row },
        GeneratedExternRow { levels: 1, ..*row },
        GeneratedExternRow {
            effect: "io",
            ..*row
        },
        GeneratedExternRow {
            ownership: "rule(borrowed-args,owned-result)",
            ..*row
        },
    ] {
        assert!(matches!(
            BoxedNative::from_row(&changed),
            Err(IrExecutionError::NativeContract { .. })
        ));
    }
}

#[test]
fn live_pinned_slice_equality_and_partial_memcmp_match_reference() {
    use crate::imported_ir::EntryArgument;
    use std::path::PathBuf;
    use std::process::Command;

    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(library.parent()?.parent()?.join("bin/lean"))
        });
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required for live imported slice equality"
        );
        eprintln!("SKIP: live imported slice equality requires FLN_REFERENCE_LEAN");
        return;
    };
    let pin = include_str!("../../../../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|part| part.strip_prefix("commit="))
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
        "string-slice-reference-{}-{unique}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let source = include_str!("../../../../../fln-olean/fixtures/ir/NativeStringSliceModule.lean");
    std::fs::write(dir.join("NativeStringSliceModule.lean"), source).unwrap();
    let generated = Command::new(&reference)
        .current_dir(&dir)
        .args([
            "--threads=1",
            "-o",
            "NativeStringSliceModule.olean",
            "NativeStringSliceModule.lean",
        ])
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
    let path = dir.join("NativeStringSliceModule.ir");
    let bytes = std::fs::read(&path).unwrap();
    let module = crate::imported_ir::decode_test_ir(&path, &bytes, 32 * 1024 * 1024).unwrap();
    std::fs::write(dir.join("decoded-ir.txt"), format!("{module:#?}")).unwrap();
    assert!(
        module.decls.iter().any(|declaration| {
            let IrDecl::Function { body, .. } = declaration else {
                return false;
            };
            body.bodies().iter().any(|body| {
                body.stmts.iter().any(|statement| {
                    matches!(
                        statement,
                        IrStmt::VDecl { expr: IrExpr::Pap { function, args }, .. }
                            if function == &Name::str(name(MEMCMP), "_boxed") && args.len() == 5
                    )
                })
            })
        }),
        "fixture lost its pending two-proof native closure; {dir:?}"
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
    let mut imports = IrModule::default();
    let required: BTreeSet<_> = [
        name(MEMCMP),
        Name::str(name(MEMCMP), "_boxed"),
        name("String.Slice.beq"),
    ]
    .into_iter()
    .collect();
    for relative in [
        "Init/Data/String/Pattern/Basic.ir",
        "Init/Data/String/Slice.ir",
    ] {
        let path = library.join(relative);
        let bytes = std::fs::read(&path).unwrap();
        fln_olean::pin::check_pinned_header(&bytes).unwrap();
        let imported = crate::imported_ir::decode_test_ir(&path, &bytes, 32 * 1024 * 1024).unwrap();
        imports.decls.extend(
            imported
                .decls
                .into_iter()
                .filter(|declaration| required.contains(declaration.name())),
        );
    }
    assert_eq!(imports.decls.len(), required.len());
    let partition_path = std::env::var_os("FLN_REFERENCE_PARTITION")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition =
        VerifiedPartition::from_pinned_tsv(&std::fs::read_to_string(partition_path).unwrap())
            .unwrap();
    let users = [
        "useMemcmpProofs",
        "useMemcmpProofs._redArg",
        "useMemcmpProofs._boxed",
        "stringRangeCompare",
        "stringSliceEqual",
    ]
    .into_iter()
    .map(name)
    .collect();
    let text = |value: &str| EntryArgument::String(value.to_owned());
    let natural = |value| EntryArgument::Nat(IrNat::Small(value));
    let mut cases = Vec::new();
    for (left, right) in [
        ("", ""),
        ("λ🦀", "λ🦀"),
        ("λ", "🦀"),
        ("ab", "ac"),
        ("a\0b", "a\0c"),
    ] {
        cases.push(("stringSliceEqual", vec![text(left), text(right)]));
    }
    for (left, right, start, other, len) in [
        ("", "", 0, 0, 0),
        ("aλ🦀\0z", "!λ🦀\0?", 1, 1, 7),
        ("aλ", "λa", 2, 1, 1),
        ("ab", "cd", 2, 2, 0),
        ("a\0b", "a\0c", 0, 0, 3),
        ("abc", "abc", 0, 0, 4),
        ("abc", "abc", u64::MAX, 0, 1),
    ] {
        cases.push((
            "stringRangeCompare",
            vec![
                text(left),
                text(right),
                natural(start),
                natural(other),
                natural(len),
            ],
        ));
    }
    let mut oracle_source = source.to_owned();
    for (entry, arguments) in &cases {
        oracle_source.push_str(&format!("\n#eval {entry}"));
        for argument in arguments {
            let rendered = match argument {
                EntryArgument::String(value) => format!(
                    "\"{}\"",
                    value
                        .replace('\\', "\\\\")
                        .replace('"', "\\\"")
                        .replace('\0', "\\x00")
                ),
                EntryArgument::Nat(IrNat::Small(value)) => value.to_string(),
                _ => unreachable!(),
            };
            oracle_source.push(' ');
            oracle_source.push_str(&rendered);
        }
        oracle_source.push('\n');
    }
    std::fs::write(dir.join("Oracle.lean"), oracle_source).unwrap();
    let oracle = Command::new(&reference)
        .current_dir(&dir)
        .args(["--threads=1", "Oracle.lean"])
        .output()
        .unwrap();
    std::fs::write(dir.join("oracle.stdout"), &oracle.stdout).unwrap();
    std::fs::write(dir.join("oracle.stderr"), &oracle.stderr).unwrap();
    assert!(
        oracle.status.success(),
        "{dir:?}: {}{}",
        String::from_utf8_lossy(&oracle.stdout),
        String::from_utf8_lossy(&oracle.stderr)
    );
    let output = String::from_utf8(oracle.stdout).unwrap();
    let expected: Vec<_> = output.lines().collect();
    assert_eq!(
        expected.len(),
        cases.len(),
        "unexpected oracle output: {output}"
    );
    let modules = [module, imports];
    for ((entry, arguments), expected) in cases.into_iter().zip(expected) {
        let compiled = compile(
            &modules,
            &name(entry),
            &arguments,
            &partition,
            &users,
            IrExecutionLimits::default(),
        )
        .unwrap_or_else(|error| panic!("{entry} {arguments:?}: {error}; {dir:?}"));
        super::arrays_reference::assert_nat_replay(&compiled, expected);
        assert!(
            compiled
                .native_externs()
                .contains(&format!("extern:{MEMCMP}"))
        );
        if entry == "stringSliceEqual" {
            assert!(
                compiled
                    .reference_functions()
                    .iter()
                    .any(|function| function.name == name("String.Slice.beq")
                        && function.producer() == "reference")
            );
        }
        assert!(matches!(
            compiled
                .execute(
                    ExecutionLimits {
                        max_steps: 0,
                        ..ExecutionLimits::default()
                    },
                    None
                )
                .outcome,
            Outcome::Inconclusive(_)
        ));
        assert!(matches!(
            compiled
                .execute(ExecutionLimits::default(), Some(&|| true))
                .outcome,
            Outcome::Inconclusive(_)
        ));
        eprintln!("live Reference and Golem: {entry} {arguments:?} = {expected}");
    }
}
