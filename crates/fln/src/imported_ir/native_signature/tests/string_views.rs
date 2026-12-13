//! Real first-class String.Slice and Substring.Raw IR, authenticated against
//! the pinned native declarations and compared with the Reference evaluator.

use super::*;
use crate::imported_ir::EntryArgument;
use std::path::{Path, PathBuf};
use std::process::Command;

const TARGETS: [&str; 10] = [
    "String.Slice.hash",
    "String.Slice.instDecidableLt",
    "Substring.Raw.Internal.toString",
    "Substring.Raw.Internal.drop",
    "Substring.Raw.Internal.front",
    "Substring.Raw.Internal.extract",
    "Substring.Raw.Internal.beq",
    "Substring.Raw.Internal.isEmpty",
    "Substring.Raw.Internal.get",
    "Substring.Raw.Internal.prev",
];

#[test]
fn string_view_bridges_reject_census_identity_abi_and_ownership_drift() {
    for target in TARGETS {
        let row = crate::imported_ir::native_row(&name(target)).unwrap();
        let bridge = BoxedNative::from_row(row).unwrap().unwrap();
        assert_eq!(bridge.arity(), row.arity as usize);
        assert_eq!(bridge.runtime_parameters(), 0..row.arity as usize);
        for changed in [
            GeneratedExternRow {
                name: "foreign.view",
                ..*row
            },
            GeneratedExternRow {
                symbol: "foreign_view",
                ..*row
            },
            GeneratedExternRow {
                module: "Init.Prelude",
                ..*row
            },
            GeneratedExternRow {
                arity: row.arity + 1,
                ..*row
            },
            GeneratedExternRow { levels: 1, ..*row },
            GeneratedExternRow {
                effect: "io",
                ..*row
            },
            GeneratedExternRow {
                ownership: "rule(scalar)",
                ..*row
            },
            GeneratedExternRow {
                safety: "unsafe",
                ..*row
            },
        ] {
            assert!(
                matches!(
                    BoxedNative::from_row(&changed),
                    Err(IrExecutionError::NativeContract { .. })
                ),
                "{target}"
            );
        }
    }
}

fn native_prototypes(library: &Path) -> IrModule {
    let mut prototypes = IrModule::default();
    let mut raw = BTreeSet::new();
    let mut boxed = BTreeSet::new();
    for relative in ["Init/Data/String/Bootstrap.ir", "Init/Data/String/Slice.ir"] {
        let path = library.join(relative);
        let bytes = std::fs::read(&path).unwrap();
        fln_olean::pin::check_pinned_header(&bytes).unwrap();
        let module = crate::imported_ir::decode_test_ir(&path, &bytes, 32 * 1024 * 1024).unwrap();
        for declaration in module.decls {
            let (row, is_boxed) = match crate::imported_ir::native_row(declaration.name()) {
                Some(row) => (row, false),
                None => {
                    let Some(row) = boxed_row(declaration.name()) else {
                        continue;
                    };
                    (row, true)
                }
            };
            if !TARGETS.contains(&row.name) {
                continue;
            }
            let bridge = BoxedNative::from_row(row).unwrap().unwrap();
            if is_boxed {
                bridge
                    .validate_declaration(&declaration)
                    .unwrap_or_else(|error| panic!("{}: {error}; {declaration:?}", row.name));
                assert!(boxed.insert(row.name));
                let mut wrong = declaration.clone();
                match &mut wrong {
                    IrDecl::Function { params, .. } | IrDecl::Extern { params, .. } => {
                        params[0].borrow = true;
                    }
                }
                assert!(bridge.validate_declaration(&wrong).is_err());
            } else {
                let IrDecl::Extern { params, result, .. } = &declaration else {
                    panic!("{} is not a pinned extern", row.name);
                };
                assert_eq!(validated_ir_arity(row, params.len()).unwrap(), params.len());
                validate_extern_signature(row, params, result)
                    .unwrap_or_else(|error| panic!("{}: {error}; {declaration:?}", row.name));
                assert!(raw.insert(row.name));
                // The Raw family consumes its source operands, although the
                // VM census borrows their handles. Slice borrows at both levels.
                let expected_borrow = row.name.starts_with("String.Slice.");
                assert!(
                    params
                        .iter()
                        .all(|parameter| parameter.borrow == expected_borrow)
                );
                for index in 0..params.len() {
                    let mut wrong = params.clone();
                    wrong[index].borrow = !wrong[index].borrow;
                    assert!(
                        validate_extern_signature(row, &wrong, result).is_err(),
                        "{}",
                        row.name
                    );
                    wrong = params.clone();
                    wrong[index].ty = IrType::Erased;
                    assert!(
                        validate_extern_signature(row, &wrong, result).is_err(),
                        "{}",
                        row.name
                    );
                }
                assert!(validate_extern_signature(row, params, &IrType::Erased).is_err());
            }
            prototypes.decls.push(declaration);
        }
    }
    assert_eq!(raw, TARGETS.into_iter().collect());
    assert_eq!(boxed, raw);
    prototypes
}

fn cases() -> Vec<(&'static str, Vec<EntryArgument>)> {
    let text = |value: &str| EntryArgument::String(value.to_owned());
    let nat = |value| EntryArgument::Nat(IrNat::Small(value));
    let mut cases = Vec::new();
    for value in ["", "aλ🦀\0z"] {
        cases.push(("sliceBoxedHash", vec![text(value)]));
    }
    for (left, right) in [
        ("", ""),
        ("", "a"),
        ("λ", "🦀"),
        ("ab", "a"),
        ("a\0b", "a\0c"),
    ] {
        cases.push(("sliceBoxedLess", vec![text(left), text(right)]));
    }
    let value = "aλ🦀\0z";
    for (start, stop) in [(0, 9), (1, 8), (7, 7), (1, u64::MAX)] {
        cases.push((
            "substringBoxedToString",
            vec![text(value), nat(start), nat(stop)],
        ));
    }
    // The Reference's nextn decrements every requested step even after the
    // end position. Keep its oracle work bounded; other rows below exercise
    // heap-sized positions without a counter-sized Reference traversal.
    for count in [0, 1, 2, 3, 100] {
        cases.push((
            "substringBoxedDrop",
            vec![text(value), nat(1), nat(8), nat(count)],
        ));
    }
    for (source, start, stop) in [(value, 1, 8), (value, 7, 7), ("", 0, 0)] {
        cases.push((
            "substringBoxedFront",
            vec![text(source), nat(start), nat(stop)],
        ));
    }
    for (first, last) in [(0, 6), (0, 99), (6, 6), (3, 2)] {
        cases.push((
            "substringBoxedExtract",
            vec![text(value), nat(1), nat(8), nat(first), nat(last)],
        ));
    }
    for (other, start, stop) in [("λ🦀", 1, 7), ("λ🐍", 1, 7), ("", 7, 7), ("λ🦀\0", 1, 8)]
    {
        cases.push((
            "substringBoxedEqual",
            vec![text(value), text(other), nat(start), nat(stop)],
        ));
    }
    for (start, stop) in [(1, 8), (7, 7), (8, 1)] {
        cases.push((
            "substringBoxedEmpty",
            vec![text(value), nat(start), nat(stop)],
        ));
    }
    for target in ["substringBoxedGet", "substringBoxedPrev"] {
        for position in [0, 2, 6, u64::MAX] {
            cases.push((target, vec![text(value), nat(1), nat(8), nat(position)]));
        }
    }
    cases
}

#[test]
fn live_pinned_string_views_preserve_boxed_values_captures_and_replay() {
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(library.parent()?.parent()?.join("bin/lean"))
        });
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required for first-class string views"
        );
        eprintln!("SKIP: first-class string views require FLN_REFERENCE_LEAN");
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
    let prototypes = native_prototypes(&library);
    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = root.join(format!(
        "string-views-reference-{}-{unique}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let source = include_str!("../../../../../fln-olean/fixtures/ir/NativeStringViewsModule.lean");
    std::fs::write(dir.join("NativeStringViewsModule.lean"), source).unwrap();
    let generated = Command::new(&reference)
        .current_dir(&dir)
        .args([
            "--threads=1",
            "-o",
            "NativeStringViewsModule.olean",
            "NativeStringViewsModule.lean",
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
    let path = dir.join("NativeStringViewsModule.ir");
    let bytes = std::fs::read(&path).unwrap();
    fln_olean::pin::check_pinned_header(&bytes).unwrap();
    let module = crate::imported_ir::decode_test_ir(&path, &bytes, 32 * 1024 * 1024).unwrap();
    std::fs::write(dir.join("decoded-ir.txt"), format!("{module:#?}")).unwrap();
    let mut partials = BTreeSet::new();
    for declaration in &module.decls {
        if let IrDecl::Function { body, .. } = declaration {
            for body in body.bodies() {
                for statement in &body.stmts {
                    if let IrStmt::VDecl {
                        expr: IrExpr::Pap { function, .. },
                        ..
                    } = statement
                    {
                        partials.insert(function.clone());
                    }
                }
            }
        }
    }
    for target in TARGETS {
        assert!(
            partials.contains(&Name::str(name(target), "_boxed")),
            "{target} lost its first-class native use; {dir:?}"
        );
    }
    // Only declarations emitted by this new user fixture receive user
    // authority. The imported toolchain module contributes native prototypes
    // alone; their wrapper bodies remain reserved for the native bridge.
    let users = module
        .decls
        .iter()
        .map(|declaration| declaration.name().clone())
        .collect();
    let cases = cases();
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
    assert!(
        cases
            .iter()
            .zip(&expected)
            .any(|((entry, _), result)| *entry == "sliceBoxedHash"
                && result.parse::<u64>().unwrap() > u64::MAX / 2),
        "the differential must retain all 64 hash bits"
    );
    let modules = [module, prototypes];
    let partition = VerifiedPartition::user_fixture();
    let mut observed = BTreeSet::new();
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
            compiled.reference_functions().iter().all(
                |function| users.contains(&function.name) && function.producer() == "reference"
            )
        );
        observed.extend(compiled.native_externs().iter().cloned());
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
    for target in TARGETS {
        assert!(observed.contains(&format!("extern:{target}")), "{target}");
    }
}
